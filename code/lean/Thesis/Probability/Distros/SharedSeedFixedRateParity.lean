import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.FiniteRecordOverlap

/-!
# Modal discrepancy for a subcode of the even sector

An even code may reject an even mode. In that case the modal atom must
be removed from the parity bound before comparing selected mass with
rejection. This accounts for all rejected proposals, including rejected
even words. The resulting coefficient is one, with no dimension factor.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

local instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Within an even event, the mass accepted away from the raw product
mode is at most the rejected mass. An odd mode gives the bound already
on the entire even sector. An even mode is debited from the even mass
whether that mode belongs to the code or is itself rejected. -/
theorem selected_off_mode_count [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n)) (even : ∀ w, accept w = true → odd w = false) :
    let r := model.component z
    eventMass r.atoms (fun w => accept w && !singletonEvent (model.modalWord z) w) ≤
      eventMass r.atoms (complement accept) := by
  let atoms := (model.component z).atoms
  let modal := singletonEvent (model.modalWord z)
  let off := fun w => accept w && !modal w
  let evenEvent := fun w : Word n => !odd w
  have offEven : ∀ w, off w = true → evenEvent w = true := fun w h => by
    change (!odd w) = true
    rw [even w (Bool.and_eq_true_iff.mp h).1]
    rfl
  have oddReject := eventMass_mono atoms odd (complement accept) (fun w h => by
    cases accepted : accept w
    · simp only [complement,accepted,Bool.not_false]
    · rw [even w accepted] at h
      cases h)
  have parity := parity_mode_count model z
  change (if odd (model.modalWord z) then eventMass atoms evenEvent ≤ eventMass atoms odd else
    eventMass atoms evenEvent ≤ eventMass atoms odd + eventMass atoms modal) at parity
  change eventMass atoms off ≤ eventMass atoms (complement accept)
  cases modeOdd : odd (model.modalWord z)
  · simp only [modeOdd,Bool.false_eq_true,if_false] at parity
    have includesMode : ∀ w, modal w = true → evenEvent w = true := by
      intro w h
      have same : w = model.modalWord z := of_decide_eq_true h
      cases same
      simp only [evenEvent,modeOdd,Bool.not_false]
    have debit := eventMass_exposure atoms off modal evenEvent offEven includesMode
    have disjoint : inter off modal = bottomEvent := by
      funext w
      cases p : modal w <;> simp only [inter,off,p,Bool.not_false,Bool.not_true,
        Bool.and_false,Bool.and_true,bottomEvent]
    rw [disjoint,show eventMass atoms bottomEvent = 0 from eventMass_false atoms,Nat.add_zero] at debit
    omega
  · simp only [modeOdd,if_true] at parity
    exact Nat.le_trans (eventMass_mono _ _ _ offEven) (Nat.le_trans parity oddReject)

/-- A code may replace a rejected raw mode with any accepted fallback.
When the mode is rejected, the entire accepted event paid the raw-mode
discrepancy bound. Arbitrary choices at ties or deterministic coordinates
do not affect the coefficient. -/
theorem selected_off_readout_count [DecidableEq Z] (code : Code n)
    (even : ∀ w ∈ code.grid.cells, odd w = false) (model : Protocol Z n) (z : Z) :
    let r := model.component z
    eventMass r.atoms (fun w => code.accept w && !singletonEvent (code.modal model z) w) ≤
      eventMass r.atoms (complement code.accept) := by
  have bound := selected_off_mode_count model z code.accept
    (fun w accepted => even w ((code.accepts_iff w).mp accepted))
  dsimp only at bound ⊢
  cases accepted : code.accept (model.modalWord z)
  · apply Nat.le_trans ?_ bound
    apply eventMass_mono
    intro w off
    have selected := (Bool.and_eq_true_iff.mp off).1
    have different : w ≠ model.modalWord z := by
      intro same
      rw [same,accepted] at selected
      cases selected
    simp only [singletonEvent,decide_eq_false different,selected,Bool.not_false,Bool.and_true]
  · simpa only [Code.modal,Protocol.acceptedMode,accepted,if_true] using bound

/-- Component mismatch on accepted proposals is bounded by the share of
proposals that reject. The statement uses conditional probabilities and
is valid even for a label of zero seed weight. -/
theorem selected_off_readout_le [DecidableEq Z] (code : Code n)
    (even : ∀ w ∈ code.grid.cells, odd w = false) (model : Protocol Z n) (z : Z) :
    let r := model.component z
    QProb.LE (r.probVal (fun w => code.accept w && !singletonEvent (code.modal model z) w))
      (r.probVal (complement code.accept)) :=
  QProb.le_of_same_den rfl (selected_off_readout_count code even model z)

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
