import Thesis.Probability.Distros.SharedSeedCliqueWitnessOdds
import Thesis.Probability.Distros.PositiveSupport

/-!
# Proposal ledger for the clique witness

The correcting components are deterministic and preserve their label.
Only the chosen product contributes to rejection and accepted transfers.
The output equal to its center has the same joint (tag, output) mass
as the uniform accepted baseline of the full protocol. This is the
normalization that produces the two powers of code size in the cubic
entropy term.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance cliqueLedgerDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 850000

variable {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩)

local notation "model" => code.cliqueProduct many parameter
local notation "center" => code.bestCenter

private theorem copied_event (z : Word n) (unlike : z ≠ center) (event : Event (Word n)) :
    QProb.Equiv (((model).component z).probVal event) (if event z then QProb.one else QProb.zero) :=
  correctedProduct_copy_event code center _ _ code.bestCenter_in z unlike event

include small in
/-- The modal map is the identity on the accepted labels. It still
has the code's total fallback on labels outside the support grid. -/
theorem cliqueProduct_modal (z : Word n) (listed : z ∈ code.grid.cells) : code.modal model z = z := by
  have actual : (model).modalWord z = z := by
    by_cases atCenter : z = center
    · subst z
      exact code.oddsProduct_mode center (code.cliqueOdds many parameter) code.bestCenter_in
        (code.cliqueOdds_lt_one many parameter small)
    · have copy (i : Fin n) : (model).chance z i = if z i then QProb.one else QProb.zero := by
        change (if z = center then _ else _) = _
        exact if_neg atCenter
      funext i
      change modalBit ((model).chance z i) = z i
      rw [copy]
      cases z i <;> decide
  have accepted := (code.accepts_iff z).mpr listed
  simp only [modal,Protocol.acceptedMode,actual,accepted,if_true]

/-- Any event vanishing on the deterministic copies receives its
entire mass from the designated product. No condition is imposed at
unlisted labels, which have zero total seed mass. -/
theorem cliqueProduct_tagged_mass (event : Event (Word n × Word n))
    (off : ∀ z ∈ code.grid.cells, z ≠ center → event (z,z) = false) :
    QProb.Equiv ((model).tagged.probVal event)
      (QProb.mul ((model).seed.pmf center) (((model).component center).probVal (fun w => event (center,w)))) := by
  let weight := (model).seed.pmf
  let a := fun z => QProb.mul (weight z) (((model).component z).probVal (fun w => event (z,w)))
  refine QProb.equiv_trans ((model).tagged_event event) (QProb.equiv_trans ?_
    (selected_seed_sum code.grid.cells code.grid.distinct center code.bestCenter_in (a center)))
  refine qprob_listSum_map_congr_on_mem code.grid.cells a (fun z => if z = center then a center else QProb.zero) ?_
  intro z listed
  change QProb.Equiv (a z) (if z = center then a center else QProb.zero)
  by_cases same : z = center
  · subst z
    rw [if_pos rfl]
    exact QProb.equiv_refl _
  · rw [if_neg same]
    have absent := code.copied_event many parameter z same (fun w => event (z,w))
    change QProb.Equiv (((model).component z).probVal (fun w => event (z,w)))
      (if event (z,z) then QProb.one else QProb.zero) at absent
    rw [off z listed same] at absent
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) absent) ?_
    simp [QProb.Equiv,QProb.mul,QProb.zero]

include small in
private theorem modal_law_agrees : ((model).seed.map (code.modal model)).SameLaw (model).seed := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal (model).seed (code.modal model) event) ?_
  apply Distro.probVal_congr_positive
  intro atom listed positive
  have inGrid : atom.1 ∈ code.grid.cells := (model).support atom listed positive
  change event (code.modal model atom.1) = event atom.1
  rw [code.cliqueProduct_modal many parameter small atom.1 inGrid]

include small in
/-- For this witness the modal law has precisely the seed-law cost.
The duplicate center atom is combined by label in both laws. -/
theorem cliqueProduct_saving_eq_modal :
    Equiv (code.naturalSaving model) (code.modalSaving model) := by
  have same := Distro.entropy_sameLaw (code.modal_law_agrees many parameter small) code.grid
    (code.modalSupport model) (model).support
  exact mul_congr (ExactLog.interpret_congr (ExactLog.add_congr (ExactLog.equiv_refl _)
    (ExactLog.neg_congr (ExactLog.equiv_symm same)))) (equiv_refl _)

/-- Weighted mass of the center under the chosen product. -/
def witnessCenterMass : QProb := QProb.mul ((model).seed.pmf center)
  (((model).component center).probVal (singletonEvent center))

/-- Only the non-deterministic product contributes to rejection. -/
theorem cliqueProduct_rejection_mass :
    QProb.Equiv (code.rejection model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (complement code.accept))) := by
  have reduced := code.cliqueProduct_tagged_mass many parameter (fun p => complement code.accept p.2)
    (fun z listed _ => by simp only [complement,(code.accepts_iff z).mpr listed,Bool.not_true])
  exact QProb.equiv_trans (QProb.equiv_symm ((model).tagged_output (complement code.accept))) reduced

include small in
/-- The complete rejection ledger of the witness. Non-center entries
vanish, including entries of zero seed weight. -/
theorem cliqueProduct_rejection_at (word : Word n) :
    QProb.Equiv (code.rejectionAt model word) (if word = center then code.rejection model else QProb.zero) := by
  let event := fibreEvent (fun pair : Word n × Word n => code.modal model pair.1)
    (fun pair => !code.accept pair.2) word
  have selected := code.cliqueProduct_tagged_mass many parameter event (fun z listed _ => by
    simp only [event,fibreEvent,(code.accepts_iff z).mpr listed,Bool.not_true,Bool.and_false])
  have here := code.cliqueProduct_modal many parameter small center code.bestCenter_in
  by_cases same : word = center
  · subst word
    have simplified : (fun w => event (center,w)) = complement code.accept := by
      funext w
      simp only [event,fibreEvent,here,decide_true,Bool.true_and,complement]
    rw [simplified] at selected
    rw [if_pos rfl]
    exact QProb.equiv_trans selected (QProb.equiv_symm (code.cliqueProduct_rejection_mass many parameter))
  · have impossible : (fun w => event (center,w)) = (fun _ => false) := by
      funext w
      simp only [event,fibreEvent,here,decide_eq_false (Ne.symm same),Bool.false_and]
    rw [impossible] at selected
    exact QProb.equiv_trans selected (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      ((model).component center).probVal_false) (by simp [same,QProb.Equiv,QProb.mul,QProb.zero]))

include small in
/-- Only the non-deterministic product moves accepted mass. -/
theorem cliqueProduct_transfer_mass :
    QProb.Equiv (code.transfer model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (fun w => code.accept w && decide (w ≠ center)))) := by
  have selected := code.cliqueProduct_tagged_mass many parameter (code.transferEvent model) (fun z member _ => by
    simp [transferEvent,code.cliqueProduct_modal many parameter small z member])
  have here := code.cliqueProduct_modal many parameter small center code.bestCenter_in
  simpa only [transferEvent,here] using selected

include small in
/-- At the center all accepted movement is outgoing. It is the only
live source of accepted transfers. -/
theorem cliqueProduct_transfer_center :
    QProb.Equiv (code.transferFrom model center) (code.transfer model) ∧
      QProb.Equiv (code.transferTo model center) QProb.zero := by
  let source := fibreEvent (code.modal model ∘ Prod.fst) (code.transferEvent model) center
  let dest := fibreEvent (code.acceptedReadout ∘ Prod.snd) (code.transferEvent model) center
  have outgoing := code.cliqueProduct_tagged_mass many parameter source (fun z member _ => by
    simp [source,fibreEvent,transferEvent,code.cliqueProduct_modal many parameter small z member])
  have incoming := code.cliqueProduct_tagged_mass many parameter dest (fun z member _ => by
    simp [dest,fibreEvent,transferEvent,code.cliqueProduct_modal many parameter small z member])
  have here := code.cliqueProduct_modal many parameter small center code.bestCenter_in
  refine ⟨QProb.equiv_trans ?_ (QProb.equiv_symm (code.cliqueProduct_transfer_mass many parameter small)),?_⟩
  · simpa only [source,fibreEvent,Function.comp_apply,here,decide_true,Bool.true_and,transferEvent] using outgoing
  · have empty : (fun w => dest (center,w)) = fun _ => false := by
      funext w
      by_cases accept : code.accept w = true
      · by_cases same : w = center
        · subst w
          simp [dest,fibreEvent,transferEvent,here]
        · simp [dest,fibreEvent,acceptedReadout,transferEvent,here,accept,same]
      · cases result : code.accept w
        · simp [dest,fibreEvent,transferEvent,result]
        · exact False.elim (accept result)
    rw [empty] at incoming
    exact QProb.equiv_trans incoming (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      ((model).component center).probVal_false) (by simp [QProb.Equiv,QProb.mul,QProb.zero]))

/-- The weighted center singleton equals the unconditional accepted
mass of one cell. This uses full proposal semantics. -/
theorem witnessCenterMass_eq {threshold : QProb} (fit : code.Feasible model threshold) :
    QProb.Equiv (code.witnessCenterMass many parameter) (code.baseline model) := by
  let event := fun p : Word n × Word n => singletonEvent center p.2
  have selected := code.cliqueProduct_tagged_mass many parameter event (fun z _ unlike => by
    simp only [event,singletonEvent,decide_eq_false unlike])
  exact QProb.equiv_trans (QProb.equiv_symm selected) (QProb.equiv_trans
    ((model).tagged_output (singletonEvent center)) (code.proposal_accepted_mass model fit center code.bestCenter_in))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
