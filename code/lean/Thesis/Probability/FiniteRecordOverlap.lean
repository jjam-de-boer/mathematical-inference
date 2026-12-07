import Thesis.Probability.FiniteRecord

namespace Thesis
namespace Probability
namespace FiniteProbRecord

/-!
# Exact overlap accounting for finite Boolean events

The two event masses double-count their intersection.  Keeping that
intersection on the opposite side of an equality avoids truncated natural
subtraction and requires no positivity of either event.  Repeated atom
labels and zero weights are retained by the same finite-list calculation.

The consequent exposure bound applies whenever both observed events imply
one target event.  Its causal applications still have to prove those unit
implications and identify the intersection with an actual response cell.
-/

theorem eventMass_union_add_inter (atoms : List (Ω × Nat)) (left right : Event Ω) :
    eventMass atoms (union left right) + eventMass atoms (inter left right) =
      eventMass atoms left + eventMass atoms right := by
  induction atoms with
  | nil => rfl
  | cons atom rest inductionHypothesis =>
      rcases atom with ⟨value, weight⟩
      cases atLeft : left value <;> cases atRight : right value <;>
        simp [eventMass, union, inter, atLeft, atRight, Nat.add_assoc] at inductionHypothesis ⊢ <;>
        omega

/-- Two observed subevents expose target mass, with their actual overlap
counted only once.  No conditioning or positive-overlap premise is used. -/
theorem eventMass_exposure (atoms : List (Ω × Nat)) (left right target : Event Ω)
    (leftImplies : forall value, left value = true → target value = true)
    (rightImplies : forall value, right value = true → target value = true) :
    eventMass atoms left + eventMass atoms right ≤
      eventMass atoms target + eventMass atoms (inter left right) := by
  have included := eventMass_mono atoms (union left right) target (fun value selected => by
    rcases Bool.or_eq_true_iff.mp selected with atLeft | atRight
    · exact leftImplies value atLeft
    · exact rightImplies value atRight)
  calc
    _ = eventMass atoms (union left right) + eventMass atoms (inter left right) :=
      (eventMass_union_add_inter atoms left right).symm
    _ ≤ _ := Nat.add_le_add_right included _

/-- Discarding and renormalizing after supported Boolean evidence
changes each event probability by at most the rejected mass. The
conditional denominator is the actual accepted ticket count. No
lower bound on that count beyond positivity is needed. -/
theorem probVal_conditionOn_event_bounds (record : FiniteProbRecord Ω)
    (evidence event : Event Ω) (positive : record.EventPositive evidence) :
    let conditioned := (record.conditionOn evidence positive).probVal event
    let original := record.probVal event
    let rejection := record.probVal (complement evidence)
    QProb.LE original (QProb.add conditioned rejection) ∧
      QProb.LE conditioned (QProb.add original rejection) := by
  let accepted := eventMass record.atoms evidence
  let rejected := eventMass record.atoms (complement evidence)
  let kept := eventMass record.atoms (inter evidence event)
  let lost := eventMass record.atoms (inter (complement evidence) event)
  let mass := eventMass record.atoms event
  let total := record.den
  have partition := (eventMass_add_complement record.atoms evidence).trans record.total_mass
  change accepted + rejected = total at partition
  have splits : mass = kept + lost := by
    have split := eventMass_union_add_inter record.atoms (inter evidence event) (inter (complement evidence) event)
    have cover : union (inter evidence event) (inter (complement evidence) event) = event := by
      funext value
      cases h : evidence value <;> simp only [union, inter, complement, h, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or]
    have empty : inter (inter evidence event) (inter (complement evidence) event) = bottomEvent := by
      funext value
      cases h : evidence value <;> simp only [inter, complement, bottomEvent, h, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.and_false]
    have zero : eventMass record.atoms bottomEvent = 0 := eventMass_false record.atoms
    rw [cover, empty, zero, Nat.add_zero] at split
    exact split
  have keptLe : kept ≤ accepted := eventMass_mono _ _ _ (fun _ selected => (Bool.and_eq_true_iff.mp selected).1)
  have lostLe : lost ≤ rejected := eventMass_mono _ _ _ (fun _ selected => (Bool.and_eq_true_iff.mp selected).1)
  have filtered : eventMass (record.conditionOn evidence positive).atoms event = kept :=
    eventMass_filter_event record.atoms evidence event
  have forward : mass * accepted ≤ kept * total + rejected * accepted := by
    calc
      mass * accepted = kept * accepted + lost * accepted := by rw [splits, Nat.add_mul]
      _ ≤ kept * accepted + rejected * accepted :=
        Nat.add_le_add_left (Nat.mul_le_mul_right accepted lostLe) _
      _ ≤ kept * total + rejected * accepted :=
        Nat.add_le_add_right (Nat.mul_le_mul_left kept (by omega)) _
  have reverse : kept * total ≤ (mass + rejected) * accepted := by
    calc
      kept * total = kept * accepted + kept * rejected := by rw [← partition, Nat.mul_add]
      _ ≤ mass * accepted + rejected * accepted :=
        Nat.add_le_add (Nat.mul_le_mul_right accepted (by omega))
          (calc
            kept * rejected ≤ accepted * rejected := Nat.mul_le_mul_right rejected keptLe
            _ = rejected * accepted := Nat.mul_comm _ _)
      _ = (mass + rejected) * accepted := (Nat.add_mul _ _ _).symm
  constructor
  · change mass * (accepted * total) ≤
      (eventMass (record.conditionOn evidence positive).atoms event * total + rejected * accepted) * total
    rw [filtered, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right total forward
  · refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm
      (QProb.add_mk_same_den total record.den_pos mass rejected)) ?_
    change eventMass (record.conditionOn evidence positive).atoms event * total ≤ (mass + rejected) * accepted
    rwa [filtered]

end FiniteProbRecord
end Probability
end Thesis
