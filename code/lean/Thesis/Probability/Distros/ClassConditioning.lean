import Thesis.Probability.Distros.RelativeEntropyRefinementTower

/-!
# Conditioning with a likelihood that only sees class membership

If a moment update specifies the class law and retains the reference
conditional inside each class, evidence that keeps whole classes acts
by normalizing those new class masses. Inside every retained class the
reference conditional is unchanged. This gives a commuting case for the
moment update and the conditioning operations.
-/

namespace Thesis.Probability.Distros.ReferenceRefinement

open FiniteProbRecord

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

private theorem class_event_singleton {X : Type x} {Y : Type y} [DecidableEq X]
    (map : X → Y) (event : Event Y) (cell : X) :
    (fun x => event (map x) && singletonEvent cell x) =
      fun x => event (map cell) && singletonEvent cell x := by
  funext x
  cases same : singletonEvent cell x
  · simp only [Bool.and_false]
  · have equal : x = cell := of_decide_eq_true same
    rw [equal]

private theorem condition_pmf {X : Type x} {Y : Type y} [DecidableEq X]
    (law : Distro X) (map : X → Y) (event : Event Y) (cell : X)
    (live : law.record.EventPositive (fun x => event (map x))) :
    QProb.Equiv ((law.conditionOn (fun x => event (map x)) live).pmf cell)
      (if event (map cell) then QProb.div (law.pmf cell) (law.record.probVal (fun x => event (map x))) live
        else QProb.zero) := by
  have formula := law.record.conditionOn_probVal (fun x => event (map x)) (singletonEvent cell) live
  rw [class_event_singleton map event cell] at formula
  cases kept : event (map cell)
  · simp only [kept, Bool.false_and, Bool.false_eq_true, if_false] at formula ⊢
    exact QProb.equiv_trans formula (QProb.equiv_trans (QProb.div_congr law.record.probVal_false
      (QProb.equiv_refl (law.record.probVal (fun x => event (map x)))) live live)
      (by simp only [QProb.Equiv, QProb.div, QProb.zero, Nat.zero_mul]))
  · simpa only [kept, Bool.true_and, if_true] using formula

private theorem scale_div (p b d : QProb) (positive : 0 < d.num) :
    QProb.Equiv (QProb.mul (QProb.div p d positive) b) (QProb.div (QProb.mul p b) d positive) := by
  simp only [QProb.Equiv, QProb.mul, QProb.div]
  ac_rfl

private theorem mul_eq_zero_of_num {a : QProb} (zero : a.num = 0) (b : QProb) :
    QProb.Equiv (QProb.mul a b) QProb.zero := by
  simp only [QProb.Equiv, QProb.mul, QProb.zero, zero, Nat.zero_mul]

private theorem cancel_mul {a b d : QProb} (positive : 0 < d.num)
    (same : QProb.Equiv (QProb.mul a d) (QProb.mul b d)) : QProb.Equiv a b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos positive d.den_pos)
  calc
    _ = (a.num * d.num) * (b.den * d.den) := by ac_rfl
    _ = (b.num * d.num) * (a.den * d.den) := same
    _ = _ := by ac_rfl

/-- Selection by class masses commutes with conditioning on whole
classes when the new class constraint is the conditioned class law.
The conclusion compares the full fine laws, even on null fibres. -/
theorem condition_lift (R : ReferenceRefinement A B) (coarse after : R.Coarse) (event : Event B)
    (live : coarse.val.record.EventPositive event)
    (selected : after.val.SameLaw (coarse.val.conditionOn event live)) :
    let fine := (R.lift coarse).val
    ∃ support : fine.record.EventPositive (fun x => event (R.meaning x)),
      (fine.conditionOn (fun x => event (R.meaning x)) support).SameLaw (R.lift after).val := by
  let fine := (R.lift coarse).val
  let result := (R.lift after).val
  let reading := fun x => event (R.meaning x)
  have simple := QProb.equiv_trans (QProb.equiv_symm (fine.map_probVal R.meaning event))
    (R.project_lift coarse event)
  have fineLive : fine.record.EventPositive reading := (QProb.equiv_num_pos_iff simple).mpr live
  refine ⟨fineLive, ?_⟩
  apply Distro.sameLaw_of_pmf
  intro x
  let label := R.meaning x
  let d := R.coarseReference.pmf label
  let a := R.reference.pmf x
  let q := fine.pmf x
  let post := (fine.conditionOn reading fineLive).pmf x
  let c := coarse.val.pmf label
  let b := after.val.pmf label
  let p := result.pmf x
  have afterBalance := R.lift_balance after x
  have beforeBalance := R.lift_balance coarse x
  have coarsePost := QProb.equiv_trans (selected (singletonEvent label))
    (condition_pmf coarse.val id event label live)
  have finePost := condition_pmf fine R.meaning event x fineLive
  by_cases positive : 0 < d.num
  · apply cancel_mul positive
    cases kept : event label
    · simp only [label, kept, id_eq, Bool.false_eq_true, if_false] at coarsePost finePost
      have emptyPost := (QProb.equiv_num_zero_iff finePost).mpr rfl
      have emptyCoarse := (QProb.equiv_num_zero_iff coarsePost).mpr rfl
      exact QProb.equiv_trans (mul_eq_zero_of_num emptyPost _) <|
        QProb.equiv_symm (QProb.equiv_trans afterBalance (mul_eq_zero_of_num emptyCoarse _))
    · have kept' : event (R.meaning x) = true := kept
      simp only [label, kept', id_eq, if_true] at coarsePost finePost
      exact QProb.equiv_trans (QProb.mul_congr finePost (QProb.equiv_refl _)) <|
        QProb.equiv_trans (scale_div q d (fine.record.probVal reading) fineLive) <|
        QProb.equiv_trans (QProb.div_congr beforeBalance simple fineLive live) <|
        QProb.equiv_trans (QProb.equiv_symm (scale_div c a (coarse.val.record.probVal event) live)) <|
        QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm coarsePost) (QProb.equiv_refl _)) <|
        QProb.equiv_symm afterBalance
  · have datumNull : (R.reference.record.probVal (fibreEvidence R.meaning label)).num = 0 := by
      exact (QProb.equiv_num_zero_iff (R.reference.map_pmf R.meaning label)).mp (Nat.eq_zero_of_not_pos positive)
    have refNull : a.num = 0 := by
      have order := R.reference.record.probVal_mono (singletonEvent x) (fibreEvidence R.meaning label)
        (fun cell same => by
          have equal : cell = x := of_decide_eq_true same
          rw [equal]
          exact decide_eq_true rfl)
      apply Nat.eq_zero_of_le_zero
      exact datumNull ▸ Nat.le_of_mul_le_mul_right order R.reference.record.den_pos
    have forced {law : R.Fine} : (law.val.pmf x).num = 0 := by
      by_cases inside : x ∈ R.source.cells
      · apply Nat.eq_zero_of_not_pos
        intro mass
        exact (Nat.not_lt_zero _) (refNull ▸ law.property.2 x inside mass)
      · exact (QProb.equiv_num_zero_iff (law.val.pmf_zero_of_almostSure_ne x
          (fun atom seen mass equal => inside (equal ▸ law.property.1 atom seen mass)))).mpr rfl
    have fineZero : post.num = 0 := by
      cases kept : event (R.meaning x)
      · simp only [kept, Bool.false_eq_true, if_false] at finePost
        exact (QProb.equiv_num_zero_iff finePost).mpr rfl
      · simp only [kept, if_true] at finePost
        exact (QProb.equiv_num_zero_iff finePost).mpr (by
          change q.num * _ = 0
          rw [forced (law := R.lift coarse), Nat.zero_mul])
    change post.num * p.den = p.num * post.den
    rw [fineZero, forced (law := R.lift after), Nat.zero_mul, Nat.zero_mul]

end Thesis.Probability.Distros.ReferenceRefinement
