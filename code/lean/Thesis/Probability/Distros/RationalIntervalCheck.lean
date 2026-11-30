import Thesis.Probability.CountedList
import Thesis.Probability.Distros.RationalLinearOrder

/-!
Construct a rational point satisfying finite lower and upper bounds.

The checker selects the greatest listed lower endpoint and least listed
upper endpoint. Compatible endpoints produce an actual satisfying rational
value; otherwise they form a concrete contradictory pair with membership
proofs. Empty-sided intervals are handled by selecting the constrained side,
and a wholly unconstrained interval returns zero. The refutation theorem
excludes every proposed rational point between an incompatible pair; this
one-variable program supplies constructive back-substitution later.
-/

namespace Thesis.Probability.Distros

/-- An executable one-variable inequality decision with a computed witness
or an explicit pair of incompatible rational endpoints. -/
inductive RationalIntervalCheck (lower upper : List SignedRatio) where
  | feasible (value : SignedRatio) (lowerBound : ∀ bound ∈ lower, SignedRatio.LE bound value)
      (upperBound : ∀ bound ∈ upper, SignedRatio.LE value bound)
  | infeasible (below : SignedRatio) (lowerMember : below ∈ lower)
      (above : SignedRatio) (upperMember : above ∈ upper) (incompatible : ¬ SignedRatio.LE below above)

def checkRationalInterval (lower upper : List SignedRatio) : RationalIntervalCheck lower upper :=
  match lower, upper with
  | [], [] => .feasible SignedRatio.zero (by intro bound member; exact False.elim (List.not_mem_nil member))
      (by intro bound member; exact False.elim (List.not_mem_nil member))
  | [], above :: upper => .feasible (SignedRatio.selectMin above upper)
      (by intro bound member; exact False.elim (List.not_mem_nil member)) (SignedRatio.selectMin_bounds above upper)
  | below :: lower, [] => .feasible (SignedRatio.selectMax below lower) (SignedRatio.selectMax_bounds below lower)
      (by intro bound member; exact False.elim (List.not_mem_nil member))
  | below :: lower, above :: upper =>
      let lo := SignedRatio.selectMax below lower
      let hi := SignedRatio.selectMin above upper
      if compatible : SignedRatio.LE lo hi then
        .feasible lo (SignedRatio.selectMax_bounds below lower)
          (fun bound member => SignedRatio.le_trans compatible (SignedRatio.selectMin_bounds above upper bound member))
      else .infeasible lo (SignedRatio.selectMax_mem below lower) hi (SignedRatio.selectMin_mem above upper) compatible

open BitStream in
private def extremaCounted (ge : Bool) (comparison : SignedRatio → SignedRatio → Counted Bool)
    (initial : SignedRatio) : List SignedRatio → Counted SignedRatio
  | [] => ⟨initial, 1⟩
  | value :: values =>
    let checked := if ge then comparison initial value else comparison value initial
    let tail := extremaCounted ge comparison (if checked.value then value else initial) values
    ⟨tail.value, checked.visits + tail.visits + 3⟩

open BitStream in
private theorem extremaCounted_max (comparison : SignedRatio → SignedRatio → Counted Bool)
    (compares : ∀ a b, (comparison a b).value = decide (SignedRatio.LE a b))
    (initial : SignedRatio) (values : List SignedRatio) :
    (extremaCounted true comparison initial values).value = SignedRatio.selectMax initial values := by
  induction values generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    by_cases better : SignedRatio.LE initial head
    · simp only [extremaCounted, SignedRatio.selectMax, if_true, compares, decide_eq_true better, if_pos better, ih]
    · simp only [extremaCounted, SignedRatio.selectMax, if_true, compares, decide_eq_false better, if_neg better, Bool.false_eq_true, if_false, ih]

open BitStream in
private theorem extremaCounted_min (comparison : SignedRatio → SignedRatio → Counted Bool)
    (compares : ∀ a b, (comparison a b).value = decide (SignedRatio.LE a b))
    (initial : SignedRatio) (values : List SignedRatio) :
    (extremaCounted false comparison initial values).value = SignedRatio.selectMin initial values := by
  induction values generalizing initial with
  | nil => rfl
  | cons head tail ih =>
    by_cases better : SignedRatio.LE head initial
    · simp only [extremaCounted, SignedRatio.selectMin, Bool.false_eq_true, if_false, compares,
        decide_eq_true better, if_true, if_pos better, ih]
    · simp only [extremaCounted, SignedRatio.selectMin, Bool.false_eq_true, if_false, compares,
        decide_eq_false better, if_neg better, ih]

open BitStream in
/-- Meter the two extrema scans and the final compatibility test.
Both certificate branches retain the same data as the ordinary check. -/
def checkRationalIntervalCounted (comparison : SignedRatio → SignedRatio → Counted Bool)
    (compares : ∀ a b, (comparison a b).value = decide (SignedRatio.LE a b))
    (lower upper : List SignedRatio) : Counted (RationalIntervalCheck lower upper) :=
  match lower, upper with
  | [], [] => ⟨.feasible SignedRatio.zero (by simp) (by simp), 1⟩
  | [], above :: upper =>
    let hi := extremaCounted false comparison above upper
    have same : hi.value = SignedRatio.selectMin above upper := extremaCounted_min comparison compares ..
    ⟨.feasible hi.value (by simp) (same.symm ▸ SignedRatio.selectMin_bounds above upper), hi.visits + 2⟩
  | below :: lower, [] =>
    let lo := extremaCounted true comparison below lower
    have same : lo.value = SignedRatio.selectMax below lower := extremaCounted_max comparison compares ..
    ⟨.feasible lo.value (same.symm ▸ SignedRatio.selectMax_bounds below lower) (by simp), lo.visits + 2⟩
  | below :: lower, above :: upper =>
    let lo := extremaCounted true comparison below lower
    let hi := extremaCounted false comparison above upper
    let compatible := comparison lo.value hi.value
    have lowEq : lo.value = SignedRatio.selectMax below lower := extremaCounted_max comparison compares ..
    have highEq : hi.value = SignedRatio.selectMin above upper := extremaCounted_min comparison compares ..
    if valid : compatible.value = true then
      let ok : SignedRatio.LE lo.value hi.value := of_decide_eq_true ((compares _ _).symm.trans valid)
      ⟨.feasible lo.value (lowEq.symm ▸ SignedRatio.selectMax_bounds below lower)
        (fun bound member => SignedRatio.le_trans ok ((highEq.symm ▸ SignedRatio.selectMin_bounds above upper) bound member)),
        lo.visits + hi.visits + compatible.visits + 5⟩
    else
      let bad : ¬ SignedRatio.LE lo.value hi.value := fun ok => valid ((compares _ _).trans (decide_eq_true ok))
      ⟨.infeasible lo.value (lowEq.symm ▸ SignedRatio.selectMax_mem below lower) hi.value
        (highEq.symm ▸ SignedRatio.selectMin_mem above upper) bad, lo.visits + hi.visits + compatible.visits + 5⟩

open BitStream in
theorem checkRationalIntervalCounted_value (comparison : SignedRatio → SignedRatio → Counted Bool)
    (compares : ∀ a b, (comparison a b).value = decide (SignedRatio.LE a b))
    (lower upper : List SignedRatio) :
    (checkRationalIntervalCounted comparison compares lower upper).value = checkRationalInterval lower upper := by
  cases lower with
  | nil =>
    cases upper with
    | nil => rfl
    | cons above upper =>
      simp only [checkRationalIntervalCounted, checkRationalInterval, extremaCounted_min comparison compares]
  | cons below lower =>
    cases upper with
    | nil => simp only [checkRationalIntervalCounted, checkRationalInterval, extremaCounted_max comparison compares]
    | cons above upper =>
      by_cases compatible : SignedRatio.LE (SignedRatio.selectMax below lower) (SignedRatio.selectMin above upper)
      · simp only [checkRationalIntervalCounted, checkRationalInterval, extremaCounted_max comparison compares,
          extremaCounted_min comparison compares, compares, decide_eq_true compatible, dif_pos compatible, dite_true]
      · simp only [checkRationalIntervalCounted, checkRationalInterval, extremaCounted_max comparison compares,
          extremaCounted_min comparison compares, compares, decide_eq_false compatible, dif_neg compatible,
          Bool.false_eq_true, dite_false]

theorem RationalIntervalCheck.infeasible_not_exists (lower upper : List SignedRatio)
    (below : SignedRatio) (lowerMember : below ∈ lower) (above : SignedRatio) (upperMember : above ∈ upper)
    (incompatible : ¬ SignedRatio.LE below above) :
    ¬ ∃ value : SignedRatio, (∀ bound ∈ lower, SignedRatio.LE bound value) ∧ (∀ bound ∈ upper, SignedRatio.LE value bound) := by
  rintro ⟨value, lows, highs⟩
  exact incompatible (SignedRatio.le_trans (lows below lowerMember) (highs above upperMember))

end Thesis.Probability.Distros
