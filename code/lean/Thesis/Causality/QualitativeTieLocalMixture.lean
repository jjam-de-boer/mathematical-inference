import Thesis.Probability.CountedFractions
import Thesis.Causality.QualitativeTieLocalRows

namespace Thesis.Causality.QualitativeTies.LocalTies
open Probability

/-!
# The exact interval of observational mixtures

For fixed parent probability `p`, the child success probability is the
mixture of its two rows. Each pin restricts only its own row. Thus the
smallest and largest child marginals come from mixing the corresponding
endpoints. An interior marginal is attained by interpolating both rows
with the same switch probability. The switch divides by the total width
only when it is positive, so deterministic and unreachable rows need no
exception to the statement.
-/

private theorem mul_mono (factor : QProb) {a b : QProb} (h : QProb.LE a b) :
    QProb.LE (factor.mul a) (factor.mul b) := by
  change (factor.num * a.num) * (factor.den * b.den) ≤ (factor.num * b.num) * (factor.den * a.den)
  calc
    _ = (a.num * b.den) * (factor.num * factor.den) := by ac_rfl
    _ ≤ (b.num * a.den) * (factor.num * factor.den) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem add_swap (a b c d : QProb) :
    QProb.Equiv ((a.add b).add (c.add d)) ((a.add c).add (b.add d)) := by
  simp only [QProb.Equiv, QProb.add, Nat.add_mul]
  ac_rfl

private theorem add_right_cancel_le {a b c : QProb} (h : QProb.LE (a.add c) (b.add c)) : QProb.LE a b := by
  have lhs : (a.num * c.den + c.num * a.den) * (b.den * c.den) =
      (a.num * b.den) * (c.den * c.den) + c.num * (a.den * b.den * c.den) := by
    rw [Nat.add_mul]
    ac_rfl
  have rhs : (b.num * c.den + c.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * c.den) + c.num * (a.den * b.den * c.den) := by
    rw [Nat.add_mul]
    ac_rfl
  change (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
    (b.num * c.den + c.num * b.den) * (a.den * c.den) at h
  rw [lhs, rhs] at h
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (Nat.mul_pos c.den_pos c.den_pos)

private theorem add_cancel_equiv {a b c : QProb} (h : QProb.Equiv (a.add c) (b.add c)) : QProb.Equiv a b :=
  QProb.equiv_of_le_of_le (add_right_cancel_le (Nat.le_of_eq h)) (add_right_cancel_le (Nat.le_of_eq h.symm))

private theorem add_comm (a b : QProb) : QProb.Equiv (a.add b) (b.add a) := by
  simp only [QProb.Equiv, QProb.add, Nat.add_mul]
  ac_rfl

private theorem left_zero (a : QProb) : QProb.Equiv (QProb.zero.add a) a :=
  QProb.equiv_trans (add_comm _ _) (QProb.add_zero _)

private theorem complement_total (rate : UnitRate) : QProb.Equiv ((opposite rate.val).add rate.val) QProb.one := by
  have bounded : rate.val.num ≤ rate.val.den := by simpa [QProb.LE, QProb.one] using rate.property
  refine QProb.equiv_trans (QProb.add_mk_same_den _ rate.val.den_pos _ _) ?_
  simp only [QProb.Equiv, QProb.one, Nat.mul_one, Nat.one_mul]
  exact Nat.sub_add_cancel bounded

def mix (p : UnitRate) (a b : QProb) : QProb := ((p.mass false).mul a).add ((p.mass true).mul b)

theorem mix_mono (p : UnitRate) {a b a' b' : QProb} (first : QProb.LE a a') (second : QProb.LE b b') :
    QProb.LE (mix p a b) (mix p a' b') :=
  QProb.add_le_add (mul_mono _ first) (mul_mono _ second)

private theorem mix_congr (p : UnitRate) {a b a' b' : QProb} (first : QProb.Equiv a a')
    (second : QProb.Equiv b b') : QProb.Equiv (mix p a b) (mix p a' b') :=
  QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) first) (QProb.mul_congr (QProb.equiv_refl _) second)

private theorem mix_ones (p : UnitRate) : QProb.Equiv (mix p QProb.one QProb.one) QProb.one :=
  QProb.equiv_trans (QProb.add_congr (QProb.mul_one _) (QProb.mul_one _)) (complement_total p)

def mixRate (p a b : UnitRate) : UnitRate :=
  ⟨mix p a.val b.val, QProb.le_congr (QProb.equiv_refl _) (mix_ones p) (mix_mono p a.property b.property)⟩

private theorem mix_add (p : UnitRate) (a b c d : QProb) :
    QProb.Equiv (mix p (a.add c) (b.add d)) ((mix p a b).add (mix p c d)) :=
  QProb.equiv_trans (QProb.add_congr (QProb.mul_add_distrib _ _ _) (QProb.mul_add_distrib _ _ _))
    (add_swap _ _ _ _)

private theorem mix_scale (p : UnitRate) (a b scale : QProb) :
    QProb.Equiv (mix p (a.mul scale) (b.mul scale)) ((mix p a b).mul scale) :=
  QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm (QProb.mul_assoc _ _ _))
    (QProb.equiv_symm (QProb.mul_assoc _ _ _))) (QProb.equiv_symm (QProb.add_mul_distrib _ _ _))

theorem Recipe.read_observed_child (recipe : Recipe) (bit : Bool) :
    QProb.Equiv (recipe.read .observe ⟨.child, bit⟩)
      ((mixRate recipe.root (recipe.row false) (recipe.row true)).mass bit) := by
  cases bit
  · let mixTrue := mixRate recipe.root (recipe.row false) (recipe.row true)
    apply add_cancel_equiv (c := mixTrue.val)
    exact QProb.equiv_trans (QProb.equiv_symm (mix_add recipe.root _ _ _ _))
      (QProb.equiv_trans (mix_congr recipe.root (complement_total _) (complement_total _))
        (QProb.equiv_trans (mix_ones _) (QProb.equiv_symm (complement_total mixTrue))))
  · exact QProb.equiv_refl _

private def Range.width (range : Range) : QProb := range.upper.val.sub range.lower.val range.ordered

private theorem Range.width_add (range : Range) :
    QProb.Equiv (range.width.add range.lower.val) range.upper.val := QProb.sub_add _ _ _

private theorem Range.scale_bounded (range : Range) (scale : UnitRate) :
    QProb.LE ((range.width.mul scale.val).add range.lower.val) range.upper.val := by
  have widthBound := mul_mono range.width scale.property
  have scaled := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) widthBound
  exact QProb.le_congr (QProb.equiv_refl _) range.width_add (QProb.add_le_add scaled (QProb.le_refl _))

private def Range.interpolate (range : Range) (scale : UnitRate) : UnitRate :=
  ⟨(range.width.mul scale.val).add range.lower.val, QProb.le_trans (range.scale_bounded scale) range.upper.property⟩

private theorem Range.interpolate_contained (range : Range) (scale : UnitRate) :
    range.Contains (range.interpolate scale) :=
  ⟨QProb.le_congr (left_zero _) (QProb.equiv_refl _)
    (QProb.add_le_add (QProb.zero_le _) (QProb.le_refl _)), range.scale_bounded scale⟩

structure MixtureWitness (p m : UnitRate) (first second : Range) where
  lowRow : UnitRate
  highRow : UnitRate
  lowValid : first.Contains lowRow
  highValid : second.Contains highRow
  recovers : QProb.Equiv (mix p lowRow.val highRow.val) m.val

/-- Construct both rows witnessing a feasible observed marginal. With
zero mixed width the lower endpoints already give the marginal. Otherwise
one common interpolation factor reconstructs it exactly. -/
def fillMixture (p m : UnitRate) (first second : Range)
    (lower : QProb.LE (mix p first.lower.val second.lower.val) m.val)
    (upper : QProb.LE m.val (mix p first.upper.val second.upper.val)) : MixtureWitness p m first second := by
  let base := mix p first.lower.val second.lower.val
  let width := mix p first.width second.width
  have total : QProb.Equiv (width.add base) (mix p first.upper.val second.upper.val) :=
    QProb.equiv_trans (QProb.equiv_symm (mix_add p _ _ _ _)) (mix_congr p first.width_add second.width_add)
  if positive : 0 < width.num then
    let delta := m.val.sub base lower
    have deltaAdd : QProb.Equiv (delta.add base) m.val := QProb.sub_add _ _ _
    have fits : QProb.LE delta width := add_right_cancel_le
      (QProb.le_congr (QProb.equiv_symm deltaAdd) (QProb.equiv_symm total) upper)
    let scale : UnitRate := ⟨delta.div width positive, QProb.div_le_one_of_le _ _ positive fits⟩
    refine ⟨first.interpolate scale, second.interpolate scale, first.interpolate_contained scale,
      second.interpolate_contained scale, ?_⟩
    refine QProb.equiv_trans (mix_add p _ _ _ _) ?_
    refine QProb.equiv_trans (QProb.add_congr (mix_scale p _ _ _) (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.add_congr (QProb.mul_div_cancel delta width positive) (QProb.equiv_refl _)) deltaAdd
  else
    have isZero : QProb.Equiv width QProb.zero := by
      have zeroNumerator : width.num = 0 := by omega
      simp [QProb.Equiv, QProb.zero, zeroNumerator]
    have collapse : QProb.Equiv (mix p first.upper.val second.upper.val) base :=
      QProb.equiv_trans (QProb.equiv_symm total)
        (QProb.equiv_trans (QProb.add_congr isZero (QProb.equiv_refl _)) (left_zero _))
    exact ⟨first.lower, second.lower, ⟨QProb.le_refl _, first.ordered⟩, ⟨QProb.le_refl _, second.ordered⟩,
      QProb.equiv_of_le_of_le lower (QProb.le_congr (QProb.equiv_refl _) collapse upper)⟩

open BitStream in
private def mixRun (p : UnitRate) (a b : QProb) : Counted QProb :=
  let complement := Scalar.natSub p.val.den p.val.num
  let low := Scalar.probMul ⟨complement.value, p.val.den, p.val.den_pos⟩ a
  let high := Scalar.probMul p.val b
  let summed := Scalar.probAdd low.value high.value
  ⟨summed.value, complement.visits + low.visits + high.visits + summed.visits + 4⟩

open BitStream in
private def widthRun (range : Range) : Counted QProb :=
  Scalar.probSub range.upper.val range.lower.val range.ordered

open BitStream in
private def interpolateRun (range : Range) (scale : UnitRate) : Counted UnitRate :=
  let width := widthRun range
  let portion := Scalar.probMul width.value scale.val
  let sum := Scalar.probAdd portion.value range.lower.val
  ⟨⟨sum.value, QProb.le_trans (range.scale_bounded scale) range.upper.property⟩,
    width.visits + portion.visits + sum.visits + 3⟩

open BitStream in
/-- Measure the actual mixture branch on the chosen rational point.
At zero width the exact lower rows are returned immediately, including
an unreachable row whose intervention pins constrained it. -/
def fillMixtureCounted (p m : UnitRate) (first second : Range)
    (lower : QProb.LE (mix p first.lower.val second.lower.val) m.val)
    (upper : QProb.LE m.val (mix p first.upper.val second.upper.val)) : Counted (MixtureWitness p m first second) := by
  let base := mixRun p first.lower.val second.lower.val
  let firstWidth := widthRun first
  let secondWidth := widthRun second
  let width := mixRun p firstWidth.value secondWidth.value
  let paid := base.visits + firstWidth.visits + secondWidth.visits + width.visits + 6
  have total : QProb.Equiv (width.value.add base.value) (mix p first.upper.val second.upper.val) :=
    QProb.equiv_trans (QProb.equiv_symm (mix_add p _ _ _ _)) (mix_congr p first.width_add second.width_add)
  if positive : 0 < width.value.num then
    let delta := Scalar.probSub m.val base.value lower
    have deltaAdd : QProb.Equiv (delta.value.add base.value) m.val := QProb.sub_add m.val base.value lower
    have fits : QProb.LE delta.value width.value := add_right_cancel_le
      (QProb.le_congr (QProb.equiv_symm deltaAdd) (QProb.equiv_symm total) upper)
    let scaled := Scalar.probDiv delta.value width.value positive
    let scale : UnitRate := ⟨scaled.value, QProb.div_le_one_of_le _ _ positive fits⟩
    let firstRow := interpolateRun first scale
    let secondRow := interpolateRun second scale
    refine ⟨⟨firstRow.value, secondRow.value, first.interpolate_contained scale, second.interpolate_contained scale, ?_⟩,
      paid + delta.visits + scaled.visits + firstRow.visits + secondRow.visits + 5⟩
    refine QProb.equiv_trans (mix_add p _ _ _ _) ?_
    refine QProb.equiv_trans (QProb.add_congr (mix_scale p _ _ _) (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.add_congr (QProb.mul_div_cancel delta.value width.value positive) (QProb.equiv_refl _)) deltaAdd
  else
    have isZero : QProb.Equiv width.value QProb.zero := by
      have zeroNumerator : width.value.num = 0 := by omega
      simp [QProb.Equiv, QProb.zero, zeroNumerator]
    have collapse : QProb.Equiv (mix p first.upper.val second.upper.val) base.value :=
      QProb.equiv_trans (QProb.equiv_symm total)
        (QProb.equiv_trans (QProb.add_congr isZero (QProb.equiv_refl _)) (left_zero _))
    exact ⟨⟨first.lower, second.lower, ⟨QProb.le_refl _, first.ordered⟩, ⟨QProb.le_refl _, second.ordered⟩,
      QProb.equiv_of_le_of_le lower (QProb.le_congr (QProb.equiv_refl _) collapse upper)⟩, paid + 3⟩

theorem fillMixtureCounted_value (p m : UnitRate) (first second : Range)
    (lower : QProb.LE (mix p first.lower.val second.lower.val) m.val)
    (upper : QProb.LE m.val (mix p first.upper.val second.upper.val)) :
    (fillMixtureCounted p m first second lower upper).value = fillMixture p m first second lower upper := by
  let width := mix p first.width second.width
  by_cases positive : 0 < width.num
  · have counted : 0 < (mixRun p (widthRun first).value (widthRun second).value).value.num := positive
    have ordinary : 0 < (mix p first.width second.width).num := positive
    simp only [fillMixtureCounted, fillMixture, dif_pos counted, dif_pos ordinary]
    rfl
  · have counted : ¬ 0 < (mixRun p (widthRun first).value (widthRun second).value).value.num := positive
    have ordinary : ¬ 0 < (mix p first.width second.width).num := positive
    simp only [fillMixtureCounted, fillMixture, dif_neg counted, dif_neg ordinary]

end Thesis.Causality.QualitativeTies.LocalTies
