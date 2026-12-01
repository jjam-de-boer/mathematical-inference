import Thesis.Causality.SymmetryEntropy
import Thesis.Probability.Distros.Pinsker

/-!
# Quantitative deviation from symmetry

The exact entropy gain is the finite divergence to the averaged law.
In bits its coefficient for squared total variation is ln(2)/2. A
rational enclosure and a checked rational radius give event-wise
certificates without constructing an irrational probability or root.
A global entropy gap can serve as the entropy-gain bound whenever the
symmetrized law is feasible.
-/

namespace Thesis.Causality.FiniteSymmetry.Action

open Probability Probability.Distros ConstructiveReal FiniteProbRecord

variable {G : Group} {A : Type u} [DecidableEq A]

private def half : ConstructiveReal := ofSignedRatio ⟨1, 2, by decide⟩

private theorem half_nonnegative : LE zero half := (ofSignedRatio_le_iff _ _).mpr (by decide)

private def bitConstant : ConstructiveReal := mul lnTwo half

private theorem bitConstant_nonnegative : LE zero bitConstant :=
  mul_nonnegative
    (le_trans ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
      RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower) half_nonnegative

private def tvReal (action : Action G A) (law : Distro A) (grid : EntropyGrid A) : ConstructiveReal :=
  ofSignedRatio (law.totalVariation (action.average law) grid).toSignedRatio

private def gain (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) : ExactLog :=
  ExactLog.sub ((action.average law).entropy grid (action.average_support law grid support stable)) (law.entropy grid support)

/-- Sharp Pinsker for the symmetry average, with the entropy increase
measured in bits. The coefficient is the proved value ln(2)/2. -/
theorem symmetry_pinsker (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) :
    LE (mul (action.tvReal law grid) (action.tvReal law grid)) (mul (action.gain law grid support stable).interpret bitConstant) := by
  let averaged := action.average law
  let averagedSupport := action.average_support law grid support stable
  let dominated := action.absoluteContinuous_average law grid
  let square := mul (action.tvReal law grid) (action.tvReal law grid)
  have compared : LE square (mul (law.relativeEntropyOnSupport averaged grid support averagedSupport dominated).interpret bitConstant) :=
    law.pinsker_bits averaged grid support averagedSupport dominated
  have same := ExactLog.interpret_congr (action.entropy_gain law grid support stable)
  exact (le_congr (equiv_refl square) (mul_congr (equiv_symm same) (equiv_refl bitConstant))).mp compared

/-- If the symmetrized law is feasible, any valid entropy suboptimality
gap of the candidate controls the squared distance to its symmetrization. -/
theorem symmetry_pinsker_of_gap (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (feasible : Distro A → Prop) (averagedFeasible : feasible (action.average law)) (gap : ExactLog)
    (upper : ∀ other, feasible other → ∀ hs : other.AlmostSurely (fun value => value ∈ grid.cells),
      ExactLog.LE (other.entropy grid hs) (ExactLog.add (law.entropy grid support) gap)) :
    LE (mul (action.tvReal law grid) (action.tvReal law grid)) (mul gap.interpret bitConstant) := by
  have bound := upper (action.average law) averagedFeasible (action.average_support law grid support stable)
  have gainBound : ExactLog.LE (action.gain law grid support stable) gap := by
    have canceled := ExactLog.add_le_add bound (ExactLog.le_refl (ExactLog.neg (law.entropy grid support)))
    have subtract : ExactLog.Equiv (ExactLog.add (ExactLog.add (law.entropy grid support) gap)
        (ExactLog.neg (law.entropy grid support))) gap := by
      refine ExactLog.equiv_trans (ExactLog.add_comm ..) ?_
      rw [← ExactLog.add_assoc]
      refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_trans (ExactLog.add_comm ..) (ExactLog.add_neg _))
        (ExactLog.equiv_refl _)) ?_
      rw [ExactLog.zero_add]
      exact ExactLog.equiv_refl _
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) subtract).mp canceled
  exact le_trans (action.symmetry_pinsker law grid support stable)
    (mul_le_mul_nonnegative_right bitConstant_nonnegative ((ExactLog.interpret_le_iff ..).mpr gainBound))

private theorem rationalSqrOrder (a b : QProb) : QProb.LE (QProb.mul a a) (QProb.mul b b) → QProb.LE a b := by
  intro square
  by_cases ordered : QProb.LE a b
  · exact ordered
  · exfalso
    have opposite : b.num * a.den < a.num * b.den := Nat.lt_of_not_ge ordered
    have strict := Nat.pow_lt_pow_left opposite (show 2 ≠ 0 by decide)
    change a.num * a.num * (b.den * b.den) ≤ b.num * b.num * (a.den * a.den) at square
    have normalized : (a.num * b.den) ^ 2 ≤ (b.num * a.den) ^ 2 := by
      simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using square
    exact Nat.not_lt_of_ge normalized strict

/-- The checker encloses the same bound used in the theorem. A caller
can refine the enclosure or propose a larger rational radius. -/
def checkSymmetryRadius (upperGain : ExactLog) (radius : QProb) (precision : PositiveRatio) : Bool :=
  decide (SignedRatio.LE ((mul upperGain.interpret bitConstant).enclose precision).upper
    (QProb.mul radius radius).toSignedRatio)

private theorem compareSquaredRationals (value radius : QProb)
    (bounded : LE (mul (ofSignedRatio value.toSignedRatio) (ofSignedRatio value.toSignedRatio))
      (ofSignedRatio (QProb.mul radius radius).toSignedRatio)) : QProb.LE value radius := by
  have convert : Equiv (mul (ofSignedRatio value.toSignedRatio) (ofSignedRatio value.toSignedRatio))
      (ofSignedRatio (QProb.mul value value).toSignedRatio) := by
    rw [QProb.toSignedRatio_mul]
    exact ofSignedRatio_mul value.toSignedRatio value.toSignedRatio
  have embedded := (le_congr convert (equiv_refl (ofSignedRatio (QProb.mul radius radius).toSignedRatio))).mp bounded
  have exactOrder := (ofSignedRatio_le_iff (QProb.mul value value).toSignedRatio (QProb.mul radius radius).toSignedRatio).mp embedded
  exact rationalSqrOrder value radius ((SignedRatio.toSignedRatio_le_iff (QProb.mul value value) (QProb.mul radius radius)).mp exactOrder)

private theorem checkedRadius_upper (gap : ExactLog) (radius : QProb) (precision : PositiveRatio)
    (accepted : checkSymmetryRadius gap radius precision = true) :
    LE (mul gap.interpret bitConstant) (ofSignedRatio (QProb.mul radius radius).toSignedRatio) := by
  let bound := mul gap.interpret bitConstant
  let upper := (bound.enclose precision).upper
  let square := (QProb.mul radius radius).toSignedRatio
  change decide (SignedRatio.LE upper square) = true at accepted
  have checked : SignedRatio.LE upper square := of_decide_eq_true accepted
  exact le_trans (bound.upper_bound precision) ((ofSignedRatio_le_iff upper square).mpr checked)

private theorem checkedRadius (law averaged : Distro A) (grid : EntropyGrid A) (gap : ExactLog)
    (radius : QProb) (precision : PositiveRatio)
    (proofBound : LE
      (mul (ofSignedRatio (law.totalVariation averaged grid).toSignedRatio)
        (ofSignedRatio (law.totalVariation averaged grid).toSignedRatio)) (mul gap.interpret bitConstant))
    (accepted : checkSymmetryRadius gap radius precision = true) :
    QProb.LE (law.totalVariation averaged grid) radius :=
  compareSquaredRationals (law.totalVariation averaged grid) radius
    (le_trans proofBound (checkedRadius_upper gap radius precision accepted))

private theorem radius_bounds_event (law averaged : Distro A) (grid : EntropyGrid A)
    (before : law.AlmostSurely (fun value => value ∈ grid.cells))
    (after : averaged.AlmostSurely (fun value => value ∈ grid.cells))
    (radius : QProb) (bound : QProb.LE (law.totalVariation averaged grid) radius) (event : Event A) :
    QProb.LE (law.record.probVal event) (QProb.add (averaged.record.probVal event) radius) ∧
    QProb.LE (averaged.record.probVal event) (QProb.add (law.record.probVal event) radius) := by
  have localBound := law.event_change_le_totalVariation averaged grid before after event
  exact ⟨QProb.le_trans localBound.1 (QProb.add_le_add (QProb.le_refl _) bound),
    QProb.le_trans localBound.2 (QProb.add_le_add (QProb.le_refl _) bound)⟩

/-- A successful rational radius check bounds every event simultaneously. -/
theorem symmetry_event_bound (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (radius : QProb) (precision : PositiveRatio)
    (accepted : checkSymmetryRadius (action.gain law grid support stable) radius precision = true)
    (event : Event A) :
    QProb.LE (law.record.probVal event) (QProb.add ((action.average law).record.probVal event) radius) ∧
    QProb.LE ((action.average law).record.probVal event) (QProb.add (law.record.probVal event) radius) :=
  radius_bounds_event law (action.average law) grid support (action.average_support law grid support stable) radius
    (checkedRadius law (action.average law) grid _ radius precision (action.symmetry_pinsker law grid support stable) accepted) event

private def searchRadii (denominator : Nat) (positive : 0 < denominator) : List QProb :=
  (List.range (denominator + 1)).map fun i => ⟨i, denominator, positive⟩

/-- Compute an outward rational event radius on a supplied mesh. If the
enclosure is too wide for any mesh point, the unit interval itself gives
the bound. The enclosure is evaluated once per search. -/
def entropyEventRadius (upperGain : ExactLog) (precision : PositiveRatio)
    (denominator : Nat) (positive : 0 < denominator) : QProb :=
  let upper := ((mul upperGain.interpret bitConstant).enclose precision).upper
  ((searchRadii denominator positive).find? fun radius =>
    decide (SignedRatio.LE upper (QProb.mul radius radius).toSignedRatio)).getD QProb.one

/-- The computed rational radius bounds both changes in every event,
including when the unit-radius fallback is selected. -/
theorem entropyEventRadius_valid (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (precision : PositiveRatio) (denominator : Nat) (positive : 0 < denominator) (event : Event A) :
    let radius := entropyEventRadius (action.gain law grid support stable) precision denominator positive
    QProb.LE (law.record.probVal event) (QProb.add ((action.average law).record.probVal event) radius) ∧
    QProb.LE ((action.average law).record.probVal event) (QProb.add (law.record.probVal event) radius) := by
  let passes := fun radius => checkSymmetryRadius (action.gain law grid support stable) radius precision
  change _ ∧ QProb.LE _ (QProb.add _ (((searchRadii denominator positive).find? passes).getD QProb.one))
  change QProb.LE (law.record.probVal event) (QProb.add ((action.average law).record.probVal event)
      (((searchRadii denominator positive).find? passes).getD QProb.one)) ∧ _
  cases sampled : (searchRadii denominator positive).find? passes with
  | some radius =>
      have checked : passes radius = true := List.find?_some sampled
      exact action.symmetry_event_bound law grid support stable radius precision checked event
  | none =>
      have oneLe (value : QProb) : QProb.LE QProb.one (QProb.add value QProb.one) :=
        QProb.le_congr (show QProb.Equiv (QProb.add QProb.zero QProb.one) QProb.one by decide)
          (QProb.equiv_refl _) (QProb.add_le_add (QProb.zero_le _) (QProb.le_refl _))
      exact ⟨QProb.le_trans (law.record.probVal_le_one event) (oneLe _),
        QProb.le_trans ((action.average law).record.probVal_le_one event) (oneLe _)⟩

end Thesis.Causality.FiniteSymmetry.Action
