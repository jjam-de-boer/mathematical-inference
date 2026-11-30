import Thesis.Probability.AffineSupportBoundary
import Thesis.Probability.Distros.RationalSimplex
import Thesis.Probability.FiniteDenominatorClearing

namespace Thesis.Probability.Distros.RationalLinear

/-!
# A support-reducing improvement for exact rational moment equations

Clear both simplex vectors to a common positive denominator and use the
integer support step. The resulting vector remains on the same simplex
and preserves every exact linear moment. It improves the given signed
linear objective and drops a positive coordinate without adding any
positive coordinates. Its denominator is computed as part of the step.
-/

private def fractions (weights : Fin n → Nat) (den : Nat) (positive : 0 < den) : Fin n → SignedRatio :=
  fun i => ⟨(weights i : Int), den, positive⟩

private theorem dot_fractions (coefficients : Fin n → Int) (weights : Fin n → Nat)
    (den : Nat) (positive : 0 < den) :
    SignedRatio.Equiv (dot n coefficients (fractions weights den positive))
      ⟨IntegerLinearAlgebra.dot coefficients (fun i => (weights i : Int)), den, positive⟩ := by
  induction n with
  | zero =>
    change (0 : Int) * den = 0 * (1 : Int)
    rw [Int.zero_mul, Int.zero_mul]
  | succ n ih =>
    let last := Fin.last n
    let final : SignedRatio := ⟨coefficients last * (weights last : Int), den, positive⟩
    have final_eq : SignedRatio.Equiv (SignedRatio.scaleInt (coefficients last) (fractions weights den positive last))
        final := by
      simp only [SignedRatio.scaleInt, SignedRatio.mul, fractions, final, Nat.one_mul]
      exact SignedRatio.equiv_refl _
    refine SignedRatio.equiv_trans (SignedRatio.add_congr final_eq
      (ih (fun i => coefficients i.castSucc) (fun i => weights i.castSucc))) ?_
    simp only [SignedRatio.Equiv, SignedRatio.add, final, Int.natCast_mul,
      IntegerLinearAlgebra.dot_succ, Int.add_mul]
    ac_rfl

private def naturalWeights {values : Fin n → SignedRatio}
    (cleared : FiniteDenominatorClearing.Cleared values) : Fin n → Nat :=
  fun i => (cleared.numerator i).toNat

private theorem naturalWeights_represents {values : Fin n → SignedRatio}
    (cleared : FiniteDenominatorClearing.Cleared values)
    (nonnegative : ∀ index, SignedRatio.Nonnegative (values index)) (i : Fin n) :
    SignedRatio.Equiv (fractions (naturalWeights cleared) cleared.denominator cleared.positive i) (values i) := by
  have valid : 0 ≤ cleared.numerator i :=
    (SignedRatio.nonnegative_congr (cleared.represents i)).mpr (nonnegative i)
  change (Int.ofNat (cleared.numerator i).toNat) * (values i).den =
    (values i).num * cleared.denominator
  rw [show Int.ofNat (cleared.numerator i).toNat = cleared.numerator i from
    ConstructiveInteger.toNat_cast _ valid]
  exact cleared.represents i

private theorem scale_fractions (weights : Fin n → Nat) (den factor : Nat)
    (positive : 0 < den) (factorPositive : 0 < factor) (i : Fin n) :
    SignedRatio.Equiv (fractions (fun index => weights index * factor)
      (den * factor) (Nat.mul_pos positive factorPositive) i) (fractions weights den positive i) := by
  simp only [fractions, SignedRatio.Equiv, Int.natCast_mul]
  ac_rfl

private theorem zeros_iff (left right : SignedRatio) (same : SignedRatio.Equiv left right) :
    left.num = 0 ↔ right.num = 0 :=
  (SignedRatio.equiv_zero_iff left).symm.trans
    ((show SignedRatio.Equiv left SignedRatio.zero ↔ SignedRatio.Equiv right SignedRatio.zero from
      ⟨fun zero => SignedRatio.equiv_trans (SignedRatio.equiv_symm same) zero,
        fun zero => SignedRatio.equiv_trans same zero⟩).trans (SignedRatio.equiv_zero_iff right))

private theorem num_matches (left right : SignedRatio) (same : SignedRatio.Equiv left right)
    (den : left.den = right.den) : left.num = right.num := by
  change left.num * (right.den : Int) = right.num * (left.den : Int) at same
  rw [den] at same
  exact Int.eq_of_mul_eq_mul_right (by have positive := right.den_pos; omega) same

private theorem scaledObjective (den factor : Nat) (positive : 0 < den)
    (factorPositive : 0 < factor) {current moved : Int} (improved : (factor : Int) * current ≤ moved) :
    SignedRatio.LE ⟨current, den, positive⟩ ⟨moved, den * factor, Nat.mul_pos positive factorPositive⟩ := by
  apply (SignedRatio.le_iff_cross _ _).mpr
  change current * ((↑(den * factor) : Int)) ≤ moved * (den : Int)
  rw [Int.natCast_mul]
  calc
    _ = ((factor : Int) * current) * (den : Int) := by ac_rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right improved (Int.natCast_nonneg _)

/-- An actual improved vector, with a strict reduction of its positive
coordinates and unchanged linear moments. -/
theorem moveAway (matrix : IntegerLinearAlgebra.Matrix rows n)
    (current reference : Fin n → SignedRatio)
    (valid : Simplex current) (referenceValid : Simplex reference)
    (moments : ∀ row, SignedRatio.Equiv (dot n (matrix row) current) (dot n (matrix row) reference))
    (supported : ∀ i, (current i).num = 0 → (reference i).num = 0)
    (objective : Fin n → Int)
    (worse : ¬ SignedRatio.LE (dot n objective current) (dot n objective reference)) :
    ∃ moved : Fin n → SignedRatio, Simplex moved ∧
      (∀ row, SignedRatio.Equiv (dot n (matrix row) moved) (dot n (matrix row) current)) ∧
      (∀ i, (current i).num = 0 → (moved i).num = 0) ∧
      (∃ i, 0 < (current i).num ∧ (moved i).num = 0) ∧
      SignedRatio.LE (dot n objective current) (dot n objective moved) := by
  let first := FiniteDenominatorClearing.clear current
  let second := FiniteDenominatorClearing.clear reference
  let den := first.denominator * second.denominator
  let denPositive := Nat.mul_pos first.positive second.positive
  let x : Fin n → Nat := fun i => naturalWeights first i * second.denominator
  let y : Fin n → Nat := fun i => naturalWeights second i * first.denominator
  have xRep i : SignedRatio.Equiv (fractions x den denPositive i) (current i) :=
    SignedRatio.equiv_trans (scale_fractions (naturalWeights first) _ _ first.positive second.positive i)
      (naturalWeights_represents first valid.1 i)
  have yRep i : SignedRatio.Equiv (fractions y den denPositive i) (reference i) := by
    have same := scale_fractions (naturalWeights second) second.denominator first.denominator second.positive first.positive i
    refine SignedRatio.equiv_trans ?_ (naturalWeights_represents second referenceValid.1 i)
    simpa only [SignedRatio.Equiv, fractions, y, den, Nat.mul_comm second.denominator first.denominator] using same
  let intDot (coefficients : Fin n → Int) (weights : Fin n → Nat) :=
    IntegerLinearAlgebra.dot coefficients (fun i => (weights i : Int))
  have xDot (coefficients : Fin n → Int) :
      SignedRatio.Equiv ⟨intDot coefficients x, den, denPositive⟩ (dot n coefficients current) :=
    SignedRatio.equiv_trans (SignedRatio.equiv_symm (dot_fractions coefficients x den denPositive))
      (dot_congr n coefficients _ _ xRep)
  have yDot (coefficients : Fin n → Int) :
      SignedRatio.Equiv ⟨intDot coefficients y, den, denPositive⟩ (dot n coefficients reference) :=
    SignedRatio.equiv_trans (SignedRatio.equiv_symm (dot_fractions coefficients y den denPositive))
      (dot_congr n coefficients _ _ yRep)
  have sameInt (coefficients : Fin n → Int)
      (same : SignedRatio.Equiv (dot n coefficients current) (dot n coefficients reference)) :
      intDot coefficients y = intDot coefficients x :=
    num_matches _ _ (SignedRatio.equiv_trans (yDot coefficients)
      (SignedRatio.equiv_symm (SignedRatio.equiv_trans (xDot coefficients) same))) rfl
  have sameMass := sameInt (fun _ => 1) (SignedRatio.equiv_trans valid.2 (SignedRatio.equiv_symm referenceValid.2))
  have zeros (i : Fin n) (atZero : x i = 0) : y i = 0 := by
    have currentZero := (zeros_iff _ _ (xRep i)).mp (congrArg Int.ofNat atZero)
    have referenceZero := (zeros_iff _ _ (yRep i)).mpr (supported i currentZero)
    exact Int.ofNat.inj referenceZero
  have worseInt : intDot objective y < intDot objective x := by
    apply Int.lt_of_not_ge
    intro order
    apply worse
    apply (SignedRatio.le_congr (xDot objective) (yDot objective)).mp
    apply (SignedRatio.le_iff_cross _ _).mpr
    exact Int.mul_le_mul_of_nonneg_right order (Int.natCast_nonneg den)
  let direction : Fin n → Int := fun i => (y i : Int) - (x i : Int)
  have massZero : IntegerLinearAlgebra.dot (fun _ => 1) direction = 0 := by
    unfold direction
    rw [AffineSupportReduction.dot_sub_right]
    exact Int.sub_eq_zero.mpr sameMass
  have objectiveNegative : IntegerLinearAlgebra.dot objective direction < 0 := by
    unfold direction
    rw [AffineSupportReduction.dot_sub_right]
    exact Int.sub_neg_of_lt worseInt
  rcases AffineSupportReduction.exists_positive_of_objective_negative direction objective massZero objectiveNegative with
    ⟨anchor, anchorPositive⟩
  have increasing : x anchor < y anchor := by
    change 0 < (y anchor : Int) - (x anchor : Int) at anchorPositive
    omega
  let step := AffineSupportReduction.boundaryAway matrix x y objective anchor increasing
    sameMass (fun row => sameInt (matrix row) (moments row)) zeros worseInt
  let moved := fractions step.newWeights (den * step.factor) (Nat.mul_pos denPositive step.factor_positive)
  have movedDot (coefficients : Fin n → Int)
      (scaled : intDot coefficients step.newWeights = (step.factor : Int) * intDot coefficients x) :
      SignedRatio.Equiv (dot n coefficients moved) (dot n coefficients current) := by
    refine SignedRatio.equiv_trans (dot_fractions coefficients step.newWeights _ _) ?_
    refine SignedRatio.equiv_trans ?_ (xDot coefficients)
    change (intDot coefficients step.newWeights) * (den : Int) =
      intDot coefficients x * ((↑(den * step.factor) : Int))
    simp only [scaled, den, Int.natCast_mul]
    ac_rfl
  refine ⟨moved, ⟨fun i => Int.natCast_nonneg (step.newWeights i),
    SignedRatio.equiv_trans (movedDot (fun _ => 1) step.mass_scaled) valid.2⟩,
    fun row => movedDot (matrix row) (step.moments_scaled row), ?_, ?_, ?_⟩
  · intro i currentZero
    have xZero := Int.ofNat.inj ((zeros_iff _ _ (xRep i)).mpr currentZero)
    exact congrArg Int.ofNat (step.preserves_zero i xZero)
  · refine ⟨step.dropped, ?_, congrArg Int.ofNat step.dropped_zero⟩
    have nonnegative := valid.1 step.dropped
    have notZero : (current step.dropped).num ≠ 0 := by
      intro zero
      have oldZero := Int.ofNat.inj ((zeros_iff _ _ (xRep step.dropped)).mpr zero)
      exact (Nat.ne_of_gt step.dropped_positive) oldZero
    change 0 ≤ (current step.dropped).num at nonnegative
    omega
  · exact (SignedRatio.le_congr (xDot objective)
      (SignedRatio.equiv_symm (dot_fractions objective step.newWeights _ _))).mp
        (scaledObjective den step.factor denPositive step.factor_positive (Int.le_of_lt step.objective_improves))

end Thesis.Probability.Distros.RationalLinear
