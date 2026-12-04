import Thesis.Probability.RelativeLogBins
import Thesis.Probability.PositiveMonomialChart
import Thesis.Probability.PositiveRatioScaledPowers

/-!
# Feasible logarithmic charts and their rational realizations

The chart rows mention rational bin endpoints and integer coefficients.
They can be solved before choosing a base or an exponent denominator.
After a common denominator has been chosen, any positive rational input
profile lies in a covering chart. Its scaled real logarithms satisfy
the chart rows, so the rational solver cannot refute that chart. The
rational scores returned by the solver produce an actual rational
weight vector in the same chart.
-/

namespace Thesis.Probability.RelativeLogBins

open ConstructiveReal Distros.RationalLinear

namespace Grid

variable (grid : Grid)

def upperScore (k : Nat) : SignedRatio := ⟨-(k : Int), grid.resolution, Nat.zero_lt_of_lt grid.wide⟩

def scale (multiple : Nat) (positive : 0 < multiple) : ConstructiveReal :=
  (ExactLog.log ((grid.base multiple positive).pow (grid.resolution * multiple))).interpret

theorem one_le_scale (multiple : Nat) (positive : 0 < multiple) :
    LE (ofSignedRatio PositiveRatio.one.toSignedRatio) (grid.scale multiple positive) := by
  have lower : ExactLog.LE (ExactLog.ofSignedRatio SignedRatio.one)
      (ExactLog.log ((grid.base multiple positive).pow (grid.resolution * multiple))) :=
    (ExactLog.log_le_log_iff (PositiveRatio.ofNat 2 (by decide)) _).mpr
      (PositiveRatio.two_le_nearOne_pow_self _ _)
  exact (le_congr (ExactLog.interpret_ofSignedRatio SignedRatio.one) (equiv_refl _)).mp (ExactLog.interpret_mono lower)

theorem log_edge (multiple : Nat) (positive : 0 < multiple) (k : Nat) :
    Equiv (ExactLog.log (grid.edge multiple positive k)).interpret
      (mul (grid.scale multiple positive) (ofSignedRatio (grid.upperScore k))) := by
  unfold edge
  rw [← PositiveRatio.powInt_neg_natCast]
  apply RationalScore.log_powInt_scaled
  simp only [upperScore, Int.natCast_mul, Int.neg_mul, Int.mul_neg]
  ac_rfl

private theorem log_inverse_edge (multiple : Nat) (positive : 0 < multiple) (k : Nat) :
    Equiv (ExactLog.log (grid.edge multiple positive k).inv).interpret
      (mul (grid.scale multiple positive) (ofSignedRatio (SignedRatio.neg (grid.upperScore k)))) := by
  rw [ExactLog.log_inv]
  refine equiv_trans (ExactLog.interpret_neg _) (equiv_trans (neg_congr (grid.log_edge multiple positive k)) ?_)
  exact equiv_trans (equiv_symm (mul_neg _ _))
    (mul_congr (equiv_refl _) (equiv_symm (ofSignedRatio_neg _)))

def rows (term : PositiveMonomial variables) (bin : grid.Bin) : List (Inequality variables) :=
  ⟨term.coefficients, grid.upperScore bin.val⟩ ::
    if bin.val < grid.count then
      [⟨term.inverse.coefficients, SignedRatio.neg (grid.upperScore (bin.val + 1))⟩]
    else []

private theorem compare_scaled_log (multiple : Nat) (positive : 0 < multiple)
    (term : PositiveMonomial variables) (weights : Fin variables → PositiveRatio)
    (coordinates : Fin variables → ConstructiveReal)
    (scaled : ∀ i, Equiv (ExactLog.log (weights i)).interpret (mul (grid.scale multiple positive) (coordinates i)))
    (bound : PositiveRatio) (score : SignedRatio)
    (boundLog : Equiv (ExactLog.log bound).interpret (mul (grid.scale multiple positive) (ofSignedRatio score))) :
    (⟨term.coefficients, score⟩ : Inequality variables).RealHolds coordinates ↔
      PositiveRatio.LE (term.evaluate weights) bound := by
  unfold Inequality.RealHolds
  refine (mul_le_mul_positive_iff (grid.scale multiple positive) PositiveRatio.one
    (grid.one_le_scale multiple positive) _ _).symm.trans ?_
  refine (le_congr (term.scaled_realDot_log weights _ coordinates scaled) boundLog).symm.trans ?_
  exact (ExactLog.interpret_le_iff _ _).trans (ExactLog.log_le_log_iff _ _)

/-- The regular-bin lower bound is stored as an upper bound on the
inverse monomial. It disappears exactly for the tail bin. -/
theorem single_rows_iff (multiple : Nat) (positive : 0 < multiple)
    (term : PositiveMonomial variables) (weights : Fin variables → PositiveRatio)
    (coordinates : Fin variables → ConstructiveReal)
    (scaled : ∀ i, Equiv (ExactLog.log (weights i)).interpret (mul (grid.scale multiple positive) (coordinates i)))
    (bin : grid.Bin) :
    RealSatisfies (grid.rows term bin) coordinates ↔ grid.Contains multiple positive bin (term.evaluate weights) := by
  have upper := grid.compare_scaled_log multiple positive term weights coordinates scaled
    (grid.edge multiple positive bin.val) (grid.upperScore bin.val) (grid.log_edge multiple positive bin.val)
  have lower := (grid.compare_scaled_log multiple positive term.inverse weights coordinates scaled
    (grid.edge multiple positive (bin.val + 1)).inv (SignedRatio.neg (grid.upperScore (bin.val + 1)))
    (grid.log_inverse_edge multiple positive (bin.val + 1))).trans (PositiveRatio.inv_le_inv_iff _ _)
  by_cases regular : bin.val < grid.count
  · simp only [rows, if_true, RealSatisfies, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Contains, regular, true_implies]
    exact and_congr upper lower
  · simp only [rows, if_false, RealSatisfies, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Contains, regular, false_implies, and_true]
    exact upper

def chartRows (terms : Fin slots → PositiveMonomial variables) (bins : Fin slots → grid.Bin) :
    List (Inequality variables) :=
  (List.finRange slots).flatMap (fun i => grid.rows (terms i) (bins i))

theorem chart_rows_iff (multiple : Nat) (positive : 0 < multiple)
    (terms : Fin slots → PositiveMonomial variables) (bins : Fin slots → grid.Bin)
    (weights : Fin variables → PositiveRatio) (coordinates : Fin variables → ConstructiveReal)
    (scaled : ∀ i, Equiv (ExactLog.log (weights i)).interpret (mul (grid.scale multiple positive) (coordinates i))) :
    RealSatisfies (grid.chartRows terms bins) coordinates ↔
      ∀ i, grid.Contains multiple positive (bins i) ((terms i).evaluate weights) := by
  constructor
  · intro satisfied i
    apply (grid.single_rows_iff multiple positive (terms i) weights coordinates scaled (bins i)).mp
    intro row listed
    exact satisfied row (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, listed⟩)
  · intro covered row listed
    obtain ⟨i, _, localRow⟩ := List.mem_flatMap.mp listed
    exact (grid.single_rows_iff multiple positive (terms i) weights coordinates scaled (bins i)).mpr
      (covered i) row localRow

structure Representative (terms : Fin slots → PositiveMonomial variables) where
  bins : Fin slots → grid.Bin
  scores : Fin variables → SignedRatio
  feasible : Satisfies (grid.chartRows terms bins) scores

def binPatterns (slots : Nat) : List (Fin slots → grid.Bin) :=
  FiniteProduct.enumeration slots (fun _ => grid.Bin) (fun _ => List.finRange _)

private def representative (terms : Fin slots → PositiveMonomial variables) (bins : Fin slots → grid.Bin) :
    Option (grid.Representative terms) :=
  match solvePruned variables (grid.chartRows terms bins) with
  | .feasible values valid => some ⟨bins, values, valid⟩
  | .infeasible _ => none

/-- Enumeration is finite, including for no nonpivot monomials. Each
chart contributes exactly one score vector when feasible. -/
def search (terms : Fin slots → PositiveMonomial variables) : List (grid.Representative terms) :=
  (grid.binPatterns slots).filterMap (grid.representative terms)

/-- A covered bin pattern appears in the actual rational search results.
The logarithms of the concrete input weights justify keeping its
pattern even when those logarithms are irrational. -/
theorem search_covers (multiple : Nat) (positive : 0 < multiple)
    (terms : Fin slots → PositiveMonomial variables) (weights : Fin variables → PositiveRatio)
    (bounded : ∀ i, PositiveRatio.LE ((terms i).evaluate weights) PositiveRatio.one) :
    ∃ selected ∈ grid.search terms,
      ∀ i, grid.Contains multiple positive (selected.bins i) ((terms i).evaluate weights) := by
  let choice (i : Fin slots) := grid.locate multiple positive ((terms i).evaluate weights) (bounded i)
  let bins : Fin slots → grid.Bin := fun i => (choice i).val
  have valid (i : Fin slots) : grid.Contains multiple positive (bins i) ((terms i).evaluate weights) := (choice i).property
  have listed : bins ∈ grid.binPatterns slots :=
    FiniteProduct.enumeration_complete slots (fun _ => grid.Bin) _ (fun _ b => List.mem_finRange b) bins
  cases result : solvePruned variables (grid.chartRows terms bins) with
  | feasible values feasible =>
    exact ⟨⟨bins, values, feasible⟩, List.mem_filterMap.mpr ⟨bins, listed, by simp only [representative, result]⟩, valid⟩
  | infeasible certificate =>
    let coordinates := PositiveMonomial.logCoordinates weights (grid.scale multiple positive) PositiveRatio.one
      (grid.one_le_scale multiple positive)
    have scaled := PositiveMonomial.logCoordinates_scaled weights (grid.scale multiple positive) PositiveRatio.one
      (grid.one_le_scale multiple positive)
    have satisfied := (grid.chart_rows_iff multiple positive terms bins weights coordinates scaled).mpr valid
    exact (certificate.not_real ⟨coordinates, satisfied⟩).elim

def Representative.weights {terms : Fin slots → PositiveMonomial variables} (rep : grid.Representative terms)
    (multiple : Nat) (positive : 0 < multiple) : Fin variables → PositiveRatio :=
  fun i => (grid.base multiple positive).powerScore (grid.resolution * multiple) (rep.scores i)

/-- The representative is realized after choosing the common multiple,
and the reconstructed ratios satisfy both closed endpoints of its
original chart. -/
theorem Representative.contains {terms : Fin slots → PositiveMonomial variables} (rep : grid.Representative terms)
    (multiple : Nat) (positive : 0 < multiple) (divides : ∀ i, (rep.scores i).den ∣ grid.resolution * multiple) :
    ∀ i, grid.Contains multiple positive (rep.bins i) ((terms i).evaluate (rep.weights grid multiple positive)) := by
  let coordinates := fun i => ofSignedRatio (rep.scores i)
  have scaled := fun i => RationalScore.log_powerScore (grid.base multiple positive) (grid.resolution * multiple)
    (rep.scores i) (divides i)
  apply (grid.chart_rows_iff multiple positive terms rep.bins (rep.weights grid multiple positive) coordinates scaled).mp
  intro row listed
  exact (le_congr (realDot_ofSignedRatio _ _ _) (equiv_refl _)).mpr
    ((ofSignedRatio_le_iff _ _).mpr (rep.feasible row listed))

end Grid
end Thesis.Probability.RelativeLogBins
