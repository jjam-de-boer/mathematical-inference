import Thesis.Probability.Distros.SharedSeedCodeCliques
import Thesis.Probability.Distros.ConditionalProjection

/-!
# Reading the clique number from the exact cubic coefficient

The candidate cubic coefficient in bits is the following signed rational
multiplied by `1 / ln(2)`. The reduction uses its exact rational value in
natural-log units. Adding back the non-graph cubic term and scaling the
result produces `1 - 1/w`. Integer division then recovers `w` for any
rational presentation of that value, whether or not the fraction is reduced.
This algebra does not establish a bound for inferring the clique number
from a numerical estimate of seed entropy.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

private def cubicShift (size : Nat) : SignedRatio :=
  ⟨Int.ofNat ((size - 1) * (size - 2)), 6, by decide⟩

private def cliqueSignal (width : Nat) (positive : 0 < width) : SignedRatio :=
  ⟨Int.ofNat (width - 1), width, positive⟩

/-- The expected cubic term multiplied by `ln(2)`. This is a signed value,
for example when a graph has no local edges and there are at least three
accepted words. The expansion relating it to actual protocols is separate. -/
def normalizedCubic (size width : Nat) (positive : 0 < width) : SignedRatio :=
  SignedRatio.sub (SignedRatio.mul ⟨Int.ofNat (size * size), 2, by decide⟩
    (cliqueSignal width positive)) (cubicShift size)

/-- Undo the shift and the positive scale, using exact signed arithmetic. -/
def extractCliqueSignal (size : Nat) (positive : 0 < size) (coefficient : SignedRatio) : SignedRatio :=
  SignedRatio.mul ⟨2, size * size, Nat.mul_pos positive positive⟩
    (SignedRatio.add coefficient (cubicShift size))

private theorem extract_formula (size width : Nat) (positive : 0 < size) (nonzero : 0 < width) :
    SignedRatio.Equiv (extractCliqueSignal size positive (normalizedCubic size width nonzero))
      (cliqueSignal width nonzero) := by
  let inverse : SignedRatio := ⟨2, size * size, Nat.mul_pos positive positive⟩
  let scale : SignedRatio := ⟨Int.ofNat (size * size), 2, by decide⟩
  let signal := cliqueSignal width nonzero
  have cancel : SignedRatio.Equiv (SignedRatio.mul inverse scale) SignedRatio.one := by
    change (2 * (Int.ofNat (size * size))) * 1 = 1 * Int.ofNat ((size * size) * 2)
    simp only [Int.mul_one, Int.one_mul]
    exact Int.mul_comm ..
  exact SignedRatio.equiv_trans
    (SignedRatio.mul_congr (SignedRatio.equiv_refl inverse)
      (SignedRatio.sub_add_cancel (SignedRatio.mul scale signal) (cubicShift size)))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_assoc inverse scale signal))
      (SignedRatio.equiv_trans (SignedRatio.mul_congr cancel (SignedRatio.equiv_refl signal))
        (SignedRatio.one_mul signal)))

/-- Compute the reciprocal of one minus the normalized clique signal as
integer division. Correctness is promised on signals of the specified form. -/
def cliqueFromCubic (size : Nat) (positive : 0 < size) (coefficient : SignedRatio) : Nat :=
  let signal := extractCliqueSignal size positive coefficient
  signal.den / ((signal.den : Int) - signal.num).toNat

private theorem decode_signal (value : SignedRatio) (width : Nat) (positive : 0 < width)
    (exactSignal : SignedRatio.Equiv value (cliqueSignal width positive)) :
    value.den / ((value.den : Int) - value.num).toNat = width := by
  let den : Int := value.den
  let difference := den - value.num
  change value.num * (width : Int) = (Int.ofNat (width - 1)) * den at exactSignal
  have widthSplit : (width : Int) = (Int.ofNat (width - 1)) + 1 := by
    have split : width = (width - 1) + 1 := by omega
    simpa only [Int.natCast_add] using congrArg (fun k : Nat => (k : Int)) split
  have denSplit : den * (width : Int) = den * (Int.ofNat (width - 1)) + den := by
    calc
      _ = den * ((Int.ofNat (width - 1)) + 1) := congrArg (den * ·) widthSplit
      _ = _ := by simp only [Int.mul_add, Int.mul_one]
  have exactRemaining : difference * (width : Int) = den := by
    change (den - value.num) * (width : Int) = den
    rw [Int.sub_mul, exactSignal, denSplit, Int.mul_comm (Int.ofNat (width - 1)) den]
    omega
  have remainingPositive : 0 < difference := Int.pos_of_mul_pos_left
    (by rw [exactRemaining]; exact Int.ofNat_lt.mpr value.den_pos) (Int.ofNat_lt.mpr positive)
  have tickets : difference.toNat * width = value.den := by
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt remainingPositive)] using exactRemaining
  have positiveTickets : 0 < difference.toNat := by omega
  change value.den / difference.toNat = width
  rw [← tickets, Nat.mul_comm difference.toNat width, Nat.mul_div_cancel _ positiveTickets]

/-- An exact value of the normalized cubic coefficient determines the clique
number without requiring a rational optimizer for the entropy objective. -/
theorem cliqueFromCubic_correct (size width : Nat) (positive : 0 < size) (nonzero : 0 < width)
    (coefficient : SignedRatio) (exactValue : SignedRatio.Equiv coefficient (normalizedCubic size width nonzero)) :
    cliqueFromCubic size positive coefficient = width :=
  decode_signal _ _ nonzero (SignedRatio.equiv_trans
    (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.add_congr exactValue (SignedRatio.equiv_refl _)))
    (extract_formula size width positive nonzero))

/-- Recover the input clique number from the exact normalized cubic
coefficient associated with its graph code. The required definition of
`coefficient` is tied to that code's own cardinality and maximal local
clique. An input edge guarantees two distinct accepted words. -/
theorem GraphCode.recoverFromCubic {n : Nat} (graph : MotzkinStraus.Graph (Fin n))
    (largest : graph.LargestClique) (a b : Fin n) (active : graph.edge a b = true)
    (coefficient : SignedRatio)
    (exactValue : SignedRatio.Equiv coefficient
      (normalizedCubic (GraphCode.code graph).grid.cells.length (GraphCode.code graph).maxFlipCliqueSize
        ((GraphCode.code graph).maxFlipClique_positive (GraphCode.multiple_of_edge graph a b active)))) :
    cliqueFromCubic (GraphCode.code graph).grid.cells.length (GraphCode.code graph).positive coefficient =
      largest.vertices.length :=
  (cliqueFromCubic_correct _ _ (GraphCode.code graph).positive _ coefficient exactValue).trans
    (GraphCode.maxFlipCliqueSize_eq graph largest)

private def threeVertexComplete : MotzkinStraus.Graph (Fin 3) where
  edge i j := decide (i ≠ j)
  symmetric i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨Ne.symm, Ne.symm⟩
  loopless i := decide_eq_false (fun different => different rfl)

/-- The four-word even-parity code is the zero word plus the edge words
of the complete graph on three bits. It has a three-clique of two-flip
excursions. The four-word weight-one slice instead permits only swaps
between its sole occupied bit and one of three unoccupied coordinates. -/
theorem four_word_coefficients :
    let slice := Code.slice 4 ⟨1, by decide⟩
    let parity := GraphCode.code threeVertexComplete
    slice.grid.cells.length = 4 ∧ parity.grid.cells.length = 4 ∧
      slice.maxFlipCliqueSize = 2 ∧ parity.maxFlipCliqueSize = 3 ∧
      SignedRatio.Equiv (normalizedCubic 4 2 (by decide)) ⟨3, 1, by decide⟩ ∧
      SignedRatio.Equiv (normalizedCubic 4 3 (by decide)) ⟨13, 3, by decide⟩ := by
  decide +kernel

/-- The two-bit weight-one code permits one two-flip edge. The proposed
formula gives the normalized cubic value `1`; the exact frontier can
independently be expanded using its explicit two-bit mass formula. -/
theorem two_word_coefficient :
    let slice := Code.slice 2 ⟨1, by decide⟩
    slice.grid.cells.length = 2 ∧ slice.maxFlipCliqueSize = 2 ∧
      SignedRatio.Equiv (normalizedCubic 2 2 (by decide)) SignedRatio.one := by
  decide +kernel

end Thesis.Probability.Distros.SharedSeedAcceptance
