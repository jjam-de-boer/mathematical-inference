import Thesis.Probability.Distros.SharedSeedCubicWitness
import Thesis.Probability.Distros.SharedSeedTwoBitTaylor
import Thesis.Probability.Distros.ConditionalProjection

/-!
# Reading the clique number from the exact cubic coefficient

The cubic coefficient in bits is the following signed rational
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
accepted words. Its equality with the coefficient in the frontier theorem is given below. -/
def normalizedCubic (size width : Nat) (positive : 0 < width) : SignedRatio :=
  SignedRatio.sub (SignedRatio.mul ⟨Int.ofNat (size * size), 2, by decide⟩
    (cliqueSignal width positive)) (cubicShift size)

/-- The gap between two ordered candidate cubic values. The quadratic
part of the frontier does not enter this calculation, and the same
one-flip cubic shift cancels on both sides. For consecutive widths
this gives `size² / (2 * low * (low + 1))`. -/
theorem normalizedCubic_gap (size low high : Nat) (positive : 0 < low) (order : low ≤ high) :
    let highPos := Nat.lt_of_lt_of_le positive order
    let gap : QProb := ⟨size * size * (high-low), 2 * low * high,
      Nat.mul_pos (Nat.mul_pos (by decide) positive) highPos⟩
    SignedRatio.Equiv (SignedRatio.sub (normalizedCubic size high highPos)
      (normalizedCubic size low positive)) gap.toSignedRatio := by
  let highPos := Nat.lt_of_lt_of_le positive order
  let k : SignedRatio := ⟨Int.ofNat (size*size),2,by decide⟩
  let shift := cubicShift size
  let a := cliqueSignal high highPos
  let b := cliqueSignal low positive
  let diff : SignedRatio := ⟨Int.ofNat (high-low),low*high,Nat.mul_pos positive highPos⟩
  have canceled : SignedRatio.Equiv (SignedRatio.sub (SignedRatio.sub (SignedRatio.mul k a) shift)
      (SignedRatio.sub (SignedRatio.mul k b) shift)) (SignedRatio.sub (SignedRatio.mul k a) (SignedRatio.mul k b)) :=
    SignedRatio.equiv_trans (SignedRatio.sub_add_sub _ _ _ _)
      (SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _)
        ((SignedRatio.sub_equiv_zero_iff _ _).mpr (SignedRatio.equiv_refl _))) (SignedRatio.add_zero _))
  have signal : SignedRatio.Equiv (SignedRatio.sub a b) diff := by
    change (((high-1 : Nat) : Int)*(low : Int) + (-((low-1 : Nat) : Int))*(high : Int)) *
      ((low*high : Nat) : Int) = ((high-low : Nat) : Int)*((high*low : Nat) : Int)
    rw [Int.natCast_sub (show 1 ≤ high from highPos), Int.natCast_sub (show 1 ≤ low from positive),
      Int.natCast_sub order, Nat.mul_comm high low]
    simp only [Int.natCast_one, Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_comm (high : Int) (low : Int)]
    have numerator : (low : Int) * high - low + -((low : Int) * high - high) = (high : Int) - low := by omega
    rw [numerator, Int.sub_mul]
  refine SignedRatio.equiv_trans canceled (SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_sub _ _ _))
    (SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) signal) ?_))
  change ((↑(size*size) : Int)*↑(high-low))*↑(2*low*high : Nat) =
    (↑(size*size*(high-low)) : Int)*↑(2*(low*high) : Nat)
  rw [Int.natCast_mul (size*size) (high-low), Nat.mul_assoc]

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

/-- The two-bit weight-one code permits one two-flip edge. The frontier
formula gives the normalized cubic value `1`; the exact frontier can
independently be expanded using its explicit two-bit mass formula. -/
theorem two_word_coefficient :
    let slice := Code.slice 2 ⟨1, by decide⟩
    slice.grid.cells.length = 2 ∧ slice.maxFlipCliqueSize = 2 ∧
      SignedRatio.Equiv (normalizedCubic 2 2 (by decide)) SignedRatio.one := by
  decide +kernel


/-- The exact cubic coefficient in the proved frontier, in natural
entropy units. It is an executable signed rational even though the
entropy objective itself uses constructive logarithms. -/
def Code.frontierCubicCoefficient {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length) : SignedRatio :=
  normalizedCubic code.grid.cells.length code.maxFlipCliqueSize (code.maxFlipClique_positive many)

open ConstructiveReal in
/-- The polynomial proved by `Code.cubic_frontier` has exactly the
normalized signed coefficient used by graph recovery. -/
theorem Code.cliqueSavingPolynomial_normalized {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (d : QProb) :
    Equiv (code.cliqueSavingPolynomial many d) (quadraticCubic (ofSignedRatio code.quadraticCoefficient.toSignedRatio)
      (ofSignedRatio (code.frontierCubicCoefficient many)) (ofSignedRatio d.toSignedRatio)) := by
  let N := code.grid.cells.length
  let w := code.maxFlipCliqueSize
  let j := (QProb.ofNat (N-1)).toSignedRatio
  let jm1 : SignedRatio := ⟨Int.ofNat (N-2),1,by decide⟩
  let sixth : SignedRatio := ⟨1,6,by decide⟩
  have exactSub : (Int.ofNat (N-1) : Int)-1 = Int.ofNat (N-2) := by
    have nat : (N-2)+1 = N-1 := by omega
    have cast : (Int.ofNat (N-2) : Int)+1 = Int.ofNat (N-1) := by
      simpa only [Int.natCast_add,Int.natCast_one] using congrArg (fun k : Nat => (k : Int)) nat
    omega
  have shift : Equiv (sub (ofSignedRatio j) one) (ofSignedRatio jm1) := by
    refine equiv_trans (ofSignedRatio_sub _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv,SignedRatio.sub,SignedRatio.add,SignedRatio.neg,SignedRatio.one,
      QProb.toSignedRatio,QProb.ofNat,j,jm1,Nat.mul_one,Int.mul_one,Int.natCast_one]
    exact exactSub
  have third : Equiv code.oneFlipThird (ofSignedRatio (cubicShift N)) := by
    refine equiv_trans (mul_congr (mul_congr (equiv_refl (ofSignedRatio j)) shift) (equiv_refl (ofSignedRatio sixth))) ?_
    refine equiv_trans (mul_congr (ofSignedRatio_mul _ _) (equiv_refl _)) (equiv_trans (ofSignedRatio_mul _ _)
      ((ofSignedRatio_equiv_iff _ _).mpr ?_))
    simp only [j,jm1,sixth,SignedRatio.Equiv,SignedRatio.mul,cubicShift,QProb.toSignedRatio,QProb.ofNat,
      Nat.mul_one,Nat.one_mul,Int.mul_one]
    change (↑(N-1) : Int)*↑(N-2)*6 = (↑((N-1)*(N-2)) : Int)*6
    rw [Int.natCast_mul]
  have clique : Equiv (ofSignedRatio (code.cliqueThird many).toSignedRatio)
      (ofSignedRatio (SignedRatio.mul ⟨Int.ofNat (N*N),2,by decide⟩ (cliqueSignal w (code.maxFlipClique_positive many)))) := by
    apply (ofSignedRatio_equiv_iff _ _).mpr
    simp only [cliqueThird,maxCliqueFactor,cliqueSignal,w,N,QProb.toSignedRatio,QProb.scale,SignedRatio.Equiv,
      SignedRatio.mul,Int.natCast_mul]
    change (↑N : Int)*↑N*↑(w-1)*(2*↑w) = (↑(N*N) : Int)*↑(w-1)*(2*↑w)
    rw [Int.natCast_mul]
  have coefficient := equiv_trans (add_congr clique (neg_congr third)) (ofSignedRatio_sub _ _)
  exact add_congr (equiv_refl _) (mul_congr coefficient (equiv_refl _))

/-- An exact cubic coefficient of the frontier on the encoded
acceptance set recovers the input graph's clique number. The separate
`GraphCode.bit_size_polynomial` bound measures the length of the
explicit code produced by the reduction. -/
theorem GraphCode.recoverFrontierClique {n : Nat} (graph : MotzkinStraus.Graph (Fin n))
    (largest : graph.LargestClique) (a b : Fin n) (active : graph.edge a b = true)
    (coefficient : SignedRatio)
    (agrees : SignedRatio.Equiv coefficient
      ((GraphCode.code graph).frontierCubicCoefficient (GraphCode.multiple_of_edge graph a b active))) :
    cliqueFromCubic (GraphCode.code graph).grid.cells.length (GraphCode.code graph).positive coefficient =
      largest.vertices.length := GraphCode.recoverFromCubic graph largest a b active coefficient agrees

/-- Both codes have four accepted words. Their asymptotic frontier
coefficients differ. -/
theorem four_word_frontier_coefficients :
    let slice := Code.slice 4 ⟨1,by decide⟩
    let parity := GraphCode.code threeVertexComplete
    SignedRatio.Equiv (slice.frontierCubicCoefficient (by decide)) ⟨3,1,by decide⟩ ∧
      SignedRatio.Equiv (parity.frontierCubicCoefficient (by decide)) ⟨13,3,by decide⟩ := by
  decide +kernel

open ConstructiveReal in
/-- The general polynomial specializes to the exact two-bit frontier's
Taylor polynomial on its whole validated interval. -/
theorem two_word_frontier_check (rate : QProb) (positive : 0 < rate.num) (unit : QProb.LE rate QProb.one)
    (small : QProb.LE (otherMass rate) ⟨1,4,by decide⟩) :
    let code := Code.slice 2 ⟨1,by decide⟩
    let d := otherMass rate
    let D := ofSignedRatio d.toSignedRatio
    let P := code.cliqueSavingPolynomial (by decide) d
    let saving := mul (ExactLog.sub code.logSize (twoBitFrontier rate positive)).interpret lnTwo
    LE P saving ∧ LE saving (add P (mul (ofSignedRatio ⟨38,1,by decide⟩) (mul (mul D D) (mul D D)))) := by
  let code := Code.slice 2 ⟨1,by decide⟩
  let d := otherMass rate
  let D := ofSignedRatio d.toSignedRatio
  have formula := code.cliqueSavingPolynomial_normalized (by decide) d
  have coefficient : SignedRatio.Equiv (code.frontierCubicCoefficient (by decide)) SignedRatio.one := by decide +kernel
  have half : Equiv (ofSignedRatio code.quadraticCoefficient.toSignedRatio) (ofSignedRatio ⟨1,2,by decide⟩) := by
    apply (ofSignedRatio_equiv_iff _ _).mpr
    decide +kernel
  have closed : Equiv (code.cliqueSavingPolynomial (by decide) d)
      (add (mul (mul D D) (ofSignedRatio ⟨1,2,by decide⟩)) (mul D (mul D D))) := by
    refine equiv_trans formula (add_congr (equiv_trans (mul_congr half (equiv_refl _)) (mul_comm _ _)) ?_)
    exact equiv_trans (mul_congr ((ofSignedRatio_equiv_iff _ _).mpr coefficient) (equiv_refl _)) (one_mul _)
  have both := twoBitFrontier_taylor rate positive unit small
  exact ⟨(le_congr (equiv_symm closed) (equiv_refl _)).mp both.1,
    (le_congr (equiv_refl _) (add_congr (equiv_symm closed) (equiv_refl _))).mp both.2⟩

end Thesis.Probability.Distros.SharedSeedAcceptance
