import Thesis.Probability.Distros.SharedSeedCubicCoefficient

/-!
# Finite-precision queries to the seed-entropy frontier

The oracle reports saving in natural units at a declared at-least
acceptance threshold. It does not have to produce a minimizing seed.
The universal upper comparison and arbitrarily close rational witnesses
specify the value even when an optimum is not attained.

There are two error budgets. The published quartic bound controls the
error of the cubic polynomial, and the query tolerance controls the
accuracy of the returned value. Both will be smaller than the spacing
between candidate clique contributions at the chosen rejection rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision

open ConstructiveReal

local instance frontierPrecisionWordEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Evaluate the existing remainder constant directly from the code
size and dimension. In particular a query constructor never evaluates
`bestCenter`, a local maximum clique, or a seed protocol. -/
def quarticCount (n size : Nat) : Nat :=
  let width := size * (n + 2)
  let transfer := 15 * width * width + n*n*(4*size)
  let quadratic := size*(width+size)*transfer + 10*width*width*width
  let concentration := quadratic + size*size
  let peak := 2*concentration
  let sharp := 3*concentration + (size*(n+2+3*concentration))*(4*size) +
    (2*(n*n*n))*(4*size)*(4*size)
  let transferError := size*(sharp+peak*transfer)+size*size*transfer*transfer
  let momentError := size*(peak+transfer)*(width*width+size*(width+size))
  let taylorError := 32*width*width*width*width
  let witnessTransfer := n*n*(2*size)
  let witnessError := size*(size*(2*witnessTransfer))
  let precisionError := size-1+6*(size*size)
  (transferError+momentError+taylorError) + (witnessError+momentError+precisionError)

theorem quarticCount_eq {n : Nat} (code : Code n) :
    quarticCount n code.grid.cells.length = code.cubicFrontierConstant := rfl

/-- `1 / budgetDenominator` lies in the existing Taylor interval.
The second summand also makes the quartic allowance at most one eighth
of the uniform spacing times the cube of the rejection budget. The
extra ticket makes this presentation positive on all natural inputs. -/
def budgetDenominator (n size : Nat) : Nat :=
  60*size*size*(n+2) + 16*n*n*(quarticCount n size+1) + 1

theorem budgetDenominator_pos (n size : Nat) : 0 < budgetDenominator n size := Nat.zero_lt_succ _

/-- Exact rational rejection budget of the numerical query. -/
def budget (n size : Nat) : QProb := ⟨1,budgetDenominator n size,budgetDenominator_pos n size⟩

/-- A common lower bound on spacing between the distinct natural-unit
cubic coefficients for widths between one and the dimension. -/
def uniformGap (n size : Nat) (positive : 0 < n) : QProb :=
  ⟨size*size,2*n*n,Nat.mul_pos (Nat.mul_pos (by decide) positive) positive⟩

/-- Absolute tolerance in natural entropy units, equal to one eighth
of the spacing after multiplication by the cube of the budget. The
fractions are allowed to remain unreduced. -/
def tolerance (n size : Nat) (positive : 0 < n) : QProb :=
  let d := budgetDenominator n size
  let dpos := budgetDenominator_pos n size
  ⟨size*size,16*n*n*(d*(d*d)),Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) positive) positive)
    (Nat.mul_pos dpos (Nat.mul_pos dpos dpos))⟩

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} (order : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_mul (a b : QProb) : Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem qreal_add (a b : QProb) : Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

theorem budget_near {n : Nat} (code : Code n) :
    QProb.LE (budget n code.grid.cells.length) code.quadraticRejectionRadius := by
  change 1 * (60*code.grid.cells.length*code.grid.cells.length*(n+2)) ≤ 1 * budgetDenominator n code.grid.cells.length
  simp only [Nat.one_mul, budgetDenominator]
  omega

theorem tolerance_pos (n size : Nat) (positive : 0 < n) (nonempty : 0 < size) :
    0 < (tolerance n size positive).num := Nat.mul_pos nonempty nonempty

/-- The selected budget makes the mathematical quartic remainder no
larger than the requested oracle error. This fact concerns every
feasible seed size, including null labels. -/
theorem remainder_le_tolerance {n : Nat} (code : Code n) (positive : 0 < n) :
    LE (Code.cubicRemainder code.cubicFrontierConstant (budget n code.grid.cells.length))
      (qreal (tolerance n code.grid.cells.length positive)) := by
  let N := code.grid.cells.length
  let C := quarticCount n N
  let d := budgetDenominator n N
  let dpos := budgetDenominator_pos n N
  let rem : QProb := ⟨C,d*(d*d*d),Nat.mul_pos dpos (Nat.mul_pos (Nat.mul_pos dpos dpos) dpos)⟩
  let e := budget n N
  rw [← quarticCount_eq code]
  have exactRemainder : Equiv (Code.cubicRemainder C e) (qreal rem) := by
    change Equiv (mul (qreal (QProb.ofNat C)) (mul (mul (qreal e) (qreal e)) (mul (qreal e) (qreal e)))) _
    refine equiv_trans (mul_congr (equiv_refl _) (equiv_trans (mul_congr (qreal_mul _ _) (qreal_mul _ _))
      (qreal_mul _ _))) (equiv_trans (qreal_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_))
    apply QProb.toSignedRatio_congr
    simp only [QProb.Equiv,QProb.mul,QProb.ofNat,budget,rem,e,d,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  have width : 16*n*n*C ≤ d := by
    calc
      16*n*n*C ≤ 16*n*n*(C+1) := Nat.mul_le_mul_left _ (Nat.le_succ C)
      _ ≤ d := by change _ ≤ 60*N*N*(n+2) + 16*n*n*(C+1) + 1; omega
  have atLeastOne : 1 ≤ N*N := Nat.mul_pos code.positive code.positive
  have enlarge : d ≤ N*N*d := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right d atLeastOne
  have upper : QProb.LE rem (tolerance n N positive) := by
    change C*(16*n*n*(d*(d*d))) ≤ N*N*(d*(d*d*d))
    have checked := Nat.mul_le_mul_right (d*(d*d)) (Nat.le_trans width enlarge)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using checked
  exact (le_congr (equiv_symm exactRemainder) (equiv_refl _)).mp (qreal_le upper)

/-- A valid finite answer to one query. Every feasible saving is
bounded by the upper end of the reported interval. Every enlargement
of the lower end admits an actual rational witness. The radius is a
strictly positive rational supplied by the query constructor. -/
structure Answers {n : Nat} (code : Code n) (rejection error : QProb) (answer : SignedRatio) : Prop where
  upper : ∀ {Z : Type} [DecidableEq Z] (model : Protocol Z n), code.Feasible model (otherMass rejection) →
    LE (code.naturalSaving model) (add (ofSignedRatio answer) (qreal error))
  approaches : ∀ margin : PositiveRatio, ∃ model : Protocol (Word n) n,
    code.Feasible model (otherMass rejection) ∧
    LE (ofSignedRatio answer) (add (code.naturalSaving model) (add (qreal error) (ofSignedRatio margin.toSignedRatio)))

/-- The same polynomial is used by the implemented frontier and by the
finite decoder. The decoder evaluates it only at candidate widths,
using rational arithmetic. -/
def candidate (size width : Nat) (positive : 0 < width) (d : QProb) : SignedRatio :=
  let x := d.toSignedRatio
  SignedRatio.add (SignedRatio.mul (⟨size-1,2,by decide⟩ : QProb).toSignedRatio (SignedRatio.mul x x))
    (SignedRatio.mul (normalizedCubic size width positive) (SignedRatio.mul x (SignedRatio.mul x x)))

private theorem candidate_value (size width : Nat) (positive : 0 < width) (d : QProb) :
    Equiv (ofSignedRatio (candidate size width positive d))
      (quadraticCubic (qreal ⟨size-1,2,by decide⟩) (ofSignedRatio (normalizedCubic size width positive)) (qreal d)) := by
  refine equiv_trans (equiv_symm (ofSignedRatio_add _ _)) (add_congr ?_ ?_)
  · exact equiv_trans (equiv_symm (ofSignedRatio_mul _ _)) (mul_congr (equiv_refl _) (equiv_symm (ofSignedRatio_mul _ _)))
  · exact equiv_trans (equiv_symm (ofSignedRatio_mul _ _)) (mul_congr (equiv_refl _)
      (equiv_trans (equiv_symm (ofSignedRatio_mul _ _)) (mul_congr (equiv_refl _) (equiv_symm (ofSignedRatio_mul _ _)))))

/-- The unknown answer lies within two tolerances below the matching
polynomial and within three tolerances above it. The extra tolerance
in the latter direction comes from choosing one positive approach
margin. No passage to an attained optimum is required. -/
theorem answer_band {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length) (positive : 0 < n)
    (answer : SignedRatio) (fits : Answers code (budget n code.grid.cells.length) (tolerance n code.grid.cells.length positive) answer) :
    let N := code.grid.cells.length
    let b := candidate N code.maxFlipCliqueSize (code.maxFlipClique_positive many) (budget n N)
    let t := tolerance n N positive
    SignedRatio.LE b (SignedRatio.add answer (QProb.scale 2 t).toSignedRatio) ∧
      SignedRatio.LE answer (SignedRatio.add b (QProb.scale 3 t).toSignedRatio) := by
  let N := code.grid.cells.length
  let e := budget n N
  let t := tolerance n N positive
  let b := candidate N code.maxFlipCliqueSize (code.maxFlipClique_positive many) e
  let p := code.cliqueSavingPolynomial many e
  have same : Equiv p (ofSignedRatio b) :=
    equiv_trans (code.cliqueSavingPolynomial_normalized many e) (equiv_symm (candidate_value _ _ _ _))
  have remainder := remainder_le_tolerance code positive
  obtain ⟨upper, witness, admissible, lower⟩ := code.cubic_frontier many e (budget_near code)
  let approach : PositiveRatio := ⟨t.num,t.den,tolerance_pos n N positive code.positive,t.den_pos⟩
  obtain ⟨near, nearFit, nearValue⟩ := fits.approaches approach
  have twice : Equiv (add (qreal t) (qreal t)) (qreal (QProb.scale 2 t)) :=
    equiv_trans (qreal_add _ _) ((ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr
      (QProb.equiv_trans (QProb.add_mk_same_den t.den t.den_pos t.num t.num) (by
        simp [QProb.Equiv,QProb.scale,Nat.two_mul]))))
  have thrice : Equiv (add (qreal t) (add (qreal t) (qreal t))) (qreal (QProb.scale 3 t)) := by
    refine equiv_trans (add_congr (equiv_refl _) twice) (equiv_trans (qreal_add _ _) ?_)
    apply (ofSignedRatio_equiv_iff _ _).mpr
    apply QProb.toSignedRatio_congr
    refine QProb.equiv_trans (QProb.add_mk_same_den t.den t.den_pos t.num (2*t.num)) ?_
    change (t.num+2*t.num)*t.den = (3*t.num)*t.den
    exact congrArg (· * t.den) (show t.num + 2*t.num = 3*t.num by omega)
  constructor
  · have fitted := le_trans lower (add_le_add (fits.upper witness admissible) remainder)
    apply (ofSignedRatio_le_iff _ _).mp
    exact (le_congr same (equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) twice)
      (ofSignedRatio_add _ _)))).mp fitted
  · have fitted := le_trans nearValue (add_le_add (le_trans (upper near nearFit)
      (add_le_add (le_refl p) remainder)) (le_refl (add (qreal t) (qreal t))))
    apply (ofSignedRatio_le_iff _ _).mp
    exact (le_congr (equiv_refl _) (equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr same thrice)
      (ofSignedRatio_add _ _)))).mp fitted

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision
