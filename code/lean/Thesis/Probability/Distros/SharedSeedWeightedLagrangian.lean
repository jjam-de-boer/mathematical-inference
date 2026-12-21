import Thesis.Probability.Distros.SharedSeedLagrangianGrid
import Thesis.Probability.ExactLogInterpretation
import Thesis.Probability.EntropySmallMass
import Thesis.Probability.ConstructiveRealAdditive

/-!
# Weighted flip objectives on a rational simplex

Each row names a flip support and a nonnegative exact logarithmic
coefficient. For a nonuniform target this coefficient is the log
ratio of the centre's mass to the destination's mass. Either a
coordinate or an entire coefficient can be zero. The finite search
uses exact log order on rational ticket vectors. A uniform rounding
allowance bounds the score on every rational simplex, including
vectors with denominators unrelated to the search grid.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal

/-- A finite weighted polynomial and bounds used to choose the
search denominator. The coefficients are in bits. The degree field
bounds the length of every monomial, so mixed degrees are allowed. -/
structure WeightedObjective (n : Nat) where
  rows : List (List (Fin n) × ExactLog)
  degree : Nat
  cap : Nat
  length_le : ∀ row ∈ rows, row.1.length ≤ degree
  nonnegative : ∀ row ∈ rows, ExactLog.LE ExactLog.zero row.2
  bounded : ∀ row ∈ rows, ExactLog.LE row.2 (ExactLog.ofSignedRatio (QProb.ofNat cap).toSignedRatio)

namespace WeightedObjective

variable {n : Nat} (problem : WeightedObjective n)

/-- Evaluate the actual edge products on the supplied rational
simplex vector, multiplying each product by its own coefficient. -/
def score (weights : Weights n) : ExactLog :=
  ExactLog.listSum (problem.rows.map (fun row => ExactLog.scaleRatio (monomial weights row.1) row.2))

theorem score_nonnegative (weights : Weights n) : ExactLog.LE ExactLog.zero (problem.score weights) :=
  ExactLog.listSum_map_nonnegative _ _ (fun row inside =>
    ExactLog.scaleRatio_nonnegative _ (problem.nonnegative row inside))

private theorem sum_mono (rows : List A) (f g : A → ExactLog)
    (pointwise : ∀ row ∈ rows, ExactLog.LE (f row) (g row)) :
    ExactLog.LE (ExactLog.listSum (rows.map f)) (ExactLog.listSum (rows.map g)) := by
  induction rows with
  | nil => exact ExactLog.le_refl _
  | cons row tail ih =>
    exact ExactLog.add_le_add (pointwise row List.mem_cons_self)
      (ih (fun a listed => pointwise a (List.mem_cons_of_mem _ listed)))

private theorem rational_scale (p : QProb) (k : Nat) :
    ExactLog.Equiv (ExactLog.scaleRatio p (ExactLog.ofSignedRatio (QProb.ofNat k).toSignedRatio))
      (ExactLog.ofSignedRatio (QProb.scale k p).toSignedRatio) := by
  change ExactLog.Equiv (ExactLog.divideNat (ExactLog.scaleNat p.num
    (ExactLog.ofSignedRatio (QProb.ofNat k).toSignedRatio)) p.den p.den_pos) _
  refine ExactLog.equiv_trans (ExactLog.divideNat_congr _ _ (ExactLog.scaleNat_ofSignedRatio _ _)) ?_
  rw [← ExactLog.ofSignedRatio_divideNat]
  apply ExactLog.ofSignedRatio_congr
  simp only [SignedRatio.Equiv,SignedRatio.divideNat,SignedRatio.scaleNat,QProb.scale,QProb.ofNat,
    QProb.toSignedRatio,Int.natCast_mul,Nat.one_mul]
  ac_rfl

private theorem constant_mass (rows : List A) (num den : Nat) (live : 0 < den) :
    QProb.Equiv (QProb.listSum (rows.map (fun _ => (⟨num,den,live⟩ : QProb))))
      ⟨rows.length*num,den,live⟩ := by
  induction rows with
  | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.listSum,QProb.zero,Nat.zero_mul]
  | cons row rest ih =>
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) ?_
    have count : (row::rest).length*num = num+rest.length*num := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [count]
    exact QProb.add_mk_same_den _ _ _ _

/-- A common numerator for the rounding allowance. A monomial loses at
most one ticket per coordinate, and each lost product is charged at
the declared upper bound on its log coefficient. -/
def gridErrorNumerator : Nat := problem.cap*(problem.rows.length*problem.degree)

/-- At the rounded point each weighted monomial can lose at most the
full worst-case coefficient times its one-sided monomial error. -/
theorem round_bound (weights : Weights n) (pivot : Fin n) (budget : Nat) (live : 0 < budget) :
    ExactLog.LE (problem.score weights) (ExactLog.add
      (problem.score (round weights pivot budget live))
      (ExactLog.ofSignedRatio (⟨problem.gridErrorNumerator,budget,live⟩ : QProb).toSignedRatio)) := by
  let rounded := round weights pivot budget live
  let tick : QProb := ⟨problem.degree,budget,live⟩
  let cap := ExactLog.ofSignedRatio (QProb.ofNat problem.cap).toSignedRatio
  let term := fun (row : List (Fin n) × ExactLog) => ExactLog.scaleRatio (monomial rounded row.1) row.2
  let error := fun (_ : List (Fin n) × ExactLog) => ExactLog.scaleRatio tick cap
  have point (row : List (Fin n) × ExactLog) (inside : row ∈ problem.rows) :
      ExactLog.LE (ExactLog.scaleRatio (monomial weights row.1) row.2)
        (ExactLog.add (term row) (error row)) := by
    have tickBound : QProb.LE (⟨row.1.length,budget,live⟩ : QProb) tick :=
      QProb.le_of_same_den rfl (problem.length_le row inside)
    have rational := QProb.le_trans (monomial_round weights pivot budget live row.1)
      (QProb.add_le_add (QProb.le_refl _) tickBound)
    have compare := ExactLog.scaleRatio_weight_mono rational row.2 (problem.nonnegative row inside)
    have split := (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.scaleRatio_add_weight _ _ _)).mp compare
    exact ExactLog.le_trans split (ExactLog.add_le_add (ExactLog.le_refl _)
      (ExactLog.scaleRatio_mono tick (problem.bounded row inside)))
  have transfer := sum_mono problem.rows _ _ point
  have collect : ExactLog.Equiv (ExactLog.listSum (problem.rows.map error))
      (ExactLog.ofSignedRatio (⟨problem.gridErrorNumerator,budget,live⟩ : QProb).toSignedRatio) := by
    have refactor := ExactLog.listSum_scaleRatio_weights (problem.rows.map (fun _ => tick)) cap
    rw [List.map_map] at refactor
    exact ExactLog.equiv_trans refactor (ExactLog.equiv_trans
      (ExactLog.scaleRatio_weight_congr (constant_mass problem.rows _ _ _) cap)
      (rational_scale ⟨problem.rows.length*problem.degree,budget,live⟩ problem.cap))
  exact (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.equiv_trans (ExactLog.listSum_map_add problem.rows term error)
      (ExactLog.add_congr (ExactLog.equiv_refl _) collect))).mp transfer

private def gridDen (precision : PositiveRatio) : Nat := (1+problem.gridErrorNumerator)*precision.den

private theorem gridDen_pos (precision : PositiveRatio) : 0 < problem.gridDen precision :=
  Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) precision.den_pos

/-- The selected rational vector. Its score is compared exactly in
bits, before constructing any auxiliary real intervals. -/
def approximateWeights (pivot : Fin n) (precision : PositiveRatio) : Weights n :=
  (gridMaximizeBy ExactLog.LE ExactLog.le_refl ExactLog.le_trans ExactLog.le_total problem.score pivot
    (problem.gridDen precision) (problem.gridDen_pos precision)).val

/-- Every rational simplex vector is bounded by the selected score
plus the requested positive rational error in bits. -/
theorem approximate_upper (pivot : Fin n) (precision : PositiveRatio) (weights : Weights n) :
    LE (problem.score weights).interpret
      (add (problem.score (problem.approximateWeights pivot precision)).interpret (ofSignedRatio precision.toSignedRatio)) := by
  let budget := problem.gridDen precision
  let live := problem.gridDen_pos precision
  let error : QProb := ⟨problem.gridErrorNumerator,budget,live⟩
  let selected := gridMaximizeBy ExactLog.LE ExactLog.le_refl ExactLog.le_trans ExactLog.le_total problem.score pivot budget live
  have near := problem.round_bound weights pivot budget live
  have gridBound := selected.property.2 (round weights pivot budget live) rfl
  have rational : QProb.LE error precision.toQProb := by
    let C := problem.gridErrorNumerator
    change C*precision.den ≤ precision.num*((1+C)*precision.den)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      (Nat.le_mul_of_pos_left _ precision.num_pos)
  have bound : ExactLog.LE (ExactLog.ofSignedRatio error.toSignedRatio)
      (ExactLog.ofSignedRatio precision.toSignedRatio) := by
    apply (ExactLog.ofSignedRatio_le_iff _ _).mpr
    change (error.num : Int)*(precision.den : Int) ≤ (precision.num : Int)*(error.den : Int)
    rw [← Int.natCast_mul,← Int.natCast_mul]
    exact Int.ofNat_le.mpr rational
  have close := ExactLog.interpret_mono (ExactLog.le_trans near (ExactLog.add_le_add gridBound bound))
  exact (le_congr (equiv_refl _) (equiv_trans (ExactLog.interpret_add _ _)
    (add_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio _)))).mp close

private def scoreAt (pivot : Fin n) (precision : PositiveRatio) : ConstructiveReal :=
  (problem.score (problem.approximateWeights pivot precision.half)).interpret

/-- Constructive value of the weighted supremum in bits. Half the
precision pays for rounding the simplex. The other half pays for
enclosing the log of the selected rational score. -/
def value (pivot : Fin n) : ConstructiveReal where
  enclose precision := by
    let enclosure := (problem.scoreAt pivot precision).enclose precision.half
    refine ⟨enclosure.lower,SignedRatio.add enclosure.upper precision.half.toSignedRatio,
      SignedRatio.le_trans enclosure.ordered
        (SignedRatio.le_add_of_nonnegative _ _ precision.half.signed_nonnegative),?_⟩
    have width := SignedRatio.add_le_add enclosure.width (SignedRatio.le_refl precision.half.toSignedRatio)
    exact (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_trans
      (SignedRatio.add_assoc _ _ _) (SignedRatio.add_congr (SignedRatio.equiv_refl _) precision.half_add_half))).mp width
  coherent := by
    intro first second
    exact problem.approximate_upper pivot second.half (problem.approximateWeights pivot first.half)
      first.half second

/-- The computed value is the least upper bound of all rational scores. -/
theorem value_is_supremum (pivot : Fin n) :
    (∀ weights : Weights n, LE (problem.score weights).interpret (problem.value pivot)) ∧
      ∀ upper : ConstructiveReal, (∀ weights : Weights n, LE (problem.score weights).interpret upper) →
        LE (problem.value pivot) upper := by
  constructor
  · intro weights first second
    exact problem.approximate_upper pivot second.half weights first second
  · intro upper bound first second
    exact bound (problem.approximateWeights pivot first.half) first.half second

/-- At every requested precision the grid returns a rational vector
whose exact objective lies within that precision of the supremum. -/
theorem value_witness (pivot : Fin n) (precision : PositiveRatio) :
    let weights := problem.approximateWeights pivot precision
    LE (problem.score weights).interpret (problem.value pivot) ∧
      LE (problem.value pivot) (add (problem.score weights).interpret (ofSignedRatio precision.toSignedRatio)) :=
  ⟨(problem.value_is_supremum pivot).1 _, (problem.value_is_supremum pivot).2 _
    (problem.approximate_upper pivot precision)⟩

private theorem monomial_unit (weights : Weights n) (edge : List (Fin n)) :
    QProb.LE (monomial weights edge) QProb.one := by
  induction edge with
  | nil => exact QProb.le_refl _
  | cons i rest ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
      (QProb.mul_le_mul (weights.bounded i) ih)

private theorem ofNat_constant_sum (values : List A) (cap : Nat) :
    Equiv (listSum (values.map (fun _ => ofSignedRatio (QProb.ofNat cap).toSignedRatio)))
      (ofSignedRatio (QProb.ofNat (values.length*cap)).toSignedRatio) := by
  induction values with
  | nil =>
    simp only [List.map_nil,List.length_nil,Nat.zero_mul,listSum]
    exact equiv_refl _
  | cons item rest ih =>
    refine equiv_trans (add_congr (equiv_refl _) ih) (equiv_trans (ofSignedRatio_add _ _) ?_)
    apply (ofSignedRatio_equiv_iff _ _).mpr
    simp only [SignedRatio.Equiv,SignedRatio.add,QProb.toSignedRatio,QProb.ofNat,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.mul_one,Int.natCast_add,Int.natCast_one,Int.mul_one]
    rw [Int.add_comm]

/-- Every value of the weighted polynomial is bounded by the
declared coefficient cap times the number of rows. This uniform
bound also applies to the certified supremum. -/
theorem score_real_upper (weights : Weights n) :
    LE (problem.score weights).interpret
      (ofSignedRatio (QProb.ofNat (problem.rows.length*problem.cap)).toSignedRatio) := by
  let row := fun pair : List (Fin n) × ExactLog => ExactLog.scaleRatio (monomial weights pair.1) pair.2
  let K := ofSignedRatio (QProb.ofNat problem.cap).toSignedRatio
  have observed : Equiv (problem.score weights).interpret
      (listSum (problem.rows.map (fun pair => (row pair).interpret))) := by
    simpa only [score,List.map_map,Function.comp_def] using ExactLog.interpret_listSum (problem.rows.map row)
  have terms (pair : List (Fin n) × ExactLog) (inside : pair ∈ problem.rows) : LE (row pair).interpret K := by
    let x := ofSignedRatio (monomial weights pair.1).toSignedRatio
    have order : LE x one :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (monomial_unit weights pair.1))
    have nonnegative : LE zero pair.2.interpret :=
      (le_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)).mp
        (ExactLog.interpret_mono (problem.nonnegative pair inside))
    have scaled := mul_le_mul_nonnegative_right nonnegative order
    have bound := ExactLog.interpret_mono (problem.bounded pair inside)
    exact le_trans ((le_congr
      (equiv_symm (equiv_trans (ExactLog.interpret_scaleRatio _ _) (scaleRatio_mul _ _))) (one_mul _)).mp scaled)
      ((le_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio _)).mp bound)
  exact (le_congr (equiv_symm observed) (ofNat_constant_sum problem.rows problem.cap)).mp
    (listSum_map_mono problem.rows _ _ terms)

/-- A finite rational bound on the weighted supremum, even when it
has no rational maximizer. -/
theorem value_real_upper (pivot : Fin n) :
    LE (problem.value pivot) (ofSignedRatio (QProb.ofNat (problem.rows.length*problem.cap)).toSignedRatio) :=
  (problem.value_is_supremum pivot).2 _ problem.score_real_upper

end WeightedObjective
end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
