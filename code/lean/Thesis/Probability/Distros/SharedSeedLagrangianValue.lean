import Thesis.Probability.Distros.SharedSeedLagrangianGrid
import Thesis.Probability.ConstructiveRealAdditive

/-!
# The supremum of all local rational flip objectives

A grid maximizer gives one attainable rational score. The separately
proved grid error bounds all rational scores, including those on grids
with unrelated denominators. These intervals are compatible as the
precision varies, so they give a constructive real Lagrangian with
an explicit rational witness at every positive requested precision.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProduct

variable {n : Nat} (code : Code n) (d : Nat) (initial : Word n)
    (listed : initial ∈ code.grid.cells) (pivot : Fin n)

private def precisionBudget (precision : PositiveRatio) : Nat :=
  (1 + code.grid.cells.length*d)*precision.den

private theorem precisionBudget_positive (precision : PositiveRatio) :
    0 < precisionBudget code d precision :=
  Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) precision.den_pos

private def precisionCenter (precision : PositiveRatio) : Word n :=
  codeGridCenter code d initial pivot (precisionBudget code d precision) (precisionBudget_positive code d precision)

private def precisionWeights (precision : PositiveRatio) : Weights n :=
  gridMaximizer (hyperedges code (precisionCenter code d initial pivot precision) d) pivot
    (precisionBudget code d precision) (precisionBudget_positive code d precision)

private def precisionScore (precision : PositiveRatio) : QProb :=
  objective (hyperedges code (precisionCenter code d initial pivot precision) d)
    (precisionWeights code d initial pivot precision)

private def precisionError (precision : PositiveRatio) : QProb :=
  ⟨code.grid.cells.length*d,precisionBudget code d precision,precisionBudget_positive code d precision⟩

private theorem precisionError_bounded (precision : PositiveRatio) :
    QProb.LE (precisionError code d precision) precision.toQProb := by
  let C := code.grid.cells.length*d
  change C*precision.den ≤ precision.num*((1+C)*precision.den)
  have first := Nat.mul_le_mul_right precision.den (Nat.le_add_left C 1)
  exact Nat.le_trans first (Nat.le_mul_of_pos_left _ precision.num_pos)

include listed in

private theorem universal_precision (precision : PositiveRatio) :
    precisionCenter code d initial pivot precision ∈ code.grid.cells ∧
      ∀ center ∈ code.grid.cells, ∀ weights : Weights n,
        QProb.LE (objective (hyperedges code center d) weights)
          (QProb.add (precisionScore code d initial pivot precision) (precisionError code d precision)) := by
  obtain ⟨centerIn,_,universal⟩ := code_lagrangian_certificate code d initial listed pivot
    (precisionBudget code d precision) (precisionBudget_positive code d precision)
  exact ⟨centerIn,universal⟩

/-- Constructive value of the largest local Lagrangian on the code.
Each interval comes from an attainable rational score and a bound
valid for every accepted center and every rational simplex vector.
A real or rational optimizer is not data supplied by the caller. -/
def codeLagrangian : ConstructiveReal where
  enclose precision := by
    let low := precisionScore code d initial pivot precision
    let high := QProb.add low (precisionError code d precision)
    refine ⟨low.toSignedRatio,high.toSignedRatio,?_,?_⟩
    · exact (SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.le_add_left _ _)
    · change SignedRatio.LE high.toSignedRatio (SignedRatio.add low.toSignedRatio precision.toQProb.toSignedRatio)
      rw [← QProb.toSignedRatio_add]
      exact (SignedRatio.toSignedRatio_le_iff _ _).mpr
        (QProb.add_le_add (QProb.le_refl _) (precisionError_bounded code d precision))
  coherent := by
    intro first second
    change SignedRatio.LE (precisionScore code d initial pivot first).toSignedRatio
      (QProb.add (precisionScore code d initial pivot second) (precisionError code d second)).toSignedRatio
    apply (SignedRatio.toSignedRatio_le_iff _ _).mpr
    exact (universal_precision code d initial listed pivot second).2
      _ (universal_precision code d initial listed pivot first).1 (precisionWeights code d initial pivot first)

/-- The computed constructive value is the least upper bound of all
rational flip scores. This characterization removes dependence on the
choice of initial centre or rounding coordinate. -/
theorem codeLagrangian_is_least_upper_bound :
    let L := codeLagrangian code d initial listed pivot
    (∀ center ∈ code.grid.cells, ∀ weights : Weights n,
      LE (ofSignedRatio (objective (hyperedges code center d) weights).toSignedRatio) L) ∧
    ∀ x : ConstructiveReal, (∀ center ∈ code.grid.cells, ∀ weights : Weights n,
      LE (ofSignedRatio (objective (hyperedges code center d) weights).toSignedRatio) x) → LE L x := by
  intro L
  constructor
  · intro center inside weights _ precision
    exact (SignedRatio.toSignedRatio_le_iff _ _).mpr ((universal_precision code d initial listed pivot precision).2 center inside weights)
  · intro x all first second
    exact all _ (universal_precision code d initial listed pivot first).1
      (precisionWeights code d initial pivot first) first second

/-- At every requested positive rational precision a finite grid
returns a feasible rational weight vector whose score lies that close
to the code Lagrangian. -/
theorem codeLagrangian_witness (precision : PositiveRatio) :
    ∃ center ∈ code.grid.cells, ∃ weights : Weights n,
      let L := codeLagrangian code d initial listed pivot
      let score := ofSignedRatio (objective (hyperedges code center d) weights).toSignedRatio
      LE score L ∧ LE L (add score (ofSignedRatio precision.toSignedRatio)) := by
  let L := codeLagrangian code d initial listed pivot
  let center := precisionCenter code d initial pivot precision
  let weights := precisionWeights code d initial pivot precision
  have inside := (universal_precision code d initial listed pivot precision).1
  refine ⟨center,inside,weights,(codeLagrangian_is_least_upper_bound code d initial listed pivot).1 center inside weights,?_⟩
  have upper := L.upper_bound precision
  have interval := (L.enclose precision).width
  exact le_trans upper (le_trans ((ofSignedRatio_le_iff _ _).mpr interval)
    (ofSignedRatio_add _ _).2)

/-- The upper end of the computed enclosure is a single rational flip
objective bound valid at every accepted cell. Its overestimate is at most
the requested precision. The bound can therefore be used on all sections of
a transfer ledger without making any comparison of arbitrary real values. -/
theorem codeLagrangian_rational_upper (precision : PositiveRatio) :
    ∃ upper : QProb,
      (∀ center ∈ code.grid.cells, ∀ weights : Weights n,
        QProb.LE (objective (hyperedges code center d) weights) upper) ∧
      LE (ofSignedRatio upper.toSignedRatio)
        (add (codeLagrangian code d initial listed pivot) (ofSignedRatio precision.toSignedRatio)) := by
  let score := precisionScore code d initial pivot precision
  let error := precisionError code d precision
  obtain ⟨inside, all⟩ := universal_precision code d initial listed pivot precision
  refine ⟨QProb.add score error, all, ?_⟩
  have lower := (codeLagrangian_is_least_upper_bound code d initial listed pivot).1 _ inside
    (precisionWeights code d initial pivot precision)
  have extend := add_le_add lower ((ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.toSignedRatio_le_iff _ _).mpr (precisionError_bounded code d precision)))
  have read : Equiv (add (ofSignedRatio score.toSignedRatio) (ofSignedRatio error.toSignedRatio))
      (ofSignedRatio (QProb.add score error).toSignedRatio) := by
    rw [QProb.toSignedRatio_add]
    exact ofSignedRatio_add _ _
  exact (le_congr read (equiv_refl _)).mp extend

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
