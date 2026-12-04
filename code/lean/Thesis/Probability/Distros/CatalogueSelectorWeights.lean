import Thesis.Probability.Distros.IndependentCatalogueProducts
import Thesis.Probability.Distros.ConditionalInformation
import Thesis.Probability.FiniteConditionalContrastOrder

/-!
# Realize raw rational scores as catalogue probabilities

A chart returns positive rational powers on its chosen local support.
Other coordinates receive zero. Clearing and normalizing each factor
separately turns these weights into exact catalogue selectors. The
product of the local normalizers is common to every tuple, so it
cancels from any evidence-normalized readout law.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord FiniteProduct RationalLinear

/-- Turn raw weights into a selector without changing their ratios.
The proof of a positive total is the only normalization premise. -/
def normalizeIndexWeights (size : Nat) (nonempty : 0 < size) (weights : Fin size → QProb)
    (positive : 0 < (QProb.listSum ((List.finRange size).map weights)).num) :
    {selector : FiniteProbRecord (Fin size) // ∀ j,
      QProb.Equiv ((selector.probVal (singletonEvent j)))
        (QProb.div (weights j) (QProb.listSum ((List.finRange size).map weights)) positive)} := by
  let total := QProb.listSum ((List.finRange size).map weights)
  let fractions := fun j => QProb.div (weights j) total positive
  have normalized : QProb.Equiv (QProb.listSum ((List.finRange size).map fractions)) QProb.one := by
    have whole := QProb.div_listSum_same_denominator ((List.finRange size).map weights) total positive
    rw [List.map_map] at whole
    exact QProb.equiv_trans (QProb.equiv_symm whole) (QProb.div_self total positive)
  let values := fun j => (fractions j).toSignedRatio
  have simplex : Simplex values := by
    refine ⟨fun j => QProb.toSignedRatio_nonnegative (fractions j), ?_⟩
    refine SignedRatio.equiv_trans (RationalLinear.dot_sum size (fun _ => 1) values) ?_
    refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr _ _ _ (fun j => SignedRatio.one_scaleInt (values j))) ?_
    have lifted := QProb.toSignedRatio_congr normalized
    rwa [QProb.toSignedRatio_listSum, List.map_map] at lifted
  let selector := simplexIndexGrid size nonempty values simplex
  refine ⟨selector.record, fun j => ?_⟩
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  exact simplexIndexGrid_pmf size nonempty values simplex j

namespace IndependentMomentProblem

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

abbrev RawCatalogueWeights := (i : Fin n) → problem.CatalogueIndex i → QProb

def rawTotal (weights : problem.RawCatalogueWeights) (i : Fin n) : QProb :=
  QProb.listSum ((List.finRange (problem.localProblem i).supportPoints.length).map (weights i))

theorem rawTotal_positive (weights : problem.RawCatalogueWeights) (i : Fin n) (j : problem.CatalogueIndex i)
    (positive : 0 < (weights i j).num) : 0 < (problem.rawTotal weights i).num := by
  have below := QProb.le_listSum_of_mem ((List.finRange _).map (weights i))
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  exact QProb.num_pos_of_le below positive

def rawProduct (weights : problem.RawCatalogueWeights) (tuple : problem.CatalogueTuple) : QProb :=
  qProduct n (fun i => weights i (tuple i))

def rawScale (weights : problem.RawCatalogueWeights) : QProb :=
  qProduct n (problem.rawTotal weights)

def selectorsOfRaw (weights : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (active : ∀ i, 0 < (weights i (pivot i)).num) : problem.CatalogueSelectors :=
  fun i => (normalizeIndexWeights _ (Nat.zero_lt_of_lt (pivot i).isLt) (weights i)
    (problem.rawTotal_positive weights i (pivot i) (active i))).val

private theorem product_mul (count : Nat) (first second : Fin count → QProb) :
    QProb.Equiv (qProduct count (fun i => QProb.mul (first i) (second i)))
      (QProb.mul (qProduct count first) (qProduct count second)) := by
  induction count with
  | zero => exact QProb.equiv_symm (QProb.one_mul _)
  | succ count ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (ih _ _)) ?_
    simp only [qProduct, QProb.Equiv, QProb.mul]
    ac_rfl

theorem selectorsOfRaw_scaled (weights : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (active : ∀ i, 0 < (weights i (pivot i)).num) (tuple : problem.CatalogueTuple) :
    QProb.Equiv (QProb.mul (problem.rawScale weights)
      (problem.catalogueProductWeight (problem.selectorsOfRaw weights pivot active) tuple))
      (problem.rawProduct weights tuple) := by
  refine QProb.equiv_trans (QProb.equiv_symm (product_mul _ _ _)) (qProduct_congr _ (fun i => ?_))
  let positive := problem.rawTotal_positive weights i (pivot i) (active i)
  have coordinates := (normalizeIndexWeights _ (Nat.zero_lt_of_lt (pivot i).isLt) (weights i) positive).property (tuple i)
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) coordinates) (QProb.mul_div_cancel _ _ positive)

end IndependentMomentProblem
end Thesis.Probability.Distros
