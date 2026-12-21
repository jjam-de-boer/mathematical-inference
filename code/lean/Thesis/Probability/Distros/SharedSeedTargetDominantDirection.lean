import Thesis.Probability.Distros.SharedSeedTargetDominantTransfer

/-!
# Direction of an actual dominant component

Positive total odds determine a rational simplex direction by
clearing the existing denominators. If the total is zero, every
coordinate odds is zero and any supplied direction represents
the same physical component. This convention does not add a
conditional at an unsupported event.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance dominantDirectionWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Every nonnegative odds vector is its total times a rational
direction. A zero total has the supplied harmless fallback. -/
theorem exists_odds_direction {n : Nat} (odds : Fin n → QProb) (fallback : Weights n) :
    ∃ weights : Weights n, ∀ i, QProb.Equiv (odds i) (QProb.mul (oddsTotal odds) (weights.prob i)) := by
  by_cases positive : 0 < (oddsTotal odds).num
  · exact ⟨normalizeOdds odds positive,normalizeOdds_recovers odds positive⟩
  · refine ⟨fallback,?_⟩
    intro i
    have zeroTotal : (oddsTotal odds).num = 0 := by omega
    have individual : QProb.LE (odds i) (oddsTotal odds) :=
      QProb.le_listSum_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))
    have impossible : (odds i).num*(oddsTotal odds).den ≤ 0 := by
      change (odds i).num*(oddsTotal odds).den ≤ (oddsTotal odds).num*(odds i).den at individual
      simpa only [zeroTotal,Nat.zero_mul] using individual
    have zeroI : (odds i).num = 0 := by
      have widened : (odds i).num*(oddsTotal odds).den ≤ 0*(oddsTotal odds).den := by
        rw [Nat.zero_mul]
        exact impossible
      have unmultiplied := Nat.le_of_mul_le_mul_right widened (oddsTotal odds).den_pos
      exact Nat.eq_zero_of_le_zero unmultiplied
    simp only [QProb.Equiv,QProb.mul,zeroI,zeroTotal,Nat.zero_mul]

/-- At every off-diagonal accepted cell the mass from a selected
label has a normalized monomial form. The power is the actual
distance between the source and destination, including when
that exceeds the minimum code distance. -/
theorem dominant_transfer_direction {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (x y : Word n) (xIn : x ∈ code.grid.cells) (yIn : y ∈ code.grid.cells) (apart : y ≠ x)
    (z : Z) (listed : z ∈ model.grid.cells) (mode : model.modalWord z = x)
    (selected : model.seed.dominantLabel (code.modal model) model.grid x = some z)
    (weights : Weights n) (direction : ∀ i, QProb.Equiv (model.flipOdds z i)
      (QProb.mul (oddsTotal (model.flipOdds z)) (weights.prob i))) :
    let gate := complement (model.seed.nondominant (code.modal model) model.grid)
    let weight := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent x))
    let scale := oddsTotal (model.flipOdds z)
    QProb.Equiv (code.directedTransfer model gate x y)
      (QProb.mul (QProb.mul weight (oddsPower scale (distance x y))) (monomial weights (differences x y))) := by
  intro gate weight scale
  let scaled := fun i => QProb.mul scale (weights.prob i)
  have coordinates (i : Fin n) : QProb.Equiv
      (if y i = x i then QProb.one else model.flipOdds z i)
      (if y i = x i then QProb.one else scaled i) := by
    by_cases same : y i = x i
    · simp only [if_pos same]
      exact QProb.equiv_refl _
    · simp only [if_neg same]
      exact direction i
  have product : QProb.Equiv (Code.oddsMonomial x (model.flipOdds z) y) (Code.oddsMonomial x scaled y) :=
    qProduct_congr n coordinates
  refine QProb.equiv_trans (dominant_transfer_odds code model x y xIn yIn apart z listed mode selected) ?_
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl weight)
    (QProb.equiv_trans product (oddsMonomial_scaled x y weights scale))) ?_
  exact QProb.equiv_symm (QProb.mul_assoc _ _ _)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
