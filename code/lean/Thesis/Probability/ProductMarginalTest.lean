import Thesis.Probability.KLGenerator

/-!
The four-cell variations used by the characterization are feasible
changes of an actual normalized finite table. In raw units the reference
and proposed product have the same total. Division by that total gives
the two distributions and their reported marginals. The proof checks
the whole joint table, including the five coordinates held fixed.
-/

namespace Thesis.Probability.ProductUpdateVariation
open ConstructiveReal

abbrev RatioTable := Fin 3 → Fin 3 → ConstructiveReal

private def cellWeight (a b : PositiveRatio) (i j : Fin 3) : ConstructiveReal :=
  ofSignedRatio ⟨reference a b i j, 1, Nat.zero_lt_one⟩

private def cellCenter (a b : PositiveRatio) (i j : Fin 3) : ConstructiveReal :=
  ofSignedRatio (productRatio a b i j).toSignedRatio

private def cellDirection (a b : PositiveRatio) (i j : Fin 3) : ConstructiveReal :=
  ofSignedRatio ⟨direction i j, reference a b i j, reference_cell_positive a b i j⟩

def ratioCycle (a b : PositiveRatio) (t : ConstructiveReal) : RatioTable :=
  fun i j => affineCoordinate (cellCenter a b i j) (cellDirection a b i j) t

private def mass (table : RatioTable) (a b : PositiveRatio) (i j : Fin 3) : ConstructiveReal :=
  mul (table i j) (cellWeight a b i j)

private def sumThree (f : Fin 3 → ConstructiveReal) : ConstructiveReal :=
  add (add (f 0) (f 1)) (f 2)

private theorem sumThree_congr (f g : Fin 3 → ConstructiveReal) (same : ∀ i, Equiv (f i) (g i)) :
    Equiv (sumThree f) (sumThree g) :=
  add_congr (add_congr (same 0) (same 1)) (same 2)

private def wholeCost (penalty : SmoothPenalty) (a b : PositiveRatio) (table : RatioTable) :
    ConstructiveReal :=
  let cost := fun (i, j) => mul (penalty.value (table i j)) (cellWeight a b i j)
  add (listSum (corners.map fun cell => cost (cell.1.castSucc, cell.2.castSucc)))
    (listSum ([(0, 2), (1, 2), (2, 0), (2, 1), (2, 2)].map cost))

/-- The alternative joint table may couple the two variables in any
way compatible with the supplied separate marginals. Rational positivity is an
explicit part of this test class. Raw masses are proportional to the
normalized table by one fixed positive reference total. -/
def ProductMarginalOptimum (penalty : SmoothPenalty) : Prop :=
  ∀ a b (alternative : RatioTable),
    (∀ i j, ∃ r : SignedRatio, Equiv (alternative i j) (ofSignedRatio r)) →
    (∀ i j, ∃ floor : PositiveRatio, LE (ofSignedRatio floor.toSignedRatio) (alternative i j)) →
    (∀ i, Equiv (sumThree (mass alternative a b i)) (sumThree (mass (ratioCycle a b zero) a b i))) →
    (∀ j, Equiv (sumThree (fun i => mass alternative a b i j))
      (sumThree (fun i => mass (ratioCycle a b zero) a b i j))) →
    LE (wholeCost penalty a b (ratioCycle a b zero)) (wholeCost penalty a b alternative)

private theorem mass_cycle (a b : PositiveRatio) (t : ConstructiveReal) (i j : Fin 3) :
    Equiv (mass (ratioCycle a b t) a b i j)
      (add (mul t (ofSignedRatio ⟨direction i j, 1, Nat.zero_lt_one⟩))
        (ofSignedRatio ⟨product a b i j, 1, Nat.zero_lt_one⟩)) := by
  let den := reference a b i j
  let p := product a b i j
  let d := direction i j
  let det : SignedRatio := ⟨den, 1, Nat.zero_lt_one⟩
  let start : SignedRatio := ⟨p, den, reference_cell_positive a b i j⟩
  let step : SignedRatio := ⟨d, den, reference_cell_positive a b i j⟩
  have cancel (num : Int) :
      SignedRatio.Equiv (SignedRatio.mul ⟨num, den, reference_cell_positive a b i j⟩ det)
        ⟨num, 1, Nat.zero_lt_one⟩ := by
    change num * (den : Int) * 1 = num * ((den * 1 : Nat) : Int)
    simp
  change Equiv (mul (add (mul t (ofSignedRatio step)) (ofSignedRatio start)) (ofSignedRatio det)) _
  exact equiv_trans (add_mul _ _ _) (add_congr (equiv_trans (mul_assoc _ _ _)
    (mul_congr (equiv_refl t) (equiv_trans (ofSignedRatio_mul step det) ((ofSignedRatio_equiv_iff _ _).mpr (cancel d)))))
    (equiv_trans (ofSignedRatio_mul start det) ((ofSignedRatio_equiv_iff _ _).mpr (cancel p))))

private theorem fixed_sum (t : ConstructiveReal) (directions : Fin 3 → Int) (base : Fin 3 → ConstructiveReal)
    (kernel : directions 0 + directions 1 + directions 2 = 0) :
    Equiv (sumThree (fun i => add (mul t (ofSignedRatio ⟨directions i, 1, Nat.zero_lt_one⟩)) (base i)))
      (sumThree base) := by
  let raw := fun i : Fin 3 => (⟨directions i, 1, Nat.zero_lt_one⟩ : SignedRatio)
  let d := fun i : Fin 3 => ofSignedRatio (raw i)
  have reduced : SignedRatio.Equiv (SignedRatio.add (SignedRatio.add (raw 0) (raw 1)) (raw 2)) SignedRatio.zero := by
    simpa only [raw, SignedRatio.Equiv, SignedRatio.add, SignedRatio.zero,
      Int.natCast_one, Int.mul_one, Int.zero_mul, Nat.mul_one] using kernel
  have vanishes : Equiv (sumThree d) zero := by
    change Equiv (add (add (d 0) (d 1)) (d 2)) zero
    exact equiv_trans (add_congr (equiv_symm (ofSignedRatio_add (raw 0) (raw 1))) (equiv_refl (d 2)))
      (equiv_trans (equiv_symm (ofSignedRatio_add (SignedRatio.add (raw 0) (raw 1)) (raw 2)))
        ((ofSignedRatio_equiv_iff _ _).mpr reduced))
  unfold sumThree
  have factor : Equiv (sumThree (fun i => mul t (d i))) zero :=
    equiv_trans (add_congr (equiv_symm (mul_add _ _ _)) (equiv_refl (mul t (d 2))))
      (equiv_trans (equiv_symm (mul_add _ _ _)) (equiv_trans (mul_congr (equiv_refl t) vanishes) (mul_zero _)))
  refine equiv_trans (add_congr (add_four _ _ _ _) (equiv_refl _)) ?_
  refine equiv_trans (add_four _ _ _ _) (equiv_trans (add_congr factor (equiv_refl _)) (zero_add _))

private theorem fixed_cell (a b : PositiveRatio) (t : ConstructiveReal) (i j : Fin 3)
    (outside : i = 2 ∨ j = 2) :
    Equiv (ratioCycle a b t i j) (cellCenter a b i j) := by
  have noStep : direction i j = 0 := if_pos outside
  change Equiv (add (mul t (ofSignedRatio ⟨direction i j, reference a b i j, reference_cell_positive a b i j⟩))
    (cellCenter a b i j)) (cellCenter a b i j)
  rw [noStep]
  have zeroStep : Equiv (ofSignedRatio ⟨0, reference a b i j, reference_cell_positive a b i j⟩) zero :=
    (ofSignedRatio_equiv_iff _ _).mpr (by simp [SignedRatio.Equiv, SignedRatio.zero])
  exact equiv_trans (add_congr (equiv_trans (mul_congr (equiv_refl t) zeroStep) (mul_zero _)) (equiv_refl _)) (zero_add _)

private theorem cycle_positive (a b : PositiveRatio) (t : ConstructiveReal)
    (close : Within (pathRadius a b).toQProb zero t) (i j : Fin 3) :
    ∃ floor : PositiveRatio, LE (ofSignedRatio floor.toSignedRatio) (ratioCycle a b t i j) := by
  by_cases outside : i = 2 ∨ j = 2
  · exact ⟨productRatio a b i j, (le_congr (equiv_refl _) (fixed_cell a b t i j outside)).mpr (le_refl _)⟩
  · have small (k : Fin 3) (neq : k ≠ 2) : k.val < 2 := by
      have value_ne : k.val ≠ 2 := fun atBound => neq (Fin.ext atBound)
      omega
    have hi := small i (fun equal => outside (.inl equal))
    have hj := small j (fun equal => outside (.inr equal))
    let cell : Corner := (⟨i.val, hi⟩, ⟨j.val, hj⟩)
    exact ⟨(startRatio a b cell).half, inside_path a b t close cell⟩

private theorem cycle_rational (a b : PositiveRatio) (t : ConstructiveReal)
    (rational : ∃ h : SignedRatio, Equiv t (ofSignedRatio h)) (i j : Fin 3) :
    ∃ r : SignedRatio, Equiv (ratioCycle a b t i j) (ofSignedRatio r) := by
  obtain ⟨h, same⟩ := rational
  let step : SignedRatio := ⟨direction i j, reference a b i j, reference_cell_positive a b i j⟩
  let start := (productRatio a b i j).toSignedRatio
  refine ⟨SignedRatio.add (SignedRatio.mul h step) start, ?_⟩
  change Equiv (add (mul t (ofSignedRatio step)) (ofSignedRatio start)) _
  exact equiv_trans (add_congr (equiv_trans (mul_congr same (equiv_refl _)) (ofSignedRatio_mul h step))
    (equiv_refl _)) (equiv_symm (ofSignedRatio_add _ _))

/-- Full test-class product optimality implies the certified local tests.
The row and column identities hold exactly for the entire affine cycle. -/
theorem ProductMarginalOptimum.local (penalty : SmoothPenalty) (test : ProductMarginalOptimum penalty) :
    LocalProductOptimum penalty := by
  intro a b t rational close
  let baseAmount := fun i j => ofSignedRatio ⟨product a b i j, 1, Nat.zero_lt_one⟩
  have row (parameter : ConstructiveReal) (i : Fin 3) :
      Equiv (sumThree (mass (ratioCycle a b parameter) a b i)) (sumThree (baseAmount i)) :=
    equiv_trans (sumThree_congr _ _ (mass_cycle a b parameter i))
      (fixed_sum parameter (direction i) (baseAmount i) (direction_row i))
  have column (parameter : ConstructiveReal) (j : Fin 3) :
      Equiv (sumThree (fun i => mass (ratioCycle a b parameter) a b i j)) (sumThree (fun i => baseAmount i j)) :=
    equiv_trans (sumThree_congr _ _ (fun i => mass_cycle a b parameter i j))
      (fixed_sum parameter (fun i => direction i j) (fun i => baseAmount i j) (direction_column j))
  have best := test a b (ratioCycle a b t) (cycle_rational a b t rational) (cycle_positive a b t close)
    (fun i => equiv_trans (row t i) (equiv_symm (row zero i)))
    (fun j => equiv_trans (column t j) (equiv_symm (column zero j)))
  let remaining : List (Fin 3 × Fin 3) := [(0, 2), (1, 2), (2, 0), (2, 1), (2, 2)]
  let fixed := fun cell : Fin 3 × Fin 3 => mul (penalty.value (cellCenter a b cell.1 cell.2))
    (cellWeight a b cell.1 cell.2)
  have constantCost (parameter : ConstructiveReal) :
      Equiv (wholeCost penalty a b (ratioCycle a b parameter))
        (add (pathCost penalty a b parameter) (listSum (remaining.map fixed))) := by
    apply add_congr (equiv_refl (pathCost penalty a b parameter))
    apply listSum_map_congr
    intro cell member
    have outside : cell.1 = 2 ∨ cell.2 = 2 := by
      change cell ∈ [(0, 2), (1, 2), (2, 0), (2, 1), (2, 2)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have fixedRatio := fixed_cell a b parameter cell.1 cell.2 outside
    have offsetPositive (whole : ConstructiveReal) (same : Equiv whole (cellCenter a b cell.1 cell.2)) :
        LE (cellCenter a b cell.1 cell.2) whole :=
      (le_congr (equiv_refl _) same).mpr (le_refl _)
    apply mul_congr ?_ (equiv_refl _)
    exact (penalty.uniform (productRatio a b cell.1 cell.2)).congr
      _ _ (offsetPositive _ fixedRatio) (le_refl _) fixedRatio
  exact (add_le_add_right_iff _ _ _).mp ((le_congr (constantCost zero) (constantCost t)).mp best)

/-- Product-reference fitting for separate marginal reports singles out
KL on normalized positive tables in the stated smooth separable class.
The reference law and the choice to preserve independence remain inputs. -/
theorem ProductMarginalOptimum.finiteObjective_eq_KL (penalty : SmoothPenalty)
    (test : ProductMarginalOptimum penalty) (masses : List (PositiveRatio × PositiveRatio))
    (pTotal : Equiv (listSum (masses.map (fun cell => ofSignedRatio cell.1.toSignedRatio))) one)
    (qTotal : Equiv (listSum (masses.map (fun cell => ofSignedRatio cell.2.toSignedRatio))) one) :
    Equiv (penalty.finiteObjective masses)
      (add (Distros.finiteKLSum (masses.map fun (p, q) => (p.toQProb, q.toQProb))).interpret (penalty.value one)) :=
  penalty.finiteObjective_eq_KL (ProductMarginalOptimum.local penalty test) masses pTotal qTotal

end Thesis.Probability.ProductUpdateVariation
