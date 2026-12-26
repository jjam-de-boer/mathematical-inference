import Thesis.Probability.Distros.LearnabilityInformationKL
import Thesis.Probability.Distros.EntropyUniform

/-!
When an update specifies the two marginal laws, Shannon entropy selects
their independent coupling. The conclusion follows from information
as KL to the product. It applies to rational laws with null cells.
The fixed-marginal result gives a positive counterpart to the checked
Pearson counterexample on the same kind of evidence.
-/

namespace Thesis.Probability.Distros.StochasticStudy.TargetGrid

open ExactLog FiniteProbRecord

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

theorem information_zero_iff (grid : TargetGrid A B) (law : Distro (A × B)) :
    Equiv (grid.information law) zero ↔ law.SameLaw (independentMarginals law) :=
  ⟨fun no => (law.relativeEntropyOnSupport_zero_iff _ grid.pairs
      (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
      (grid.independentMarginals_dominated law)).mp
      (equiv_trans (equiv_symm (grid.information_eq_kl law)) no),
    fun same => equiv_trans (grid.information_eq_kl law)
      ((law.relativeEntropyOnSupport_zero_iff _ grid.pairs
        (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
        (grid.independentMarginals_dominated law)).mpr same)⟩

theorem information_nonnegative (grid : TargetGrid A B) (law : Distro (A × B)) :
    LE zero (grid.information law) :=
  (le_congr (equiv_refl _) (equiv_symm (grid.information_eq_kl law))).mp
    (law.relativeEntropyOnSupport_nonnegative _ grid.pairs
      (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
      (grid.independentMarginals_dominated law))

omit [DecidableEq A] [DecidableEq B] in
private theorem product_left (p : Distro A) (q : Distro B) :
    ((p.product q).map Prod.fst).SameLaw p := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal _ _ _) ?_
  have rectangular := p.record.product_probVal q.record event topEvent
  simp only [topEvent, Bool.and_true] at rectangular
  exact QProb.equiv_trans rectangular <| QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) q.normalization)
    (QProb.mul_one _)

omit [DecidableEq A] [DecidableEq B] in
private theorem product_right (p : Distro A) (q : Distro B) :
    ((p.product q).map Prod.snd).SameLaw q := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal _ _ _) ?_
  have rectangular := p.record.product_probVal q.record topEvent event
  simp only [topEvent, Bool.true_and] at rectangular
  exact QProb.equiv_trans rectangular <| QProb.equiv_trans (QProb.mul_congr p.normalization (QProb.equiv_refl _))
    (QProb.one_mul _)

/-- The product uniquely maximizes joint entropy under the two declared
marginal laws. Independent coupling is a conclusion about this update
problem. Declaring marginal evidence in a causal model alone imposes
no such independence assumption. -/
theorem product_max_entropy (grid : TargetGrid A B) (p : Distro A) (q : Distro B) (law : Distro (A × B))
    (left : (law.map Prod.fst).SameLaw p) (right : (law.map Prod.snd).SameLaw q) :
    let part := (law.entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1))
    let maximum := ((p.product q).entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1))
    LE part maximum ∧ (Equiv part maximum ↔ law.SameLaw (p.product q)) := by
  let product := p.product q
  let a := p.entropy grid.target (fun atom _ _ => grid.targetComplete atom.1)
  let b := q.entropy grid.outcomes (fun atom _ _ => grid.outcomesComplete atom.1)
  let maximum := product.entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1)
  let part := law.entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1)
  have coordinates (r : Distro (A × B)) (left : (r.map Prod.fst).SameLaw p) (right : (r.map Prod.snd).SameLaw q) :
      Equiv (grid.information r) (sub (add a b) (r.entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1))) :=
    add_congr (add_congr (Distro.entropy_sameLaw left grid.target
        (fun atom _ _ => grid.targetComplete atom.1) (fun atom _ _ => grid.targetComplete atom.1))
      (Distro.entropy_sameLaw right grid.outcomes
        (fun atom _ _ => grid.outcomesComplete atom.1) (fun atom _ _ => grid.outcomesComplete atom.1))) (equiv_refl _)
  have independent : (independentMarginals product).SameLaw product := (product_left p q).product (product_right p q)
  have zeroProduct := (grid.information_zero_iff product).mpr independent.symm
  have sum : Equiv (add a b) maximum := (sub_equiv_zero_iff _ _).mp
    (equiv_trans (equiv_symm (coordinates product (product_left p q) (product_right p q))) zeroProduct)
  have bound : LE part (add a b) := (zero_le_sub_iff _ _).mp
    ((le_congr (equiv_refl _) (coordinates law left right)).mp (grid.information_nonnegative law))
  refine ⟨(le_congr (equiv_refl _) sum).mp bound, ?_⟩
  have exactly : Equiv part maximum ↔ Equiv (grid.information law) zero :=
    ⟨fun equal => equiv_trans (coordinates law left right) ((sub_equiv_zero_iff _ _).mpr
      (equiv_trans sum (equiv_symm equal))),
      fun zeroInfo => equiv_trans (equiv_symm ((sub_equiv_zero_iff _ _).mp
        (equiv_trans (equiv_symm (coordinates law left right)) zeroInfo))) sum⟩
  have sameProduct : (independentMarginals law).SameLaw product := left.product right
  exact exactly.trans ((grid.information_zero_iff law).trans
    ⟨fun same => same.trans sameProduct, fun same => same.trans sameProduct.symm⟩)

private theorem grid_score_congr {X : Type w} [DecidableEq X] (g : EntropyGrid X)
    {first second : Distro X} (same : first.SameLaw second) (score : X → ExactLog) :
    Equiv (first.gridLogExpectation g score) (second.gridLogExpectation g score) :=
  listSum_map_congr g.cells _ _ (fun cell _ => scaleRatio_weight_congr (same (singletonEvent cell)) _)

/-- For every positive product reference, KL uniquely chooses the
product of the reported marginals. The reference score remains constant
across compatible couplings, so the existing entropy comparison gives
both optimality and its equality case, including observed null cells. -/
theorem product_reference_min_KL (grid : TargetGrid A B) (r : Distro A) (s : Distro B)
    (rPositive : r.GridPositive grid.target) (sPositive : s.GridPositive grid.outcomes)
    (p : Distro A) (q : Distro B) (law : Distro (A × B))
    (left : (law.map Prod.fst).SameLaw p) (right : (law.map Prod.snd).SameLaw q) :
    let reference := r.product s
    let best := p.product q
    let supported := fun (joint : Distro (A × B)) => joint.relativeEntropyOnSupport reference grid.pairs
      (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
      (fun cell included _ => grid.product_reference_positive r s rPositive sPositive cell included)
    LE (supported best) (supported law) ∧ (Equiv (supported best) (supported law) ↔ law.SameLaw best) := by
  let best := p.product q
  let ref := r.product s
  let scoreA := referenceLogScore ∘ r.pmf
  let scoreB := referenceLogScore ∘ s.pmf
  let constant := add (p.gridLogExpectation grid.target scoreA) (q.gridLogExpectation grid.outcomes scoreB)
  have expression (joint : Distro (A × B)) (a : (joint.map Prod.fst).SameLaw p) (b : (joint.map Prod.snd).SameLaw q) := by
    let dominated : joint.GridAbsolutelyContinuous ref grid.pairs :=
      fun cell included _ => grid.product_reference_positive r s rPositive sPositive cell included
    have common := equiv_trans (grid.product_reference_score joint r s dominated)
      (add_congr (grid_score_congr grid.target a scoreA) (grid_score_congr grid.outcomes b scoreB))
    exact equiv_trans
      (joint.relativeEntropyOnSupport_score_sub ref grid.pairs
        (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1) dominated)
      (add_congr common (equiv_refl _))
  have optimal := grid.product_max_entropy p q law left right
  have bestFormula := expression best (product_left p q) (product_right p q)
  have lawFormula := expression law left right
  refine ⟨(le_congr bestFormula lawFormula).mpr
    ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr optimal.1)), ?_⟩
  refine Iff.trans ?_ optimal.2
  rw [equiv_iff_le, equiv_iff_le]
  exact ⟨fun order => ⟨(neg_le_neg_iff _ _).mp ((add_le_add_left_iff _ _ constant).mp
      ((le_congr bestFormula lawFormula).mp order.1)),
    (neg_le_neg_iff _ _).mp ((add_le_add_left_iff _ _ constant).mp
      ((le_congr lawFormula bestFormula).mp order.2))⟩,
    fun order => ⟨(le_congr bestFormula lawFormula).mpr
      ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr order.1)),
    (le_congr lawFormula bestFormula).mpr
      ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr order.2))⟩⟩

/-- Against the uniform reference on the full declared table, the
independent coupling is also the unique KL update for fixed marginals. -/
theorem uniform_reference_note (grid : TargetGrid A B) (p : Distro A) (q : Distro B) (law : Distro (A × B))
    (left : (law.map Prod.fst).SameLaw p) (right : (law.map Prod.snd).SameLaw q)
    (nonempty : 0 < grid.pairs.cells.length) :
    let reference := grid.pairs.uniform nonempty
    let best := p.product q
    let kl := fun joint : Distro (A × B) => joint.relativeEntropy reference grid.pairs
      (fun atom _ _ => grid.pairsComplete atom.1) (grid.pairs.uniform_support nonempty) (grid.pairs.uniform_positive nonempty)
    LE (kl best) (kl law) ∧ (Equiv (kl best) (kl law) ↔ law.SameLaw best) := by
  let reference := grid.pairs.uniform nonempty
  let best := p.product q
  let constant := log (PositiveRatio.ofNat grid.pairs.cells.length nonempty)
  have expression (joint : Distro (A × B)) :=
    equiv_trans (joint.relativeEntropy_cross_sub reference grid.pairs
        (fun atom _ _ => grid.pairsComplete atom.1) (grid.pairs.uniform_support nonempty) (grid.pairs.uniform_positive nonempty))
      (add_congr (joint.crossEntropy_uniform grid.pairs (fun atom _ _ => grid.pairsComplete atom.1) nonempty) (equiv_refl _))
  have optimal := grid.product_max_entropy p q law left right
  refine ⟨(le_congr (expression best) (expression law)).mpr
    ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr optimal.1)), ?_⟩
  refine Iff.trans ?_ optimal.2
  rw [equiv_iff_le, equiv_iff_le]
  exact ⟨fun order => ⟨(neg_le_neg_iff _ _).mp ((add_le_add_left_iff _ _ constant).mp
      ((le_congr (expression best) (expression law)).mp order.1)),
    (neg_le_neg_iff _ _).mp ((add_le_add_left_iff _ _ constant).mp
      ((le_congr (expression law) (expression best)).mp order.2))⟩,
    fun order => ⟨(le_congr (expression best) (expression law)).mpr
      ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr order.1)),
    (le_congr (expression law) (expression best)).mpr
      ((add_le_add_left_iff _ _ constant).mpr ((neg_le_neg_iff _ _).mpr order.2))⟩⟩

end Thesis.Probability.Distros.StochasticStudy.TargetGrid
