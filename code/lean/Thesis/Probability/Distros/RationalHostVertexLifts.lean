import Thesis.Probability.Distros.RationalHostConvexBand

/-!
# Vertex lifts at a fixed macro law

For any rational convex decomposition of an original population, lift
every component at the same macro law and mix those installed laws.
Affine marginal risk also makes the mixed margins safe for *all*
admitted lifts. The result applies in particular to a convex
decomposition over the vertices of a declared rational polytope.
-/

namespace Thesis.Probability.Distros.RationalLinear.HostDesignProblem

open SignedRatio

variable {read targetCount old joint k : Nat} (host : HostDesignProblem read targetCount old joint)

private theorem mixture_total {n : Nat} (points : Fin k → Fin n → SignedRatio)
    (weights : Fin k → SignedRatio) (total : Equiv (listSum ((List.finRange k).map weights)) one) :
    Equiv (listSum ((indexedTerms points weights).map Prod.fst)) one := by
  simpa only [indexedTerms, List.map_map, Function.comp_def] using total

private theorem mixture_rows {n : Nat} (points : Fin k → Fin n → SignedRatio)
    (weights : Fin k → SignedRatio) (nonnegative : ∀ i, Nonnegative (weights i))
    (total : Equiv (listSum ((List.finRange k).map weights)) one)
    (rows : List (Inequality n)) (all : ∀ i, Satisfies rows (points i)) :
    Satisfies rows (blend (indexedTerms points weights)) := by
  intro row listed
  refine row.holds_blend (indexedTerms points weights) ?_ (mixture_total points weights total) ?_
  · intro entry member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact nonnegative index
  · intro entry member _
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact all index row listed

private theorem weighted_constant (weights : Fin k → SignedRatio) (value : SignedRatio)
    (total : Equiv (listSum ((List.finRange k).map weights)) one) :
    Equiv (listSum ((List.finRange k).map (fun i => mul (weights i) value))) value := by
  have distributive := listSum_mul ((List.finRange k).map weights) value
  rw [List.map_map] at distributive
  exact equiv_trans (equiv_symm distributive) (equiv_trans (mul_congr total (equiv_refl _)) (one_mul _))

private theorem pair_mixture (vertices : Fin k → Fin old → SignedRatio)
    (target : Fin targetCount → SignedRatio) (weights : Fin k → SignedRatio)
    (total : Equiv (listSum ((List.finRange k).map weights)) one) (i : Fin (old + targetCount)) :
    Equiv (blend (indexedTerms (fun v => Fin.addCases (vertices v) target) weights) i)
      (Fin.addCases (blend (indexedTerms vertices weights)) target i) := by
  refine Fin.addCases (motive := fun i =>
    Equiv (blend (indexedTerms (fun v => Fin.addCases (vertices v) target) weights) i)
      (Fin.addCases (blend (indexedTerms vertices weights)) target i))
      (fun j => ?_) (fun j => ?_) i
  · simp only [blend, indexedTerms, List.map_map, Function.comp_def, Fin.addCases_left]
    exact equiv_refl _
  · simpa only [blend, indexedTerms, List.map_map, Function.comp_def, Fin.addCases_right] using
      weighted_constant weights (target j) total

structure VertexLift (original : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio) where
  installedLaw : Fin joint → SignedRatio
  admits : Satisfies host.installed installedLaw
  liftOld : host.OldMargin original installedLaw
  liftMacro : host.NewMargin target installedLaw
  keeps : host.Retains target original
  everySafe : ∀ law, Satisfies host.installed law → host.OldMargin original law →
    host.NewMargin target law → Satisfies host.safety law

/-- Construct the joint mixture and certify every admitted joint law at
the resulting margins. The weights and the selected macro law are the
same in every part of the proof. -/
def mixVertexLifts (checked : host.CheckedSafety) (vertices : Fin k → Fin old → SignedRatio)
    (target : Fin targetCount → SignedRatio) (weights : Fin k → SignedRatio)
    (nonnegative : ∀ i, Nonnegative (weights i))
    (total : Equiv (listSum ((List.finRange k).map weights)) one)
    (qualifies : ∀ i, host.ForPopulation (vertices i) target) :
    host.VertexLift (blend (indexedTerms vertices weights)) target := by
  let contract := host.toParametricInstallation
  let lifted (i : Fin k) := contract.lift (vertices i) target (qualifies i).2.1
  let laws := fun i => (lifted i).val
  let mixed := blend (indexedTerms laws weights)
  let original := blend (indexedTerms vertices weights)
  let pairs (i : Fin k) : Fin (old + targetCount) → SignedRatio := Fin.addCases (vertices i) target
  have pairFits (i : Fin k) : Satisfies (host.pairRows checked) (pairs i) :=
    (host.pairRows_iff checked (vertices i) target).mpr (qualifies i)
  have rows : Satisfies (host.pairRows checked) (blend (indexedTerms pairs weights)) :=
    mixture_rows pairs weights nonnegative total (host.pairRows checked) pairFits
  have atPair : Satisfies (host.pairRows checked) (Fin.addCases original target) := by
    intro row listed
    exact (le_congr (dot_congr _ row.coefficients _ _ (pair_mixture vertices target weights total))
      (equiv_refl _)).mp (rows row listed)
  let sound := (host.pairRows_iff checked original target).mp atPair
  refine ⟨mixed, mixture_rows laws weights nonnegative total host.installed (fun i => (lifted i).property.1),
    fun i => ?_, fun i => ?_, sound.1, sound.2.2⟩
  · refine equiv_trans ?_ (equiv_symm (dot_blend (host.oldMap i) (indexedTerms laws weights)))
    simp only [blend, indexedTerms, List.map_map, Function.comp_def]
    apply listSum_map_congr
    intro j
    refine mul_congr (equiv_refl _) ?_
    exact (lifted j).property.2.1 i
  · refine equiv_trans (equiv_symm (weighted_constant weights (target i) total)) ?_
    refine equiv_trans ?_ (equiv_symm (dot_blend (host.newMap i) (indexedTerms laws weights)))
    simp only [indexedTerms, List.map_map, Function.comp_def]
    apply listSum_map_congr
    intro j
    refine mul_congr (equiv_refl _) ?_
    exact (lifted j).property.2.2 i

/-- If the declared vertices decompose every compatible original law,
this is an exact vertex test for the whole band at a fixed macro. -/
theorem servesBand_iff_vertices (checked : host.CheckedSafety)
    (center radii : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio)
    (vertices : Fin k → {p : Fin old → SignedRatio // Satisfies (host.populationRows center radii) p})
    (decomposes : ∀ population, Satisfies (host.populationRows center radii) population →
      ∃ weights : Fin k → SignedRatio, (∀ i, Nonnegative (weights i)) ∧
        Equiv (listSum ((List.finRange k).map weights)) one ∧
        ∀ j, Equiv (blend (indexedTerms (fun i => (vertices i).val) weights) j) (population j)) :
    host.ServesOn (host.InBand center radii) target ↔ Satisfies host.candidates target ∧
      ∀ i, host.ForPopulation (vertices i).val target := by
  rw [host.servesBand_iff checked center radii target]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro all i
    exact (host.pairRows_iff checked (vertices i).val target).mp (all _ (vertices i).property)
  · intro all population fits
    obtain ⟨weights, nonnegative, total, same⟩ := decomposes population fits
    let points := fun i => (vertices i).val
    let mixed := host.mixVertexLifts checked points target weights nonnegative total all
    have atMixture := (host.pairRows_iff checked _ target).mpr
      ⟨mixed.keeps, ⟨mixed.installedLaw, mixed.admits, mixed.liftOld, mixed.liftMacro⟩, mixed.everySafe⟩
    intro row listed
    have equal (i : Fin (old + targetCount)) :
        Equiv (Fin.addCases (blend (indexedTerms points weights)) target i) (Fin.addCases population target i) := by
      refine Fin.addCases (motive := fun i =>
        Equiv (Fin.addCases (blend (indexedTerms points weights)) target i) (Fin.addCases population target i))
        (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.addCases_left] using same j
      · simp only [Fin.addCases_right]
        exact equiv_refl _
    exact (le_congr (dot_congr _ row.coefficients _ _ equal) (equiv_refl _)).mp (atMixture row listed)

end Thesis.Probability.Distros.RationalLinear.HostDesignProblem
