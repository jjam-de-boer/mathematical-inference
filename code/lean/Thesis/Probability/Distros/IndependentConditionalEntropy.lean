import Thesis.Probability.Distros.IndependentConditionalBounds
import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.FiniteProductSupportLaw
import Thesis.Probability.FiniteProductResponse

/-!
# Attained conditional entropy minima for independent exact moments

With the other factors held fixed, the product law is affine in a
single factor. Its exact catalogue decomposition can therefore be used
for the whole readout while varying just that factor. Conditioning
reweights every retained branch by its evidence mass. Concavity gives
a supported catalogue replacement with no larger entropy. Repeating
this step over the factor coordinates proves that the finite product
catalogue contains an actual entropy minimizer.

The argument uses the product hypothesis at the installation step.
A ledger that couples the feasible factors would require a separate
feasibility proof for each replacement. The upper endpoint does not
follow from this argument: convex mixtures of the entire products
may have more entropy than any independent product.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct FiniteProbRecord

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

private def install (laws : Factors Value) (chosen : Fin n) (replacement : FiniteProbRecord (Value chosen)) :
    FiniteProbRecord (Assignment n Value) :=
  record n Value (replaceFactor laws chosen replacement)

private def slice (problem : IndependentMomentProblem Value) (laws : Factors Value) (unit : Assignment n Value)
    (i : Fin n) : QProb :=
  (laws i).probVal (fun value => @decide (value = unit i) (problem.decEq i _ _))

private theorem installed_singleton (laws : Factors Value) (chosen : Fin n)
    (replacement : FiniteProbRecord (Value chosen)) (unit : Assignment n Value) :
    letI := assignmentDecidableEq n Value problem.decEq
    QProb.Equiv ((install laws chosen replacement).probVal (singletonEvent unit))
      (QProb.mul (replacement.probVal (fun value => @decide (value = unit chosen) (problem.decEq chosen _ _)))
        (qProductWithout n chosen (problem.slice laws unit))) := by
  letI := assignmentDecidableEq n Value problem.decEq
  let replaced := replaceFactor laws chosen replacement
  have product := record_rectangular_probVal n Value replaced
    (fun i value => @decide (value = unit i) (problem.decEq i _ _))
  rw [rectangularEvent_assignment_singleton problem.decEq unit] at product
  refine QProb.equiv_trans product (QProb.equiv_trans (qProduct_coordinate n chosen (problem.slice replaced unit)) ?_)
  apply QProb.mul_congr
  · have here : replaced chosen = replacement := replaceFactor_chosen _ _ _
    simp only [slice, here]
    exact QProb.equiv_refl _
  · apply qProductWithout_congr
    intro i other
    have same : replaced i = laws i := replaceFactor_other _ _ _ i other
    simp only [slice, same]
    exact QProb.equiv_refl _

include problem in
private theorem install_sameLaw (laws : Factors Value) (chosen : Fin n)
    (left right : FiniteProbRecord (Value chosen))
    (same : (⟨left⟩ : Distro (Value chosen)).SameLaw ⟨right⟩) :
    (⟨install laws chosen left⟩ : Distro (Assignment n Value)).SameLaw ⟨install laws chosen right⟩ := by
  letI := assignmentDecidableEq n Value problem.decEq
  apply Distro.sameLaw_of_pmf
  intro unit
  exact QProb.equiv_trans (problem.installed_singleton laws chosen left unit)
    (QProb.equiv_trans (QProb.mul_congr (same _) (QProb.equiv_refl _))
      (QProb.equiv_symm (problem.installed_singleton laws chosen right unit)))

include problem in
private theorem install_affine (laws : Factors Value) (chosen : Fin n)
    (left right : FiniteProbRecord (Value chosen)) (a b : Nat) (positive : 0 < a + b) :
    (⟨install laws chosen (left.mixture right a b positive)⟩ : Distro (Assignment n Value)).SameLaw
      ⟨(install laws chosen left).mixture (install laws chosen right) a b positive⟩ := by
  letI := assignmentDecidableEq n Value problem.decEq
  apply Distro.sameLaw_of_pmf
  intro unit
  let event := fun value => @decide (value = unit chosen) (problem.decEq chosen _ _)
  let shared := qProductWithout n chosen (problem.slice laws unit)
  let l := left.probVal event
  let r := right.probVal event
  refine QProb.equiv_trans (problem.installed_singleton laws chosen (left.mixture right a b positive) unit) ?_
  refine QProb.equiv_trans (QProb.mul_congr (left.mixture_probVal right a b positive event) (QProb.equiv_refl shared)) ?_
  have split : QProb.Equiv (QProb.mul (QProb.weightedPair a b positive l r) shared)
      (QProb.weightedPair a b positive (QProb.mul l shared) (QProb.mul r shared)) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.weightedPair_eq_sum a b positive l r) (QProb.equiv_refl _)) ?_
    refine QProb.equiv_trans (QProb.add_mul_distrib _ _ _) ?_
    refine QProb.equiv_trans (QProb.add_congr (QProb.mul_assoc _ _ _) (QProb.mul_assoc _ _ _)) ?_
    exact QProb.equiv_symm (QProb.weightedPair_eq_sum a b positive _ _)
  exact QProb.equiv_trans split (QProb.equiv_trans (QProb.weightedPair_congr a b positive
    (QProb.equiv_symm (problem.installed_singleton laws chosen left unit))
    (QProb.equiv_symm (problem.installed_singleton laws chosen right unit)))
    (QProb.equiv_symm ((install laws chosen left).mixture_probVal (install laws chosen right) a b positive (singletonEvent unit))))

variable (evidence : Event (Assignment n Value)) (readout : Assignment n Value → B)
variable (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) [DecidableEq B]

/-- Shannon entropy of the readout in a supported product model. -/
def SupportedFactors.readoutEntropy (point : SupportedFactors evidence) : ExactLog :=
  conditionalReadoutEntropy (record n Value point.val) evidence point.property readout grid complete

set_option maxHeartbeats 800000 in
private theorem replace_lower (point : SupportedFactors evidence) (fit : problem.Fits point.val) (chosen : Fin n) :
    ∃ candidate : SupportedFactors evidence, problem.Fits candidate.val ∧
      candidate.val chosen ∈ problem.factorCatalogue chosen ∧
      (∀ i, i ≠ chosen → candidate.val i = point.val i) ∧
      ExactLog.LE (candidate.readoutEntropy evidence readout grid complete) (point.readoutEntropy evidence readout grid complete) := by
  letI := problem.decEq chosen
  let localProblem := problem.localProblem chosen
  let decomposition := localProblem.catalogueMixture (problem.exactMoments chosen) ⟨point.val chosen⟩ (fit chosen)
  let joint := decomposition.val.map (install point.val chosen)
  have joined := decomposition.val.law_map_affine (install point.val chosen) (problem.install_affine point.val chosen)
  have input := problem.install_sameLaw point.val chosen decomposition.val.law (point.val chosen) decomposition.property.1
  have same : (⟨joint.law⟩ : Distro (Assignment n Value)).SameLaw ⟨record n Value point.val⟩ := by
    have restored : install point.val chosen (point.val chosen) = record n Value point.val := by
      unfold install
      rw [replaceFactor_self]
    rw [← restored]
    exact joined.symm.trans input
  have jointPositive : joint.law.EventPositive evidence :=
    (QProb.equiv_num_pos_iff (same evidence)).mpr point.property
  obtain ⟨leaf, listed, leafPositive, smaller⟩ := joint.conditional_entropy_lower_leaf evidence jointPositive readout grid complete
  rw [RecordMixture.leaves_map] at listed
  obtain ⟨replacement, localMember, rfl⟩ := List.mem_map.mp listed
  obtain ⟨entry, inCatalogue, realized⟩ := decomposition.property.2 replacement localMember
  let candidate : SupportedFactors evidence := ⟨replaceFactor point.val chosen replacement, leafPositive⟩
  have localFit : localProblem.Admissible ⟨replacement⟩ := by
    rw [← realized]
    exact ⟨(localProblem.lawOfSupportPoint entry).support, (localProblem.lawOfSupportPoint entry).moments⟩
  have unchanged (i : Fin n) (other : i ≠ chosen) : candidate.val i = point.val i :=
    replaceFactor_other _ _ _ _ other
  refine ⟨candidate, ?_, ?_, unchanged, ?_⟩
  · intro i
    by_cases atChosen : i = chosen
    · subst i
      have chosenLaw : candidate.val chosen = replacement := replaceFactor_chosen _ _ _
      rw [chosenLaw]
      exact localFit
    · rw [unchanged i atChosen]
      exact fit i
  · have chosenLaw : candidate.val chosen = replacement := replaceFactor_chosen _ _ _
    rw [chosenLaw]
    exact List.mem_map.mpr ⟨entry, inCatalogue, realized⟩
  · exact (ExactLog.le_congr (ExactLog.equiv_refl _)
      (conditionalReadoutEntropy_sameLaw same evidence jointPositive point.property readout grid complete)).mp smaller

/-- At every supported feasible product, there is a supported catalogue
product whose entropy is no larger. The catalogue is independent of
the chosen readout. -/
theorem catalogue_entropy_lower (point : SupportedFactors evidence) (fit : problem.Fits point.val) :
    ∃ candidate : SupportedFactors evidence, candidate.val ∈ problem.catalogue ∧
      ExactLog.LE (candidate.readoutEntropy evidence readout grid complete) (point.readoutEntropy evidence readout grid complete) := by
  have replaceAll (indices : List (Fin n)) (original : SupportedFactors evidence) (valid : problem.Fits original.val) :
      ∃ candidate : SupportedFactors evidence, problem.Fits candidate.val ∧
        (∀ i ∈ indices, candidate.val i ∈ problem.factorCatalogue i) ∧
        (∀ i ∉ indices, candidate.val i = original.val i) ∧
        ExactLog.LE (candidate.readoutEntropy evidence readout grid complete) (original.readoutEntropy evidence readout grid complete) := by
    induction indices generalizing original with
    | nil =>
      exact ⟨original, valid, fun _ absent => False.elim (List.not_mem_nil absent),
        fun _ _ => rfl, ExactLog.le_refl _⟩
    | cons chosen rest ih =>
      obtain ⟨next, nextFits, chosenListed, unchanged, lowered⟩ :=
        problem.replace_lower evidence readout grid complete original valid chosen
      obtain ⟨candidate, candidateFits, listed, kept, further⟩ := ih next nextFits
      refine ⟨candidate, candidateFits, ?_, ?_, ExactLog.le_trans further lowered⟩
      · intro i member
        by_cases later : i ∈ rest
        · exact listed i later
        · have atChosen : i = chosen := (List.mem_cons.mp member).resolve_right later
          subst i
          rw [kept chosen later]
          exact chosenListed
      · intro i absent
        have first : i ≠ chosen := fun same => absent (List.mem_cons.mpr (Or.inl same))
        have later : i ∉ rest := fun member => absent (List.mem_cons_of_mem _ member)
        exact (kept i later).trans (unchanged i first)
  obtain ⟨candidate, _, listed, _, lower⟩ := replaceAll (List.finRange n) point fit
  exact ⟨candidate, enumeration_mem_of_coordinate_mem n _ _ candidate.val
    (fun i => listed i (List.mem_finRange _)), lower⟩

private def minimizingEntropy (score : A → ExactLog) (head : A) (tail : List A) :
    {selected : A // selected ∈ head :: tail ∧ ∀ candidate ∈ head :: tail, ExactLog.LE (score selected) (score candidate)} :=
  match tail with
  | [] => ⟨head, List.mem_cons_self .., fun candidate member =>
      by
        have equal := List.mem_singleton.mp member
        subst candidate
        exact ExactLog.le_refl _⟩
  | next :: rest =>
    let best := minimizingEntropy score next rest
    if firstBetter : ExactLog.LE (score head) (score best.val) then
      ⟨head, List.mem_cons_self .., fun candidate member => by
        rcases List.mem_cons.mp member with rfl | later
        · exact ExactLog.le_refl _
        · exact ExactLog.le_trans firstBetter (best.property.2 candidate later)⟩
    else
      ⟨best.val, List.mem_cons_of_mem _ best.property.1, fun candidate member => by
        rcases List.mem_cons.mp member with selected | later
        · subst candidate
          exact (ExactLog.le_total (score head) (score best.val)).resolve_left firstBetter
        · exact best.property.2 candidate later⟩

/-- An attained lower endpoint, with the original compatible product
and its positive-evidence witness. -/
structure SharpConditionalEntropyMinimum where
  minimizer : SupportedFactors evidence
  fits : problem.Fits minimizer.val
  bound : ∀ point : SupportedFactors evidence, problem.Fits point.val →
    ExactLog.LE (minimizer.readoutEntropy evidence readout grid complete) (point.readoutEntropy evidence readout grid complete)

inductive ConditionalEntropyMinimumResult where
  | unsupported (excluded : ∀ point : SupportedFactors evidence, ¬ problem.Fits point.val)
  | minimum (sharp : problem.SharpConditionalEntropyMinimum evidence readout grid complete)

/-- Search the finite actual catalogue and return its attaining law.
Only the supported part of the class participates in the comparison.
Causal clients can separately classify incompatibility and mixed support. -/
def solveConditionalEntropyMinimum : problem.ConditionalEntropyMinimumResult evidence readout grid complete :=
  match listed : problem.supportedCatalogue evidence with
  | [] => .unsupported (fun point fits => by
      obtain ⟨candidate, member, _⟩ := problem.catalogue_entropy_lower evidence readout grid complete point fits
      have supported := (problem.mem_supportedCatalogue_iff evidence candidate).mpr member
      rw [listed] at supported
      exact List.not_mem_nil supported)
  | first :: rest =>
    let score := fun point : SupportedFactors evidence => point.readoutEntropy evidence readout grid complete
    let best := minimizingEntropy score first rest
    .minimum {
      minimizer := best.val
      fits := problem.catalogue_fits best.val.val
        ((problem.mem_supportedCatalogue_iff evidence best.val).mp (listed.symm ▸ best.property.1))
      bound := fun point pointFits => by
        obtain ⟨candidate, member, lower⟩ := problem.catalogue_entropy_lower evidence readout grid complete point pointFits
        have supported := (problem.mem_supportedCatalogue_iff evidence candidate).mpr member
        rw [listed] at supported
        exact ExactLog.le_trans (best.property.2 candidate supported) lower
    }

end Thesis.Probability.Distros.IndependentMomentProblem
