import Thesis.CausalTransport.SharedResponseProblem
import Thesis.Causality.SelectedEntropy
import Thesis.Probability.Distros.ProjectedEntropyBounds

/-!
# Identification of entropy in the finite shared-response class

Exact observational rows constrain one rational law over response
tables. Mixtures at this level remain valid laws satisfying the same
rows. They have native realizations by the shared root representation.
Pushing the mixed law through a fixed hard intervention gives the
mixture of its two outcome laws. This is an affine operation even
when observational support of the intervened values is zero.

In this class constant Shannon entropy forces the entire outcome law
to be constant. Two different outcome laws either have different
entropy already or have a feasible midpoint of strictly greater entropy.
The proof uses the closure of the declared shared-response class.
-/

namespace Thesis.Causality.SharedResponse

open Probability Probability.Distros

variable (S : ObservedSignature.{0})

/-- Push the response law through a single fixed intervention before
computing entropy. The outcome probabilities have the actual response
masses aggregated by the intervened assignment. -/
def outcomeLaw (intervention : HardIntervention S) (law : Distro (Table S)) : Distro S.Assignment :=
  law.map (eval S intervention.value)

theorem outcomeLaw_sameLaw_native (intervention : HardIntervention S) (law : Distro (Table S)) :
    (outcomeLaw S intervention law).SameLaw ⟨(asProjectedModel S law.record).model.interventionalDist intervention⟩ := by
  intro event
  exact QProb.equiv_trans (law.map_probVal _ event)
    (QProb.equiv_symm (nativeModel_interventionalValue S law.record intervention event))

/-- Exact observational fitting is convex in the finite shared law. -/
theorem fits_mixture (observed : FiniteProbRecord S.Assignment) (left right : Distro (Table S))
    (first : Fits S observed left.record) (second : Fits S observed right.record)
    (a b : Nat) (positive : 0 < a + b) :
    Fits S observed (left.mixture right a b positive).record := by
  intro event
  refine QProb.equiv_trans (left.record.mixture_probVal right.record a b positive _) ?_
  exact QProb.equiv_trans (QProb.weightedPair_congr a b positive (first event) (second event))
    (QProb.weightedPair_constant a b positive _)

/-- The interventional outcome law is affine in the common source law.
This proof compares all events and allows either mixture weight to vanish. -/
theorem outcomeLaw_mixture (intervention : HardIntervention S) (left right : Distro (Table S))
    (a b : Nat) (positive : 0 < a + b) :
    (outcomeLaw S intervention (left.mixture right a b positive)).SameLaw
      ((outcomeLaw S intervention left).mixture (outcomeLaw S intervention right) a b positive) := by
  intro event
  refine QProb.equiv_trans ((left.mixture right a b positive).map_probVal _ event) ?_
  refine QProb.equiv_trans (left.record.mixture_probVal right.record a b positive _) ?_
  refine QProb.equiv_trans (QProb.weightedPair_congr a b positive
    (QProb.equiv_symm (left.map_probVal _ event)) (QProb.equiv_symm (right.map_probVal _ event))) ?_
  exact QProb.equiv_symm ((outcomeLaw S intervention left).record.mixture_probVal
    (outcomeLaw S intervention right).record a b positive event)

/-- Point identification includes evidence feasibility. An incompatible
observational law therefore cannot identify an outcome or its entropy. -/
def OutcomeLawIdentified (observed : FiniteProbRecord S.Assignment) (intervention : HardIntervention S) : Prop :=
  (∃ law : Distro (Table S), Fits S observed law.record) ∧
  ∀ left right : Distro (Table S), Fits S observed left.record → Fits S observed right.record →
    (outcomeLaw S intervention left).SameLaw (outcomeLaw S intervention right)

def OutcomeEntropyIdentified (observed : FiniteProbRecord S.Assignment) (intervention : HardIntervention S) : Prop :=
  (∃ law : Distro (Table S), Fits S observed law.record) ∧
  ∀ left right : Distro (Table S), Fits S observed left.record → Fits S observed right.record →
    ExactLog.Equiv (jointEntropy (outcomeLaw S intervention left)) (jointEntropy (outcomeLaw S intervention right))

/-- Under the exact linear observational evidence, an intervention's
entropy is point-identified iff its complete outcome law is. The
converse to functional invariance uses the feasible midpoint, so merely
checking entropy agreement on a list of endpoint models would be weaker. -/
theorem outcomeEntropyIdentified_iff_law (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) :
    OutcomeEntropyIdentified S observed intervention ↔ OutcomeLawIdentified S observed intervention := by
  constructor
  · rintro ⟨feasible, constant⟩
    refine ⟨feasible, ?_⟩
    intro left right first second
    let p := outcomeLaw S intervention left
    let q := outcomeLaw S intervention right
    let midpoint := left.mixture right 1 1 (by decide)
    have midFits : Fits S observed midpoint.record := fits_mixture S observed left right first second 1 1 (by decide)
    have sameMid : (outcomeLaw S intervention midpoint).SameLaw (p.mixture q 1 1 (by decide)) :=
      outcomeLaw_mixture S intervention left right 1 1 (by decide)
    have endpoints : ExactLog.Equiv (jointEntropy p) (jointEntropy q) := constant left right first second
    have equalMid : ExactLog.Equiv (jointEntropy p) (jointEntropy (p.mixture q 1 1 (by decide))) :=
      ExactLog.equiv_trans (constant left midpoint first midFits) (jointEntropy_sameLaw sameMid)
    have weighted := ExactLog.equiv_trans
      (ExactLog.add_congr (ExactLog.equiv_refl _)
        (ExactLog.scaleRatio_value_congr (⟨1, 2, by decide⟩ : QProb) (ExactLog.equiv_symm endpoints)))
      (ExactLog.convexPair_constant 1 1 (by decide) (jointEntropy p))
    have comparison := p.entropy_mixture_comparison q S.assignmentGrid
      (assignmentSupport p) (assignmentSupport q) 1 1 (by decide) (by decide) (by decide)
    exact comparison.2.mp (ExactLog.equiv_trans weighted equalMid)
  · rintro ⟨feasible, constant⟩
    exact ⟨feasible, fun left right first second => jointEntropy_sameLaw (constant left right first second)⟩

/-- Each table's readout is an actual complete assignment, listed in the
original signature including its potential zero-mass assignments. -/
theorem outcome_covers (intervention : HardIntervention S) (table : Table S) :
    eval S intervention.value table ∈ S.assignmentGrid.cells :=
  S.assignmentEnumeration_complete _

abbrev InterventionEntropyBounds (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (tolerance : QProb) :=
  (problem S observed).ReadoutEntropyBounds (eval S intervention.value) S.assignmentGrid
    (outcome_covers S intervention) tolerance

abbrev InterventionEntropyResult (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (tolerance : QProb) :=
  (problem S observed).ReadoutEntropyResult (eval S intervention.value) S.assignmentGrid
    (outcome_covers S intervention) tolerance

/-- Exact observational fitting, then a certified rational interval for
the entropy under the declared hard intervention. Successful results
retain source witnesses for both endpoints. Incompatible evidence retains
the original linear refutation. -/
def solveInterventionEntropy (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (tolerance : QProb) (positive : 0 < tolerance.num) :
    InterventionEntropyResult S observed intervention tolerance :=
  (problem S observed).solveReadoutEntropy _ _ (outcome_covers S intervention) tolerance positive

/-- Universal transfer to an original native model in the declared
shared-response graph class. The model's outcome record itself has the
bounded entropy, with no denominator or hidden alphabet cutoff. -/
theorem InterventionEntropyBounds.native_bounds {observed : FiniteProbRecord S.Assignment}
    {intervention : HardIntervention S} {tolerance : QProb}
    (certificate : InterventionEntropyBounds S observed intervention tolerance)
    (original : ProjectedHiddenDAGModel (graph S)) (fitted : NativeFits S observed original) :
    ExactLog.LE (ExactLog.ofSignedRatio certificate.lower)
      (jointEntropy (⟨original.model.interventionalDist intervention⟩ : Distro S.Assignment)) ∧
    ExactLog.LE (jointEntropy (⟨original.model.interventionalDist intervention⟩ : Distro S.Assignment))
      (ExactLog.ofQProb certificate.upper) := by
  let law : Distro (Table S) := ⟨lawOfNative S original.model⟩
  have fits := lawOfNative_fits S observed original fitted
  have valid : (problem S observed).Admissible law :=
    ⟨law_supported S law, (moments_iff_fits S observed law).mpr fits⟩
  have same : (outcomeLaw S intervention law).SameLaw
      (⟨original.model.interventionalDist intervention⟩ : Distro S.Assignment) := by
    intro event
    exact QProb.equiv_trans (law.map_probVal _ event)
      (lawOfNative_interventionalValue S original.model intervention event)
  have entropySame := jointEntropy_sameLaw same
  have bounds := certificate.bounds law valid
  exact ⟨(ExactLog.le_congr (ExactLog.equiv_refl _) entropySame).mp bounds.1,
    (ExactLog.le_congr entropySame (ExactLog.equiv_refl _)).mp bounds.2⟩

/-- Both certificates give actual native populations whose entropies
approach the respective endpoints. The source feasibility witnesses
carry the entire observational law even when some events are impossible. -/
theorem InterventionEntropyBounds.native_witnesses {observed : FiniteProbRecord S.Assignment}
    {intervention : HardIntervention S} {tolerance : QProb}
    (certificate : InterventionEntropyBounds S observed intervention tolerance) :
    ∃ least greatest : ProjectedHiddenDAGModel (graph S),
      NativeFits S observed least ∧ NativeFits S observed greatest ∧
      ExactLog.LE (jointEntropy (⟨least.model.interventionalDist intervention⟩ : Distro S.Assignment))
        (ExactLog.add (ExactLog.ofSignedRatio certificate.lower) (ExactLog.ofQProb tolerance)) ∧
      ExactLog.LE (ExactLog.ofQProb certificate.upper)
        (ExactLog.add (jointEntropy (⟨greatest.model.interventionalDist intervention⟩ : Distro S.Assignment))
          (ExactLog.ofQProb tolerance)) := by
  refine ⟨fittedModel S observed certificate.least, fittedModel S observed certificate.greatest,
    fittedModel_fits S observed certificate.least, fittedModel_fits S observed certificate.greatest, ?_, ?_⟩
  · have same := jointEntropy_sameLaw (outcomeLaw_sameLaw_native S intervention certificate.least.distro)
    exact (ExactLog.le_congr same (ExactLog.equiv_refl _)).mp certificate.lowerGap
  · have same := jointEntropy_sameLaw (outcomeLaw_sameLaw_native S intervention certificate.greatest.distro)
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.add_congr same (ExactLog.equiv_refl _))).mp
      certificate.upperGap

end Thesis.Causality.SharedResponse
