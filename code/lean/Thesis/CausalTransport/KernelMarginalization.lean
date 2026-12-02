import Thesis.CausalTransport.FiniteSource

namespace Thesis
namespace Causality

open Probability

/-!
# Marginalization of finite interventional kernels

Varying the marginalized coordinates partitions a kernel's numerator into
disjoint finite events with a common denominator. Support of the source
kernel then supplies support of the sum. The same identity carries agreement
of joint kernels to a sub-outcome, using only the supplied finite
enumerations and their pointwise agreement witnesses.
-/

namespace ProbabilityTerm

private theorem unionList_event_true_of_mem
    {events : List (Probability.Event X)} {event : Probability.Event X}
    (member : event ∈ events) (value : X) (holds : event value = true) :
    Probability.unionList events value = true := by
  induction events with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | later
      · subst event
        simp [Probability.unionList, Probability.union, holds]
      · simp [Probability.unionList, Probability.union, ih later]

private theorem exists_event_of_unionList_true
    (events : List (Probability.Event X)) (value : X)
    (holds : Probability.unionList events value = true) :
    ∃ event, event ∈ events ∧ event value = true := by
  induction events with
  | nil => simp [Probability.unionList, Probability.bottomEvent] at holds
  | cons head tail ih =>
      simp only [Probability.unionList, Probability.union,
        Bool.or_eq_true] at holds
      rcases holds with headHolds | tailHolds
      · exact ⟨head, by simp, headHolds⟩
      · rcases ih tailHolds with ⟨event, member, eventHolds⟩
        exact ⟨event, by simp [member], eventHolds⟩

theorem marginal_numerator_events_pairwise
    (y z action w : NodeSet S) (reference : S.Assignment) :
    ((marginalAssignments S z reference).map (fun variant =>
      (Kernel.mk (NodeSet.union y z) action w).numeratorEvent variant)).Pairwise
      Probability.disjoint := by
  apply (List.pairwise_map).mpr
  apply List.Pairwise.imp_of_mem
    (p := marginalAssignments_nodup S z reference)
  intro first second firstMember secondMember different
  intro sample firstHolds secondHolds
  apply different
  have firstZ : Kernel.agreesOn z first sample = true := by
    have parts : Kernel.agreesOn y first sample = true ∧
        Kernel.agreesOn z first sample = true ∧
          Kernel.agreesOn w first sample = true := by
      simpa [Kernel.numeratorEvent, Kernel.agreesOn_union, Bool.and_assoc] using
        firstHolds
    exact parts.2.1
  have secondZ : Kernel.agreesOn z second sample = true := by
    have parts : Kernel.agreesOn y second sample = true ∧
        Kernel.agreesOn z second sample = true ∧
          Kernel.agreesOn w second sample = true := by
      simpa [Kernel.numeratorEvent, Kernel.agreesOn_union, Bool.and_assoc] using
        secondHolds
    exact parts.2.1
  have firstProjected := (Kernel.agreesOn_iff_project_eq z first sample).mp firstZ
  have secondProjected := (Kernel.agreesOn_iff_project_eq z second sample).mp secondZ
  funext i
  cases selected : z i with
  | false =>
      exact (marginal_member_agrees_outside firstMember selected).trans
        (marginal_member_agrees_outside secondMember selected).symm
  | true =>
      have projected : S.project z first i = S.project z second i := by
        rw [← firstProjected, ← secondProjected]
      simpa [ObservedSignature.project, selected] using projected

theorem marginal_numerator_union
    (y z action w : NodeSet S) (reference : S.Assignment)
    (yz : NodeSet.Disjoint y z) (wz : NodeSet.Disjoint w z) :
    Probability.unionList
        ((marginalAssignments S z reference).map (fun variant =>
          (Kernel.mk (NodeSet.union y z) action w).numeratorEvent variant)) =
      (Kernel.mk y action w).numeratorEvent reference := by
  funext sample
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro unionHolds
    rcases exists_event_of_unionList_true _ sample unionHolds with
      ⟨event, eventMember, eventHolds⟩
    simp only [List.mem_map] at eventMember
    rcases eventMember with ⟨variant, variantMember, eventEq⟩
    subst event
    have variantY : ∀ i, y i = true -> variant i = reference i := by
      intro i selected
      exact marginal_member_agrees_outside variantMember (yz i selected)
    have variantW : ∀ i, w i = true -> variant i = reference i := by
      intro i selected
      exact marginal_member_agrees_outside variantMember (wz i selected)
    have yAgreement := Kernel.agreesOn_reference_congr y variant reference sample variantY
    have wAgreement := Kernel.agreesOn_reference_congr w variant reference sample variantW
    have parts : Kernel.agreesOn y reference sample = true ∧
        Kernel.agreesOn z variant sample = true ∧
          Kernel.agreesOn w reference sample = true := by
      simpa [Kernel.numeratorEvent, Kernel.agreesOn_union, Bool.and_assoc,
        yAgreement, wAgreement] using eventHolds
    simpa [Kernel.numeratorEvent] using And.intro parts.1 parts.2.2
  · intro targetHolds
    let variant := marginalVariant S z reference sample
    have variantMember := marginalVariant_mem S z reference sample
    apply unionList_event_true_of_mem
      (List.mem_map.mpr ⟨variant, variantMember, rfl⟩) sample
    have variantY : ∀ i, y i = true -> variant i = reference i := by
      intro i selected
      have notZ := yz i selected
      simp [variant, marginalVariant, notZ]
    have variantW : ∀ i, w i = true -> variant i = reference i := by
      intro i selected
      have notZ := wz i selected
      simp [variant, marginalVariant, notZ]
    have variantZ : ∀ i, z i = true -> variant i = sample i := by
      intro i selected
      simp [variant, marginalVariant, selected]
    have yAgreement := Kernel.agreesOn_reference_congr y variant reference sample variantY
    have wAgreement := Kernel.agreesOn_reference_congr w variant reference sample variantW
    have zAgreement := Kernel.agreesOn_reference_congr z variant sample sample variantZ
    have targetParts : Kernel.agreesOn y reference sample = true ∧
        Kernel.agreesOn w reference sample = true := by
      simpa [Kernel.numeratorEvent] using targetHolds
    have yTrue : Kernel.agreesOn y variant sample = true := by
      rw [yAgreement]
      exact targetParts.1
    have wTrue : Kernel.agreesOn w variant sample = true := by
      rw [wAgreement]
      exact targetParts.2
    have zTrue : Kernel.agreesOn z variant sample = true := by
      rw [zAgreement]
      apply (finAll_eq_true_iff _).mpr
      intro i
      cases z i <;> simp
    simp [Kernel.numeratorEvent, Kernel.agreesOn_union, yTrue, zTrue, wTrue]

/--
Finite marginalization partitions a joint cylinder over its marginalized
values.  Support of the source kernel alone is sufficient: the proof rewrites
the source numerator as a finite sum with a common positive denominator, so
definedness of the marginal endpoint is a consequence rather than a premise.
-/
noncomputable def marginalization_equivalentAt
    (model : FiniteLatentSCM S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (disjoint : FourWayDisjoint x y z w)
    (leftSupported : SupportedAt model (.kernel ⟨y, x, w⟩) assignment) :
    EquivalentAt model
      (.kernel ⟨y, x, w⟩)
      (.marginalize z (.kernel ⟨NodeSet.union y z, x, w⟩)) assignment := by
  let variants := marginalAssignments S z assignment
  let leftKernel : Kernel S := ⟨y, x, w⟩
  let jointKernel : Kernel S := ⟨NodeSet.union y z, x, w⟩
  let distribution := leftKernel.distribution model assignment
  let denominator := distribution.probVal (leftKernel.conditionEvent assignment)
  let total := distribution.probVal (leftKernel.numeratorEvent assignment)
  let numerator : S.Assignment -> QProb := fun variant =>
    distribution.probVal (jointKernel.numeratorEvent variant)
  have pairwise :
      (variants.map (fun variant => jointKernel.numeratorEvent variant)).Pairwise
        Probability.disjoint := by
    simpa only [variants, jointKernel] using
      marginal_numerator_events_pairwise y z x w assignment
  have union : Probability.unionList
      (variants.map (fun variant => jointKernel.numeratorEvent variant)) =
        leftKernel.numeratorEvent assignment := by
    simpa only [variants, jointKernel, leftKernel] using
      marginal_numerator_union y z x w assignment disjoint.yz
        disjoint.zw.symm
  have numeratorSum : QProb.Equiv total
      (QProb.listSum (variants.map numerator)) := by
    have additive := distribution.finite_additivity_family
      (variants.map (fun variant => jointKernel.numeratorEvent variant)) pairwise
    rw [union] at additive
    simpa only [total, numerator, List.map_map, Function.comp_apply] using additive
  have leftCanonical : ProbabilityResult.Equivalent
      (leftKernel.denote model assignment)
      (ProbabilityResult.divide (some total) (some denominator)) := by
    exact ProbabilityResult.divide_congr
      (.value (QProb.equiv_refl _)) (.value (QProb.equiv_refl _))
  have variantCanonical : ∀ variant, variant ∈ variants ->
      ProbabilityResult.Equivalent
        (jointKernel.denote model variant)
        (ProbabilityResult.divide (some (numerator variant)) (some denominator)) := by
    intro variant member
    have outside := (mem_marginalAssignments_iff S z assignment variant).mp
      (by simpa only [variants] using member)
    have actionAgreement : ∀ i, x i = true -> variant i = assignment i := by
      intro i selected
      exact outside i (disjoint.xz i selected)
    have conditionAgreement : ∀ i, w i = true -> variant i = assignment i := by
      intro i selected
      exact outside i (disjoint.zw.symm i selected)
    have distributionEq : jointKernel.distribution model variant = distribution := by
      simpa only [jointKernel, leftKernel, distribution] using
        Kernel.distribution_eq_of_action_reference model
          (NodeSet.union y z) y x w w variant assignment actionAgreement
    have denominatorEq : QProb.Equiv
        ((jointKernel.distribution model variant).probVal
          (jointKernel.conditionEvent variant)) denominator := by
      rw [distributionEq]
      apply FiniteProbRecord.probVal_congr
      intro sample
      exact Kernel.agreesOn_reference_congr w variant assignment sample
        conditionAgreement
    have numeratorEq : QProb.Equiv
        ((jointKernel.distribution model variant).probVal
          (jointKernel.numeratorEvent variant)) (numerator variant) := by
      rw [distributionEq]
      exact QProb.equiv_refl _
    simpa only [Kernel.denote] using
      ProbabilityResult.divide_congr (.value numeratorEq) (.value denominatorEq)
  have rightCanonical : ProbabilityResult.Equivalent
      ((ProbabilityTerm.marginalize z (.kernel jointKernel)).denote model assignment)
      (ProbabilityResult.sum (variants.map (fun variant =>
        ProbabilityResult.divide (some (numerator variant)) (some denominator)))) := by
    simpa only [ProbabilityTerm.denote, variants] using
      ProbabilityResult.sum_map_congr_mem variants
        (fun variant => jointKernel.denote model variant)
        (fun variant =>
          ProbabilityResult.divide (some (numerator variant)) (some denominator))
        variantCanonical
  let leftListCanonical : ProbabilityResult.Equivalent
      (leftKernel.denote model assignment)
      (ProbabilityResult.divide
        (some (QProb.listSum (variants.map numerator))) (some denominator)) :=
    ProbabilityResult.trans leftCanonical
      (ProbabilityResult.divide_congr (.value numeratorSum)
        (.value (QProb.equiv_refl _)))
  have listSupported : ProbabilityResult.Supported
      (ProbabilityResult.divide
        (some (QProb.listSum (variants.map numerator))) (some denominator)) :=
    ProbabilityResult.Supported.transport leftListCanonical (by
      simpa only [leftKernel, SupportedAt, denote] using leftSupported)
  exact ProbabilityResult.trans leftListCanonical
    (ProbabilityResult.trans
      (ProbabilityResult.divide_listSum_same_denominator
        (variants.map numerator) denominator listSupported)
      (by
        simpa only [List.map_map, Function.comp_apply] using
          ProbabilityResult.symm rightCanonical))

/-- Source support transports across finite marginalization. -/
noncomputable def marginalization_supportedAt
    (model : FiniteLatentSCM S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (disjoint : FourWayDisjoint x y z w)
    (leftSupported : SupportedAt model (.kernel ⟨y, x, w⟩) assignment) :
    SupportedAt model
      (.marginalize z (.kernel ⟨NodeSet.union y z, x, w⟩)) assignment :=
  SupportedAt.of_equivalent
    (marginalization_equivalentAt model x y z w assignment disjoint
      leftSupported)
    leftSupported

/--
Compatibility wrapper for the primitive-soundness signature, which supplies
support at both endpoints.  The second witness is intentionally unnecessary:
`marginalization_supportedAt` can reconstruct it from the source.
-/
noncomputable def marginalization_soundAt
    (model : FiniteLatentSCM S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (disjoint : FourWayDisjoint x y z w)
    (leftSupported : SupportedAt model (.kernel ⟨y, x, w⟩) assignment)
    (_rightSupported : SupportedAt model
      (.marginalize z (.kernel ⟨NodeSet.union y z, x, w⟩)) assignment) :
    EquivalentAt model
      (.kernel ⟨y, x, w⟩)
      (.marginalize z (.kernel ⟨NodeSet.union y z, x, w⟩)) assignment :=
  marginalization_equivalentAt model x y z w assignment disjoint leftSupported

end ProbabilityTerm

/--
Equality of a joint interventional kernel descends to every sub-outcome.
The proof is deliberately constructive despite `ValueEquivalent` hiding each
pointwise witness behind `Nonempty`: `sum_map_congr_nonempty` opens those
witnesses one finite marginal cell at a time and returns only an inhabited
equivalence.  No function selecting evidence for all assignments is formed.
-/
theorem JointKernelQuery.valueEquivalent_restrictOutcome
    (q : JointKernelQuery S) (left right : ExactModel S)
    (equivalent : q.ValueEquivalent left right)
    (outcome : NodeSet S) (subset : NodeSet.Subset outcome q.outcome) :
    (q.restrictOutcome outcome subset).ValueEquivalent left right := by
  intro assignment
  let rest := NodeSet.diff q.outcome outcome
  have unionEq : NodeSet.union outcome rest = q.outcome := by
    simpa [rest] using NodeSet.union_diff_eq subset
  let disjoint : FourWayDisjoint q.action outcome rest NodeSet.empty :=
    { xy := NodeSet.disjoint_of_subset_right q.action_outcome_disjoint subset
      xz := NodeSet.disjoint_of_subset_right q.action_outcome_disjoint
        (NodeSet.diff_subset_left q.outcome outcome)
      xw := NodeSet.disjoint_empty_right q.action
      yz := by simpa [rest] using NodeSet.disjoint_diff q.outcome outcome
      yw := NodeSet.disjoint_empty_right outcome
      zw := NodeSet.disjoint_empty_right rest }
  have leftMarginal :=
    ProbabilityTerm.marginalization_equivalentAt left q.action outcome rest
      NodeSet.empty assignment disjoint
      ((q.restrictOutcome outcome subset).supportedAt left assignment)
  have rightMarginal :=
    ProbabilityTerm.marginalization_equivalentAt right q.action outcome rest
      NodeSet.empty assignment disjoint
      ((q.restrictOutcome outcome subset).supportedAt right assignment)
  have leftMarginal' :
      ProbabilityResult.Equivalent
        ((q.restrictOutcome outcome subset).sourceTerm.denote left assignment)
        ((ProbabilityTerm.marginalize rest q.sourceTerm).denote left
          assignment) := by
    simpa only [JointKernelQuery.restrictOutcome_sourceTerm,
      JointKernelQuery.sourceTerm, unionEq] using leftMarginal
  have rightMarginal' :
      ProbabilityResult.Equivalent
        ((q.restrictOutcome outcome subset).sourceTerm.denote right assignment)
        ((ProbabilityTerm.marginalize rest q.sourceTerm).denote right
          assignment) := by
    simpa only [JointKernelQuery.restrictOutcome_sourceTerm,
      JointKernelQuery.sourceTerm, unionEq] using rightMarginal
  have middle :
      Nonempty
        (ProbabilityResult.Equivalent
          ((ProbabilityTerm.marginalize rest q.sourceTerm).denote left
            assignment)
          ((ProbabilityTerm.marginalize rest q.sourceTerm).denote right
            assignment)) := by
    simpa only [ProbabilityTerm.denote] using
      ProbabilityResult.sum_map_congr_nonempty
        (ProbabilityTerm.marginalAssignments S rest assignment)
        (fun variant => q.sourceTerm.denote left variant)
        (fun variant => q.sourceTerm.denote right variant)
        equivalent
  rcases middle with ⟨middleEq⟩
  exact ⟨ProbabilityResult.trans leftMarginal'
    (ProbabilityResult.trans middleEq
      (ProbabilityResult.symm rightMarginal'))⟩

end Causality
end Thesis
