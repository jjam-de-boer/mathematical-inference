import Thesis.CausalTransport.ResponseParityConditionalValue

namespace Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program

open Probability FiniteProbRecord RegisterWiring QualitativeTies CalibratedCircuit
open MenuNative.PairedReadout (arm)

variable {p : Program} {rate : BoundedRate}

attribute [local irreducible] Program.commands

/-!
# Exact rational reductions to one supported conditional query

Both directions quantify over all finite rational hidden DAGs with the
fixed projected graph and the complete advertised observation law.
For an admitted branch, construct the independent factor bank and all
routing rows, then copy both companion replies. Restricting that model
recovers its original same-unit response parities, so the two decisive
masses give the stipulated branch. Conversely every fitting native
model supplies a bank and a branch by the joint report calculation.
-/

private def reporterAllocation {values : Fin p.width → BoundedRate} {support disagree : Bool}
    (state : p.State rate support disagree values) : MenuAllocation (p.law rate) :=
  let base := BoundedCircuit.calibratedAllocation p.commands values state.valid state.pinned
  have read (index : Fin p.width) (bit : Bool) (known : (values index).val.Equiv (bitRate bit).val) :=
    QProb.equiv_trans
      (show (MultiplicationGate.armRate base.factors (register p.commands.length index)).Equiv
        (RegisterRate.encode (values index).val) from
        BoundedCircuit.register_rates p.commands values index ▸ QProb.equiv_refl _)
      (RegisterRate.encode_congr known)
  have encoded (bit : Bool) :
      (RegisterRate.encode (bitRate bit).val).Equiv (ReporterRouting.leftRate bit).val := by
    cases bit <;> decide
  ReporterRouting.extendTwoRows base p.supportArms p.jointArms support (support && disagree)
    (QProb.equiv_trans (read p.supportBit support state.supportRead) (encoded support))
    (QProb.equiv_trans (read p.nullBit (!support) state.nullRead) (encoded (!support)))
    (QProb.equiv_trans (read p.jointBit (support && disagree) state.jointRead) (encoded (support && disagree)))
    (QProb.equiv_trans (read p.jointComplement (!(support && disagree)) state.complementRead)
      (encoded (!(support && disagree))))

private def liftAllocation (allocation : MenuAllocation (p.law rate)) : p.NativeFit rate :=
  let base := MenuNative.model p.defaultMenu allocation
  ⟨⟨_, MenuNative.PairedReadout.lift_projected _ _ _ _ base (fun _ _ => rfl),
    MenuNative.PairedReadout.lift p.defaultMenu p.firstCopy p.secondCopy p.proxy base⟩,
    MenuNative.PairedReadout.lift_fits _ (p.law rate) _ _ _ rfl base
      (MenuNative.model_fits p.defaultMenu allocation)⟩

private theorem liftAllocation_rate (witness : MenuAllocation (p.law rate)) (i : Fin p.armCount)
    (event : Event Bool) :
    (((allocation (liftAllocation witness)).factors i).probVal event).Equiv
      ((witness.factors i).probVal event) := by
  let base := MenuNative.model p.defaultMenu witness
  exact QProb.equiv_trans
    (MenuNative.PairedReadout.restrict_lift_parity p.defaultMenu p.firstCopy p.secondCopy p.proxy
      base (restricted_projected (liftAllocation witness)) i event)
    (MenuNative.model_armResponseParity_probVal p.defaultMenu witness i event)

/-- Every admitted arithmetic branch has a fitted native witness with
exactly its support and, when supported, its conditional value. -/
theorem realize_native (support disagree : Bool) (allowed : p.Allowed rate support disagree) :
    ∃ fit : p.NativeFit rate, (p.query.Supported fit.val.model ↔ support = true) ∧
      ∀ positive : p.query.Supported fit.val.model,
        (p.query.value fit.val.model positive).Equiv (branchValue disagree) := by
  obtain ⟨values, state⟩ := p.realize rate support disagree allowed
  let witness := reporterAllocation (rate := rate) state
  let fit := liftAllocation witness
  have read (index : Fin p.width) (bit : Bool) (known : (values index).val.Equiv (bitRate bit).val) :
      (MultiplicationGate.armRate (allocation fit).factors (register p.commands.length index)).Equiv
        (PairedReporterRouting.switchPass bit) := by
    refine QProb.equiv_trans (liftAllocation_rate witness (register p.commands.length index) _) ?_
    refine QProb.equiv_trans ?_ (QProb.equiv_trans (RegisterRate.encode_congr known) (encoded_switchPass bit))
    exact BoundedCircuit.register_rates p.commands values index ▸ QProb.equiv_refl _
  exact ⟨fit, branch_readout fit support disagree
    (decisive_mass fit false support (read p.supportBit support state.supportRead))
    (decisive_mass fit true (support && disagree) (read p.jointBit (support && disagree) state.jointRead))⟩

/-- The special case with no fitted models is kept distinct from null
interventional evidence in a fitted model. -/
theorem compatible_iff :
    Nonempty (p.NativeFit rate) ↔ p.null.HasRootAt rate ∨ p.supported.HasRootAt rate := by
  constructor
  · intro ⟨fit⟩
    obtain ⟨support, disagree, allowed, _, _⟩ := classify_native fit
    cases support
    · exact Or.inl (allowed.1 rfl)
    · exact Or.inr (allowed.2.1 rfl)
  · intro roots
    rcases roots with null | supported
    · obtain ⟨fit, _, _⟩ := realize_native false false ⟨fun _ => null, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      exact ⟨fit⟩
    · obtain ⟨fit, _, _⟩ := realize_native true false ⟨fun h => Bool.noConfusion h, fun _ => supported, fun h => Bool.noConfusion h⟩
      exact ⟨fit⟩

theorem null_evidence_iff :
    (∃ fit : p.NativeFit rate, ¬ p.query.Supported fit.val.model) ↔ p.null.HasRootAt rate := by
  constructor
  · rintro ⟨fit, noEvidence⟩
    obtain ⟨support, disagree, allowed, positive, _⟩ := classify_native fit
    cases support
    · exact allowed.1 rfl
    · exact False.elim (noEvidence (positive.mpr rfl))
  · intro root
    obtain ⟨fit, positive, _⟩ := realize_native false false ⟨fun _ => root, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    exact ⟨fit, fun evidence => Bool.noConfusion (positive.mp evidence)⟩

/-- The attained supported values are exactly zero if the support
system has a root, and also one half if the disagreement system has
a root. A null model contributes no value. -/
theorem supported_value_iff (value : QProb) :
    (∃ fit : p.NativeFit rate, ∃ positive : p.query.Supported fit.val.model,
      (p.query.value fit.val.model positive).Equiv value) ↔
      p.supported.HasRootAt rate ∧
        (QProb.zero.Equiv value ∨ (p.disagreement.HasRootAt rate ∧ half.Equiv value)) := by
  constructor
  · rintro ⟨fit, positive, actual⟩
    obtain ⟨support, disagree, allowed, supported, conditional⟩ := classify_native fit
    have root := allowed.2.1 (supported.mp positive)
    have valueAt := QProb.equiv_trans (QProb.equiv_symm (conditional positive)) actual
    cases disagree
    · exact ⟨root, Or.inl valueAt⟩
    · exact ⟨root, Or.inr ⟨allowed.2.2 rfl, valueAt⟩⟩
  · rintro ⟨root, zero | ⟨disagreement, upper⟩⟩
    · obtain ⟨fit, supported, conditional⟩ :=
        realize_native true false ⟨fun h => Bool.noConfusion h, fun _ => root, fun h => Bool.noConfusion h⟩
      exact ⟨fit, supported.mpr rfl, QProb.equiv_trans (conditional (supported.mpr rfl)) zero⟩
    · obtain ⟨fit, supported, conditional⟩ :=
        realize_native true true ⟨fun h => Bool.noConfusion h, fun _ => root, fun _ => disagreement⟩
      exact ⟨fit, supported.mpr rfl, QProb.equiv_trans (conditional (supported.mpr rfl)) upper⟩

theorem positive_evidence_iff :
    (∃ fit : p.NativeFit rate, p.query.Supported fit.val.model) ↔ p.supported.HasRootAt rate := by
  constructor
  · rintro ⟨fit, positive⟩
    exact ((supported_value_iff (p.query.value fit.val.model positive)).mp
      ⟨fit, positive, QProb.equiv_refl _⟩).1
  · intro root
    obtain ⟨fit, positive, _⟩ := (supported_value_iff (p := p) (rate := rate) QProb.zero).mpr
      ⟨root, Or.inl (QProb.equiv_refl _)⟩
    exact ⟨fit, positive⟩

/-- Two supported models disagree on this single query exactly when
both the support and disagreement systems have roots. -/
theorem disagreement_iff :
    (∃ left right : p.NativeFit rate,
      ∃ l : p.query.Supported left.val.model, ∃ r : p.query.Supported right.val.model,
        ¬ (p.query.value left.val.model l).Equiv (p.query.value right.val.model r)) ↔
      p.supported.HasRootAt rate ∧ p.disagreement.HasRootAt rate := by
  constructor
  · rintro ⟨left, right, l, r, different⟩
    let x := p.query.value left.val.model l
    let y := p.query.value right.val.model r
    obtain ⟨root, lx | ⟨disagree, _⟩⟩ := (supported_value_iff x).mp ⟨left, l, QProb.equiv_refl _⟩
    · obtain ⟨_, ry | ⟨disagree, _⟩⟩ := (supported_value_iff y).mp ⟨right, r, QProb.equiv_refl _⟩
      · exact False.elim (different (QProb.equiv_trans (QProb.equiv_symm lx) ry))
      · exact ⟨root, disagree⟩
    · exact ⟨root, disagree⟩
  · rintro ⟨root, disagreement⟩
    obtain ⟨left, l, lower⟩ := (supported_value_iff (p := p) (rate := rate) QProb.zero).mpr
      ⟨root, Or.inl (QProb.equiv_refl _)⟩
    obtain ⟨right, r, upper⟩ := (supported_value_iff (p := p) (rate := rate) half).mpr
      ⟨root, Or.inr ⟨disagreement, QProb.equiv_refl _⟩⟩
    refine ⟨left, right, l, r, fun same => ?_⟩
    exact (by decide : ¬ QProb.zero.Equiv half)
      (QProb.equiv_trans (QProb.equiv_symm lower) (QProb.equiv_trans same upper))

end Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program
