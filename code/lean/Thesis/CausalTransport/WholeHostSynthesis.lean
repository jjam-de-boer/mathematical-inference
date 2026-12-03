import Thesis.CausalTransport.WholeHostFixedMacro
import Thesis.CausalTransport.WholeHostRetained
import Thesis.Probability.Distros.RationalParametricSafety

/-!
# Synthesize a single executable macro for a fine ledger

The unknown is the joint law of a macro response table and its exposed
tag. The original host grid and both projection maps are shared with the
fixed-macro checker. These translations are exact in both directions:
arbitrary grid witnesses replay as native hosts, and every native law
within the declared contract supplies its full vector of singleton masses.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse
open CoupledSerialHost ReplacementExperimentDesign CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {protocol : Protocol fine coarse}
variable (install : Installation base coarse) (retained : Retained base protocol)

def Installation.contract (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    ParametricInstallation base.problem.cells.length (retained.macroProblem install.port).cells.length
      install.problem.cells.length :=
  letI := base.cells.labels.decidableEq
  letI := install.port.alphabet.labels.decidableEq
  ⟨base.problem.rows, (retained.macroProblem install.port).rows, install.problem.rows,
    install.problem.massMap base.problem install.forget,
    install.problem.massMap (retained.macroProblem install.port) install.macroUnit,
    install.safetyRows tolerance tests⟩

private def coarseMasses (law : Distro (TaggedUnit coarse V)) :
    Fin (retained.macroProblem install.port).cells.length → SignedRatio :=
  letI := install.port.alphabet.labels.decidableEq
  gridMasses law (retained.macroProblem install.port).cells (retained.macroProblem install.port).default

private theorem coarseSame (left right : Distro (TaggedUnit coarse V)) :
    left.SameLaw right ↔ ∀ i, Equiv (coarseMasses install retained left i) (coarseMasses install retained right i) := by
  letI := install.port.alphabet.labels.decidableEq
  exact (retained.macroProblem install.port).sameLaw_iff_masses
    (fun cell => (mem_deduplicate _ _).mpr (install.port.alphabet.labels.enumeration_complete cell)) left right

private theorem coarseMasses_fit (law : Distro (TaggedUnit coarse V))
    (fits : retained.MacroFits (install.macroModel law)) :
    Satisfies (retained.macroProblem install.port).rows (coarseMasses install retained law) := by
  letI := install.port.alphabet.labels.decidableEq
  let problem := retained.macroProblem install.port
  exact (problem.rows_iff _).mpr (problem.vectorOfLaw law
    (grid_support install.port.alphabet problem.intervals law) ((retained.macroMoments_iff _ _).mpr fits))

private def jointMasses (law : Distro install.Cell) : Fin install.problem.cells.length → SignedRatio :=
  letI := install.cells.labels.decidableEq
  gridMasses law install.problem.cells install.problem.default

private theorem jointMasses_fit (law : Distro install.Cell) (fits : install.Fits law) :
    Satisfies install.problem.rows (jointMasses install law) := by
  letI := install.cells.labels.decidableEq
  exact (install.problem.rows_iff _).mpr (install.problem.vectorOfLaw law
    (grid_support install.cells install.moments law) ((install.moments_iff _).mpr fits))

variable (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)

private theorem image_old (law : Distro install.Cell) (i : Fin base.problem.cells.length) :
    Equiv (base.masses (install.project law) i)
      (dot _ ((install.contract retained tolerance tests).oldMap i) (jointMasses install law)) := by
  letI := base.cells.labels.decidableEq
  letI := install.cells.labels.decidableEq
  exact install.problem.imageMasses base.problem install.forget law (grid_support install.cells install.moments law) i

private theorem image_new (law : Distro install.Cell) (i : Fin (retained.macroProblem install.port).cells.length) :
    Equiv (coarseMasses install retained (install.macroPrior law) i)
      (dot _ ((install.contract retained tolerance tests).newMap i) (jointMasses install law)) := by
  letI := install.port.alphabet.labels.decidableEq
  letI := install.cells.labels.decidableEq
  exact install.problem.imageMasses (retained.macroProblem install.port) install.macroUnit law
    (grid_support install.cells install.moments law) i

private theorem decoded_old (vector : Fin install.problem.cells.length → SignedRatio)
    (valid : Satisfies install.problem.rows vector) (i : Fin base.problem.cells.length) :
    Equiv (base.masses (install.project (install.problem.decode vector valid).distro) i)
      (dot _ ((install.contract retained tolerance tests).oldMap i) vector) := by
  letI := base.cells.labels.decidableEq
  exact install.problem.decodedImage base.problem install.forget vector valid i

private theorem decoded_new (vector : Fin install.problem.cells.length → SignedRatio)
    (valid : Satisfies install.problem.rows vector) (i : Fin (retained.macroProblem install.port).cells.length) :
    Equiv (coarseMasses install retained (install.macroPrior (install.problem.decode vector valid).distro) i)
      (dot _ ((install.contract retained tolerance tests).newMap i) vector) := by
  letI := install.port.alphabet.labels.decidableEq
  exact install.problem.decodedImage (retained.macroProblem install.port) install.macroUnit vector valid i

def Installation.Qualifies (target : Distro (TaggedUnit coarse V)) : Prop :=
  retained.MacroFits (install.macroModel target) ∧ install.Covers target ∧
    ∀ law : Distro install.Cell, install.FixedFits target law →
      Safe tolerance tests (install.replay (install.project law) target law)

private theorem qualify_encoded (target : Distro (TaggedUnit coarse V))
    (qualifies : install.Qualifies retained tolerance tests target) :
    (install.contract retained tolerance tests).Qualified (coarseMasses install retained target) := by
  refine ⟨coarseMasses_fit install retained target qualifies.1, ?_, ?_⟩
  · intro original valid
    letI := base.cells.labels.decidableEq
    let old := (base.problem.decode original valid).distro
    obtain ⟨law, fits, keeps⟩ := qualifies.2.1 old (base.decoded_fits original valid)
    refine ⟨jointMasses install law, jointMasses_fit install law fits.1, ?_, ?_⟩
    · intro i
      exact equiv_trans (equiv_symm (base.problem.decodedMasses original valid i))
        (equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp keeps i)) (image_old install retained tolerance tests law i))
    · intro i
      exact equiv_trans (equiv_symm ((coarseSame install retained _ _).mp fits.2 i))
        (image_new install retained tolerance tests law i)
  · intro vector valid margin
    let law := (install.problem.decode vector valid).distro
    have fits : install.FixedFits target law := ⟨(install.moments_iff law).mp (install.problem.decode vector valid).moments,
      (coarseSame install retained _ _).mpr (fun i =>
        equiv_trans (decoded_new install retained tolerance tests vector valid i) (equiv_symm (margin i)))⟩
    exact (install.safetyRows_iff (install.project law) target law tolerance tests vector (fun test =>
      equiv_symm (simplexGrid_integer_expectation _ _ vector ((install.problem.rows_iff vector).mp valid).1
        install.problem.nonempty (install.changeResponse test)))).mpr (qualifies.2.2 law fits)

/-- Port settings must be in the actual comparison relation. Readouts
commute with aggregation for every fine assignment, including zeros. -/
def Installation.PortsAgree (protocol : Protocol fine coarse) : Prop :=
  (∀ input ∈ base.face.first.settings.labels.enumeration,
    protocol.omega (base.upstream.setting input) = some (install.port.setting input)) ∧
  ∀ state ∈ fine.assignmentEnumeration,
    base.upstream.readout state = install.port.readout (protocol.aggregation.assignmentMap state)

private instance (protocol : Protocol fine coarse) : Decidable (install.PortsAgree protocol) := by
  letI := interventionDecidableEq coarse
  letI := base.face.first.outputs.labels.decidableEq
  unfold Installation.PortsAgree
  infer_instance

structure HostSafeMacro (install : Installation base coarse) (protocol : Protocol fine coarse)
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  valid : protocol.Valid
  ports : install.PortsAgree protocol
  retained : Retained base protocol
  law : Distro (TaggedUnit coarse V)
  agrees : retained.MacroFits (install.macroModel law)
  certificate : FixedCertificate install law tolerance tests

variable {install tolerance tests} in
/-- One target distribution underlies the returned SCM for all lifts. -/
def HostSafeMacro.model (result : HostSafeMacro install protocol tolerance tests) : ExactModel coarse :=
  install.macroModel result.law

variable {install tolerance tests} in
/-- The retained-law guarantee applies to the actual macro and to every
compatible native fine model and host on the connected setting. -/
theorem HostSafeMacro.settingLaw (result : HostSafeMacro install protocol tolerance tests)
    {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup) (fineFits : base.FineFits source)
    (hostFits : (base.nativeLedger source signal).Fits host) (input : I) (event : Event coarse.Assignment) :
    QProb.Equiv ((result.model).interventionalValue (install.port.setting input).value event)
      (source.interventionalValue (base.upstream.setting input).value (event ∘ protocol.aggregation.assignmentMap)) := by
  have pair := (protocol.comparison_iff (base.upstream.setting input) (install.port.setting input)).mpr
    (result.ports.1 input (base.face.first.settings.labels.enumeration_complete input))
  have agrees := result.retained.entailed (base.push host) (base.push_fits host fineFits hostFits) _ pair event
  have old := (((base.nativeLedger source signal).exactPart.fits_iff_reads host).mp hostFits.1).2.1
  exact QProb.equiv_trans (result.agrees _ pair event) (QProb.equiv_trans (QProb.equiv_symm agrees)
    (QProb.equiv_trans ((base.push host).map_probVal (base.coarseRead protocol (base.upstream.setting input)) event)
      (base.fineEvent host old (base.upstream.setting input) (event ∘ protocol.aggregation.assignmentMap))))

variable {install tolerance tests} in
/-- Materialize a native installed population at the supplied original
law, with the original joint law preserved after canonical encoding. -/
def HostSafeMacro.liftNative (result : HostSafeMacro install protocol tolerance tests)
    (old : Distro base.Cell) (fits : base.Fits old) :
    {host : Host (install.native old result.law).setup //
      (install.nativeLedger old result.law).Fits host ∧
        (base.push ((install.native old result.law).project host)).SameLaw old ∧ Safe tolerance tests host} :=
  let lifted := result.certificate.lift old fits
  ⟨install.replay old result.law lifted.val,
    install.replay_fits old result.law lifted.val lifted.property.1 lifted.property.2,
    (install.replay_project old result.law lifted.val).trans lifted.property.2,
    result.certificate.safe_replay old lifted.val lifted.property.1⟩

set_option maxHeartbeats 1200000 in
private def certified (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (target : Fin (retained.macroProblem install.port).cells.length → SignedRatio)
    (qualified : (install.contract retained tolerance tests).Qualified target) :
    HostSafeMacro install protocol tolerance tests := by
  letI := install.port.alphabet.labels.decidableEq
  letI := install.cells.labels.decidableEq
  let problem := retained.macroProblem install.port
  let contract := install.contract retained tolerance tests
  let coarseLaw := (problem.decode target qualified.1).distro
  have recover (i : Fin problem.cells.length) : Equiv (coarseMasses install retained coarseLaw i) (target i) :=
    problem.decodedMasses target qualified.1 i
  let lift (old : Distro base.Cell) (fits : base.Fits old) :
      {law : Distro install.Cell // install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old} := by
    let original := base.masses old
    let lifted := contract.lift original target (qualified.2.1 _ (base.masses_fit old fits))
    let law := (install.problem.decode lifted.val lifted.property.1).distro
    refine ⟨law, ⟨(install.moments_iff law).mp (install.problem.decode lifted.val lifted.property.1).moments, ?_⟩, ?_⟩
    · apply (coarseSame install retained _ _).mpr
      intro i
      exact equiv_trans (decoded_new install retained tolerance tests lifted.val lifted.property.1 i)
        (equiv_symm (equiv_trans (recover i) (lifted.property.2.2 i)))
    · apply (base.sameLaw_iff _ _).mpr
      intro i
      exact equiv_trans (decoded_old install retained tolerance tests lifted.val lifted.property.1 i)
        (equiv_symm (lifted.property.2.1 i))
  refine ⟨valid, ports, retained, coarseLaw, (retained.macroMoments_iff _ _).mp
    (problem.decode target qualified.1).moments, ⟨retained.reference, retained.compatible, lift, ?_⟩⟩
  intro law fits
  apply (install.safetyRows_iff (install.project law) coarseLaw law tolerance tests (jointMasses install law)
    (fun test => equiv_symm (gridMasses_integer_expectation law _ _ install.problem.distinct
      (grid_support install.cells install.moments law) (install.changeResponse test)))).mp
  apply qualified.2.2 _ (jointMasses_fit install law fits.1)
  intro i
  exact equiv_trans (equiv_symm (recover i)) (equiv_trans
    (equiv_symm ((coarseSame install retained _ _).mp fits.2 i)) (image_new install retained tolerance tests law i))

inductive MacroCheck (install : Installation base coarse) (protocol : Protocol fine coarse)
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  | invalid (proof : ¬ protocol.Valid)
  | incompatiblePorts (proof : ¬ install.PortsAgree protocol)
  | inconsistent (proof : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | undetermined (left right : Distro base.Cell) (leftFits : base.Fits left) (rightFits : base.Fits right)
      (different : ¬ base.Agrees protocol left right)
  | impossible (retained : Retained base protocol)
      (proof : ∀ law : Distro (TaggedUnit coarse V), ¬ install.Qualifies retained tolerance tests law)
  | synthesized (target : HostSafeMacro install protocol tolerance tests)

/-- Exact response-class synthesis. Every missing required retained law
is reported before searching for a common installation. -/
def Installation.synthesize (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) : MacroCheck install protocol tolerance tests :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then
      match base.checkRetained protocol with
      | .inconsistent proof => .inconsistent proof
      | .undetermined left right leftFits rightFits different => .undetermined left right leftFits rightFits different
      | .entailed retained =>
        match (install.contract retained tolerance tests).synthesize with
        | .inconsistent excludes => .inconsistent (fun ⟨law, fits⟩ => excludes _ (base.masses_fit law fits))
        | .impossible excludes => .impossible retained (fun law qualifies =>
            excludes _ (qualify_encoded install retained tolerance tests law qualifies))
        | .realized target qualified => .synthesized (certified install retained tolerance tests valid ports target qualified)
    else .incompatiblePorts ports
  else .invalid valid

end Thesis.Causality.WholeHost
