import Thesis.CausalTransport.WholeHostDesign

/-!
# Interpret experiment-design certificates in the native host class

The design problem's four blocks contain all probabilities of the
declared readings, macro response cells, original response cells and
installation cells. In this interpretation a matching old margin is an
equality of entire laws. Conditioning the original ledger keeps exactly
the corresponding old-law fiber, including when checking safety.
-/

namespace Thesis.Causality.WholeHost.ObservationDesign

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse
open CoupledSerialHost ReplacementExperimentDesign CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse} (design : ObservationDesign install)
variable (protocol : Protocol fine coarse) (tolerance : QProb)
variable (tests : Tests I O V J U W E firstWorlds nextWorlds)

def NativeQualifies (reference : Distro base.Cell) (target : Distro (TaggedUnit coarse V)) : Prop :=
  let more := design.exactEvidence reference
  (∀ old, more.original.Fits old → Matches install protocol target old) ∧
    more.condition.Covers target ∧
    ∀ q : Distro install.Cell, more.condition.FixedFits target q →
      Safe tolerance tests (more.condition.replay (install.project q) target q)

private def jointVector (install : Installation base coarse) (q : Distro install.Cell) :
    Fin install.problem.cells.length → SignedRatio :=
  letI := install.cells.labels.decidableEq
  gridMasses q install.problem.cells install.problem.default

private theorem targetSame (a b : Distro (TaggedUnit coarse V)) :
    a.SameLaw b ↔ ∀ i, Equiv (candidateMasses install a i) (candidateMasses install b i) := by
  letI := install.port.alphabet.labels.decidableEq
  exact (candidateProblem install).sameLaw_iff_masses
    (fun cell => (mem_deduplicate _ _).mpr (install.port.alphabet.labels.enumeration_complete cell)) a b

private theorem targetFits (target : Distro (TaggedUnit coarse V)) :
    Satisfies (candidateProblem install).rows (candidateMasses install target) := by
  letI := install.port.alphabet.labels.decidableEq
  let problem := candidateProblem install
  exact (problem.rows_iff _).mpr (problem.vectorOfLaw target (grid_support install.port.alphabet [] target)
    (fun _ listed => False.elim (List.not_mem_nil listed)))

private theorem jointFits (q : Distro install.Cell) (fits : install.Fits q) :
    Satisfies install.problem.rows (jointVector install q) := by
  letI := install.cells.labels.decidableEq
  exact (install.problem.rows_iff _).mpr (install.problem.vectorOfLaw q
    (grid_support install.cells install.moments q) ((install.moments_iff _).mpr fits))

private theorem jointImageOld (q : Distro install.Cell) (i : Fin base.problem.cells.length) :
    Equiv (base.masses (install.project q) i)
      (dot _ ((design.linear protocol tolerance tests).oldMap i) (jointVector install q)) := by
  letI := base.cells.labels.decidableEq
  letI := install.cells.labels.decidableEq
  exact install.problem.imageMasses base.problem install.forget q (grid_support install.cells install.moments q) i

private theorem jointImageNew (q : Distro install.Cell) (i : Fin (candidateProblem install).cells.length) :
    Equiv (candidateMasses install (install.macroPrior q) i)
      (dot _ ((design.linear protocol tolerance tests).newMap i) (jointVector install q)) := by
  letI := install.port.alphabet.labels.decidableEq
  letI := install.cells.labels.decidableEq
  exact install.problem.imageMasses (candidateProblem install) install.macroUnit q (grid_support install.cells install.moments q) i

private theorem decodedMargins (old : Distro base.Cell) (target : Distro (TaggedUnit coarse V))
    (q : Fin install.problem.cells.length → SignedRatio) (fits : Satisfies install.problem.rows q)
    (left : (design.linear protocol tolerance tests).OldMargin (base.masses old) q)
    (right : (design.linear protocol tolerance tests).NewMargin (candidateMasses install target) q) :
    let law := (install.problem.decode q fits).distro
    (install.project law).SameLaw old ∧ (install.macroPrior law).SameLaw target := by
  letI := base.cells.labels.decidableEq
  letI := install.port.alphabet.labels.decidableEq
  refine ⟨(base.sameLaw_iff _ _).mpr (fun i => ?_), (targetSame (install := install) _ _).mpr (fun i => ?_)⟩
  · exact equiv_trans (install.problem.decodedImage base.problem install.forget q fits i) (equiv_symm (left i))
  · exact equiv_trans (install.problem.decodedImage (candidateProblem install) install.macroUnit q fits i)
      (equiv_symm (right i))

private theorem safetyEncoded (target : Distro (TaggedUnit coarse V)) (q : Distro install.Cell) :
    Satisfies (install.safetyRows tolerance tests) (jointVector install q) ↔
      Safe tolerance tests (install.replay (install.project q) target q) := by
  letI := install.cells.labels.decidableEq
  exact install.safetyRows_iff _ _ _ tolerance tests _ (fun test =>
    equiv_symm (gridMasses_integer_expectation q _ _ install.problem.distinct
      (grid_support install.cells install.moments q) (install.changeResponse test)))

private theorem safetyDecoded (target : Distro (TaggedUnit coarse V))
    (q : Fin install.problem.cells.length → SignedRatio) (fits : Satisfies install.problem.rows q) :
    let law := (install.problem.decode q fits).distro
    Satisfies (install.safetyRows tolerance tests) q ↔ Safe tolerance tests (install.replay (install.project law) target law) :=
  install.safetyRows_iff _ _ _ tolerance tests q (fun test =>
    equiv_symm (simplexGrid_integer_expectation _ _ q ((install.problem.rows_iff _).mp fits).1
      install.problem.nonempty (install.changeResponse test)))

private theorem retainedCongr {readCount targets originals joints : Nat}
    {problem : HostDesignProblem readCount targets originals joints}
    {target target' : Fin targets → SignedRatio} {old old' : Fin originals → SignedRatio}
    (left : ∀ i, Equiv (target i) (target' i)) (right : ∀ i, Equiv (old i) (old' i)) :
    problem.Retains target old → problem.Retains target' old' :=
  fun holds row listed => equiv_trans (equiv_symm (dot_congr _ _ _ _ left))
    (equiv_trans (holds row listed) (dot_congr _ _ _ _ right))

private theorem conditionedFits {reference old : Distro base.Cell} {target : Distro (TaggedUnit coarse V)}
    {q : Distro install.Cell} (fits : install.FixedFits target q)
    (projects : (install.project q).SameLaw old) (oldFits : (design.exactEvidence reference).original.Fits old) :
    (design.exactEvidence reference).condition.FixedFits target q := by
  let more := design.exactEvidence reference
  apply (more.installation_iff q target).mpr
  refine ⟨fits, fun row listed => (beforeFits_congr projects row).mpr ?_⟩
  exact ((more.original_iff old).mp oldFits).2 row listed

theorem native_iff (answer : design.Answer) (reference : Distro base.Cell)
    (reading : ∀ i, Equiv (answer i) (design.exactReading reference i))
    (target : Distro (TaggedUnit coarse V)) :
    (design.linear protocol tolerance tests).Serves answer (candidateMasses install target) ↔
      design.NativeQualifies protocol tolerance tests reference target := by
  let more := design.exactEvidence reference
  have seen := design.sees_exact protocol tolerance tests answer reference
  have decodedOld (p : Fin base.problem.cells.length → SignedRatio) (valid : Satisfies base.problem.rows p) := by
    letI := base.cells.labels.decidableEq
    exact base.problem.decodedMasses p valid
  constructor
  · intro ⟨_, robust⟩
    have atOld (old : Distro base.Cell) (fits : more.original.Fits old) := by
      have known := (seen old reading).mp fits
      exact robust _ known.1 known.2
    refine ⟨fun old fits => (design.retains_iff protocol tolerance tests target old).mp (atOld old fits).1, ?_, ?_⟩
    · intro old fits
      obtain ⟨vector, admitted, left, right⟩ := (atOld old fits).2.1
      let law := (install.problem.decode vector admitted).distro
      have margins := decodedMargins design protocol tolerance tests old target vector admitted left right
      have fixed : install.FixedFits target law :=
        ⟨(install.moments_iff law).mp (install.problem.decode vector admitted).moments, margins.2⟩
      exact ⟨law, design.conditionedFits fixed margins.1 fits, margins.1⟩
    · intro q fits
      have fixed := (more.installation_iff q target).mp fits
      have original : more.original.Fits (install.project q) := fits.1.1
      exact (safetyEncoded tolerance tests target q).mp ((atOld (install.project q) original).2.2 _
        (jointFits (install := install) q fixed.1.1) (jointImageOld design protocol tolerance tests q) (fun i =>
          equiv_trans (equiv_symm ((targetSame (install := install) _ _).mp fixed.1.2 i))
            (jointImageNew design protocol tolerance tests q i)))
  · intro ⟨agrees, covers, safe⟩
    refine ⟨targetFits target, fun p valid reads => ?_⟩
    let old := (base.problem.decode p valid).distro
    have pMass : ∀ i, Equiv (base.masses old i) (p i) := decodedOld p valid
    have admitted : more.original.Fits old := (seen old reading).mpr ⟨base.masses_fit old (base.decoded_fits p valid),
      fun i => equiv_trans (reads i) (equiv_symm (dot_congr _ _ _ _ pMass))⟩
    have retained := (design.retains_iff protocol tolerance tests target old).mpr (agrees old admitted)
    refine ⟨retainedCongr (fun _ => equiv_refl _) pMass retained, ?_, ?_⟩
    · obtain ⟨q, fits, keeps⟩ := covers old admitted
      have fixed := ((more.installation_iff q target).mp fits).1
      exact ⟨jointVector install q, jointFits (install := install) q fixed.1, fun i => equiv_trans (equiv_symm (pMass i))
        (equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp keeps i)) (jointImageOld design protocol tolerance tests q i)),
        fun i => equiv_trans (equiv_symm ((targetSame (install := install) _ _).mp fixed.2 i))
          (jointImageNew design protocol tolerance tests q i)⟩
    · intro q compatible left right
      let law := (install.problem.decode q compatible).distro
      have margins := decodedMargins design protocol tolerance tests old target q compatible
        (fun i => equiv_trans (pMass i) (left i)) right
      have fixed : install.FixedFits target law :=
        ⟨(install.moments_iff law).mp (install.problem.decode q compatible).moments, margins.2⟩
      exact (safetyDecoded tolerance tests target q compatible).mpr (safe law (design.conditionedFits fixed margins.1 admitted))

theorem exists_native_iff (answer : design.Answer) (reference : Distro base.Cell)
    (reading : ∀ i, Equiv (answer i) (design.exactReading reference i)) :
    (∃ point, (design.linear protocol tolerance tests).Serves answer point) ↔
      ∃ target, design.NativeQualifies protocol tolerance tests reference target := by
  constructor
  · intro ⟨point, works⟩
    letI := install.port.alphabet.labels.decidableEq
    let target := ((candidateProblem install).decode point works.1).distro
    have same := (candidateProblem install).decodedMasses point works.1
    refine ⟨target, (design.native_iff protocol tolerance tests answer reference reading target).mp ?_⟩
    refine ⟨targetFits target, fun old valid sees => ?_⟩
    obtain ⟨retained, ⟨q, fits, left, right⟩, safe⟩ := works.2 old valid sees
    exact ⟨retainedCongr (fun i => equiv_symm (same i)) (fun _ => equiv_refl _) retained,
      ⟨q, fits, left, fun i => equiv_trans (same i) (right i)⟩,
      fun q fits left right => safe q fits left (fun i => equiv_trans (equiv_symm (same i)) (right i))⟩
  · intro ⟨target, works⟩
    exact ⟨candidateMasses install target, (design.native_iff protocol tolerance tests answer reference reading target).mpr works⟩

/-- A passing design gives an executable rule on every attainable
exact reading. The rule invokes the existing whole-class synthesizer
with the exact measured ledger reconstructed from that reading. -/
def synthesizeAt (answer : design.Answer) (attained : design.Attainable protocol tolerance tests answer) :
    MacroCheck (design.exactEvidence (design.realizes protocol tolerance tests answer attained).val).condition
      protocol tolerance tests :=
  let old := (design.realizes protocol tolerance tests answer attained).val
  (design.exactEvidence old).condition.synthesize protocol tolerance tests

set_option maxHeartbeats 1400000 in
def chooseAt (uniform : design.Deciding protocol tolerance tests)
    (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (answer : design.Answer) (attained : design.Attainable protocol tolerance tests answer) :
    HostSafeMacro (design.exactEvidence (design.realizes protocol tolerance tests answer attained).val).condition
      protocol tolerance tests := by
  let old := design.realizes protocol tolerance tests answer attained
  let more := design.exactEvidence old.val
  have fits : more.original.Fits old.val := (design.exactEvidence_iff _ _).mpr ⟨old.property.1, fun _ => equiv_refl _⟩
  have existsMacro := (design.exists_native_iff protocol tolerance tests answer old.val old.property.2).mp (uniform answer attained)
  have comparisons (reference : Distro base.Cell) (referenceFits : more.original.Fits reference) :
      ∀ p : Distro base.Cell, more.original.Fits p → more.original.Agrees protocol reference p := by
    intro p admitted
    obtain ⟨target, works⟩ := existsMacro
    intro comparison listed event
    exact QProb.equiv_trans (QProb.equiv_symm (works.1 p admitted comparison listed event))
      (works.1 reference referenceFits comparison listed event)
  change HostSafeMacro more.condition protocol tolerance tests
  match more.condition.synthesize protocol tolerance tests with
  | .invalid bad => exact False.elim (bad valid)
  | .incompatiblePorts bad => exact False.elim (bad ports)
  | .inconsistent bad => exact False.elim (bad ⟨old.val, fits⟩)
  | .undetermined first second left right differs => exact False.elim (differs (comparisons first left second right))
  | .impossible retained bad =>
    exfalso
    obtain ⟨target, agrees, coverage, safety⟩ := existsMacro
    exact bad target ⟨agrees retained.reference retained.compatible, coverage, safety⟩
  | .synthesized found => exact found

variable {design protocol tolerance tests} in
theorem Obstruction.excludes_native
    (failure : Obstruction protocol tolerance tests design) :
    ∀ target, ¬ design.NativeQualifies protocol tolerance tests failure.population.val target := by
  intro target qualifies
  obtain ⟨point, serves⟩ := (design.exists_native_iff protocol tolerance tests failure.answer
    failure.population.val failure.population.property.2).mpr ⟨target, qualifies⟩
  exact failure.noMacro point serves

end Thesis.Causality.WholeHost.ObservationDesign
