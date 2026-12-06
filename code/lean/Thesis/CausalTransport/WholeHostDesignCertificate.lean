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

def NativeQualifiesOn (more : BeforeEvidence install) (target : Distro (TaggedUnit coarse V)) : Prop :=
  (∀ old, more.original.Fits old → Matches install protocol target old) ∧
    more.condition.Covers target ∧
    ∀ q : Distro install.Cell, more.condition.FixedFits target q →
      Safe tolerance tests (more.condition.replay (install.project q) target q)

def NativeQualifies (reference : Distro base.Cell) (target : Distro (TaggedUnit coarse V)) : Prop :=
  NativeQualifiesOn protocol tolerance tests (design.exactEvidence reference) target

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

/-- Native interpretation of any class of old vectors stable under
equivalent rational presentations. Coverage and safety use the full
native margin, even if the predicate observes only a few coordinates. -/
def ServesClass (observes : Distro base.Cell → Prop) (target : Distro (TaggedUnit coarse V)) : Prop :=
  ∀ old : Distro base.Cell, base.Fits old → observes old →
    Matches install protocol target old ∧
      (∃ q, install.FixedFits target q ∧ (install.project q).SameLaw old) ∧
      ∀ q, install.FixedFits target q → (install.project q).SameLaw old →
        Safe tolerance tests (install.replay (install.project q) target q)

theorem servesClass_iff (observes : (Fin base.problem.cells.length → SignedRatio) → Prop)
    (transport : ∀ p p', (∀ i, Equiv (p i) (p' i)) → observes p → observes p')
    (target : Distro (TaggedUnit coarse V)) :
    (design.linear protocol tolerance tests).ServesOn observes (candidateMasses install target) ↔
      ServesClass (install := install) protocol tolerance tests (fun old => observes (base.masses old)) target := by
  have decodedOld (p : Fin base.problem.cells.length → SignedRatio) (valid : Satisfies base.problem.rows p) := by
    letI := base.cells.labels.decidableEq
    exact base.problem.decodedMasses p valid
  constructor
  · intro ⟨_, robust⟩ old fits sees
    obtain ⟨retained, ⟨vector, admitted, left, right⟩, safe⟩ := robust _ (base.masses_fit old fits) sees
    let law := (install.problem.decode vector admitted).distro
    have margins := decodedMargins design protocol tolerance tests old target vector admitted left right
    refine ⟨(design.retains_iff protocol tolerance tests target old).mp retained,
      ⟨law, ⟨(install.moments_iff law).mp (install.problem.decode vector admitted).moments, margins.2⟩, margins.1⟩, ?_⟩
    intro q fixed keeps
    exact (safetyEncoded tolerance tests target q).mp (safe _
      (jointFits (install := install) q fixed.1)
      (fun i => equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp keeps i))
        (jointImageOld design protocol tolerance tests q i))
      (fun i => equiv_trans (equiv_symm ((targetSame (install := install) _ _).mp fixed.2 i))
        (jointImageNew design protocol tolerance tests q i)))
  · intro all
    refine ⟨targetFits target, fun p valid reads => ?_⟩
    let old := (base.problem.decode p valid).distro
    have pMass : ∀ i, Equiv (base.masses old i) (p i) := decodedOld p valid
    obtain ⟨agrees, covers, safe⟩ := all old (base.decoded_fits p valid)
      (transport p _ (fun i => equiv_symm (pMass i)) reads)
    have retained := (design.retains_iff protocol tolerance tests target old).mpr agrees
    refine ⟨retainedCongr (fun _ => equiv_refl _) pMass retained, ?_, ?_⟩
    · obtain ⟨q, fits, keeps⟩ := covers
      exact ⟨jointVector install q, jointFits (install := install) q fits.1, fun i => equiv_trans (equiv_symm (pMass i))
        (equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp keeps i)) (jointImageOld design protocol tolerance tests q i)),
        fun i => equiv_trans (equiv_symm ((targetSame (install := install) _ _).mp fits.2 i))
          (jointImageNew design protocol tolerance tests q i)⟩
    · intro q compatible left right
      let law := (install.problem.decode q compatible).distro
      have margins := decodedMargins design protocol tolerance tests old target q compatible
        (fun i => equiv_trans (pMass i) (left i)) right
      have fixed : install.FixedFits target law :=
        ⟨(install.moments_iff law).mp (install.problem.decode q compatible).moments, margins.2⟩
      exact (safetyDecoded tolerance tests target q compatible).mpr (safe law fixed margins.1)

private theorem conditionedFits {more : BeforeEvidence install} {old : Distro base.Cell} {target : Distro (TaggedUnit coarse V)}
    {q : Distro install.Cell} (fits : install.FixedFits target q)
    (projects : (install.project q).SameLaw old) (oldFits : more.original.Fits old) :
    more.condition.FixedFits target q := by
  apply (more.installation_iff q target).mpr
  refine ⟨fits, fun row listed => (beforeFits_congr projects row).mpr ?_⟩
  exact ((more.original_iff old).mp oldFits).2 row listed

theorem nativeOn_iff (more : BeforeEvidence install) (observes : (Fin base.problem.cells.length → SignedRatio) → Prop)
    (seen : ∀ old, more.original.Fits old ↔ Satisfies base.problem.rows (base.masses old) ∧ observes (base.masses old))
    (transport : ∀ p p', (∀ i, Equiv (p i) (p' i)) → observes p → observes p')
    (target : Distro (TaggedUnit coarse V)) :
    (design.linear protocol tolerance tests).ServesOn observes (candidateMasses install target) ↔
      NativeQualifiesOn protocol tolerance tests more target := by
  refine (design.servesClass_iff protocol tolerance tests observes transport target).trans ?_
  constructor
  · intro native
    have atOld (old : Distro base.Cell) (fits : more.original.Fits old) :=
      native old ((more.original_iff old).mp fits).1 ((seen old).mp fits).2
    refine ⟨fun old fits => (atOld old fits).1, ?_, ?_⟩
    · intro old fits
      obtain ⟨q, admitted, keeps⟩ := (atOld old fits).2.1
      exact ⟨q, conditionedFits admitted keeps fits, keeps⟩
    · intro q fits
      have fixed := ((more.installation_iff q target).mp fits).1
      have old : more.original.Fits (install.project q) := fits.1.1
      exact (atOld (install.project q) old).2.2 q fixed (fun _ => QProb.equiv_refl _)
  · intro ⟨agrees, covers, safe⟩ old baseline reads
    have admitted := (seen old).mpr ⟨base.masses_fit old baseline, reads⟩
    obtain ⟨q, fits, keeps⟩ := covers old admitted
    exact ⟨agrees old admitted, ⟨q, ((more.installation_iff q target).mp fits).1, keeps⟩,
      fun law fixed same => safe law (conditionedFits fixed same admitted)⟩

private def decodeServing (observes : (Fin base.problem.cells.length → SignedRatio) → Prop)
    (point : Fin (candidateProblem install).cells.length → SignedRatio)
    (works : (design.linear protocol tolerance tests).ServesOn observes point) :
    {target : Distro (TaggedUnit coarse V) //
      (design.linear protocol tolerance tests).ServesOn observes (candidateMasses install target)} := by
  letI := install.port.alphabet.labels.decidableEq
  let target := ((candidateProblem install).decode point works.1).distro
  have same := (candidateProblem install).decodedMasses point works.1
  refine ⟨target, targetFits target, fun old valid sees => ?_⟩
  obtain ⟨retained, ⟨q, fits, left, right⟩, safe⟩ := works.2 old valid sees
  exact ⟨retainedCongr (fun i => equiv_symm (same i)) (fun _ => equiv_refl _) retained,
    ⟨q, fits, left, fun i => equiv_trans (same i) (right i)⟩,
    fun q fits left right => safe q fits left (fun i => equiv_trans (equiv_symm (same i)) (right i))⟩

theorem exists_nativeOn_iff (more : BeforeEvidence install) (observes : (Fin base.problem.cells.length → SignedRatio) → Prop)
    (seen : ∀ old, more.original.Fits old ↔ Satisfies base.problem.rows (base.masses old) ∧ observes (base.masses old))
    (transport : ∀ p p', (∀ i, Equiv (p i) (p' i)) → observes p → observes p') :
    (∃ point, (design.linear protocol tolerance tests).ServesOn observes point) ↔
      ∃ target, NativeQualifiesOn protocol tolerance tests more target := by
  constructor
  · intro ⟨point, works⟩
    let serving := design.decodeServing protocol tolerance tests observes point works
    exact ⟨serving.val, (design.nativeOn_iff protocol tolerance tests more observes seen transport _).mp serving.property⟩
  · intro ⟨target, works⟩
    exact ⟨candidateMasses install target, (design.nativeOn_iff protocol tolerance tests more observes seen transport target).mpr works⟩

theorem exists_servesClass_iff (observes : (Fin base.problem.cells.length → SignedRatio) → Prop)
    (transport : ∀ p p', (∀ i, Equiv (p i) (p' i)) → observes p → observes p') :
    (∃ point, (design.linear protocol tolerance tests).ServesOn observes point) ↔
      ∃ target, ServesClass (install := install) protocol tolerance tests (fun old => observes (base.masses old)) target := by
  have encodes (target : Distro (TaggedUnit coarse V)) :=
    design.servesClass_iff protocol tolerance tests observes transport target
  constructor
  · intro ⟨point, works⟩
    let serving := design.decodeServing protocol tolerance tests observes point works
    exact ⟨serving.val, (encodes serving.val).mp serving.property⟩
  · intro ⟨target, works⟩
    exact ⟨candidateMasses install target, (encodes target).mpr works⟩

theorem native_iff (answer : design.Answer) (reference : Distro base.Cell)
    (reading : ∀ i, Equiv (answer i) (design.exactReading reference i))
    (target : Distro (TaggedUnit coarse V)) :
    (design.linear protocol tolerance tests).Serves answer (candidateMasses install target) ↔
      design.NativeQualifies protocol tolerance tests reference target :=
  design.nativeOn_iff protocol tolerance tests (design.exactEvidence reference) _
    (fun old => design.sees_exact protocol tolerance tests answer reference old reading)
    (fun _ _ same sees i => equiv_trans (sees i) (dot_congr _ _ _ _ same)) target

theorem exists_native_iff (answer : design.Answer) (reference : Distro base.Cell)
    (reading : ∀ i, Equiv (answer i) (design.exactReading reference i)) :
    (∃ point, (design.linear protocol tolerance tests).Serves answer point) ↔
      ∃ target, design.NativeQualifies protocol tolerance tests reference target :=
  design.exists_nativeOn_iff protocol tolerance tests (design.exactEvidence reference) _
    (fun old => design.sees_exact protocol tolerance tests answer reference old reading)
    (fun _ _ same sees i => equiv_trans (sees i) (dot_congr _ _ _ _ same))

/-- A passing design gives an executable rule on every attainable
exact reading. The rule invokes the existing whole-class synthesizer
with the exact measured ledger reconstructed from that reading. -/
def synthesizeAt (answer : design.Answer) (attained : design.Attainable protocol tolerance tests answer) :
    MacroCheck (design.exactEvidence (design.realizes protocol tolerance tests answer attained).val).condition
      protocol tolerance tests :=
  let old := (design.realizes protocol tolerance tests answer attained).val
  (design.exactEvidence old).condition.synthesize protocol tolerance tests

structure SuccessfulSynthesis (more : BeforeEvidence install) where
  found : HostSafeMacro more.condition protocol tolerance tests
  output : more.condition.synthesize protocol tolerance tests = .synthesized found

set_option maxHeartbeats 1400000 in
def chooseOn (more : BeforeEvidence install)
    (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (compatible : ∃ old, more.original.Fits old)
    (existsMacro : ∃ target, NativeQualifiesOn protocol tolerance tests more target) :
    SuccessfulSynthesis protocol tolerance tests more := by
  have comparisons (reference : Distro base.Cell) (referenceFits : more.original.Fits reference) :
      ∀ p : Distro base.Cell, more.original.Fits p → more.original.Agrees protocol reference p := by
    intro p admitted
    obtain ⟨target, works⟩ := existsMacro
    intro comparison listed event
    exact QProb.equiv_trans (QProb.equiv_symm (works.1 p admitted comparison listed event))
      (works.1 reference referenceFits comparison listed event)
  match result : more.condition.synthesize protocol tolerance tests with
  | .invalid bad => exact False.elim (bad valid)
  | .incompatiblePorts bad => exact False.elim (bad ports)
  | .inconsistent bad => exact False.elim (bad compatible)
  | .undetermined first second left right differs => exact False.elim (differs (comparisons first left second right))
  | .impossible retained bad =>
    exfalso
    obtain ⟨target, agrees, coverage, safety⟩ := existsMacro
    exact bad target ⟨agrees retained.reference retained.compatible, coverage, safety⟩
  | .synthesized found => exact ⟨found, result⟩

def chooseAt (uniform : design.Deciding protocol tolerance tests)
    (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (answer : design.Answer) (attained : design.Attainable protocol tolerance tests answer) :
    HostSafeMacro (design.exactEvidence (design.realizes protocol tolerance tests answer attained).val).condition
      protocol tolerance tests := by
  let old := design.realizes protocol tolerance tests answer attained
  let more := design.exactEvidence old.val
  have fits : more.original.Fits old.val := (design.exactEvidence_iff _ _).mpr ⟨old.property.1, fun _ => equiv_refl _⟩
  have existsMacro := (design.exists_native_iff protocol tolerance tests answer old.val old.property.2).mp (uniform answer attained)
  exact (chooseOn protocol tolerance tests more valid ports ⟨old.val, fits⟩ existsMacro).found

variable {design protocol tolerance tests} in
theorem Obstruction.excludes_native
    (failure : Obstruction protocol tolerance tests design) :
    ∀ target, ¬ design.NativeQualifies protocol tolerance tests failure.population.val target := by
  intro target qualifies
  obtain ⟨point, serves⟩ := (design.exists_native_iff protocol tolerance tests failure.answer
    failure.population.val failure.population.property.2).mpr ⟨target, qualifies⟩
  exact failure.noMacro point serves

end Thesis.Causality.WholeHost.ObservationDesign
