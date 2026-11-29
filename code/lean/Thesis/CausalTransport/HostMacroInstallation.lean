import Thesis.CausalTransport.CoupledReplacementBounds
import Thesis.Probability.Distros.LawEquivalence

/-!
# Installing a macro without changing the original host class

Before-only experiments and the original mechanisms are declared once.
An installation supplies a real macro SCM, a finite link to its latent
units and any extra restrictions on the joint execution. The baseline
host is the same two-stage setup with its original component unchanged.

Coverage concerns entire original joint response laws. In particular,
a feasible installation may fail coverage even when it has an admissible
joint population and preserves risks on that narrower population class.
-/

namespace Thesis.Causality.HostMacroInstallation

open Probability Probability.Distros FeedForwardSCM PartialAccessSCM CoupledSerialHost

variable {I O V J P W E : Type} {firstWorlds nextWorlds : Nat}

private def beforeExperiment : Experiment T → Experiment (Phase × T)
  | .single test => .single (.before, test)
  | .paired first second => .paired (.before, first) (.before, second)

private def beforeEntry (entry : Entry T) : Entry (Phase × T) where
  id := entry.id
  experiment := beforeExperiment entry.experiment
  law := by
    cases entry with
    | mk _ experiment law => cases experiment <;> exact law

/-- The before-only entry type prevents a candidate-dependent after run
from being interpreted as part of the common original evidence. -/
structure Baseline (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) where
  face : SerialInterface I O V J P W E
  original : Component I O V
  downstream : Component J P W
  originalUnits : Alphabet original.UnitState
  downstreamUnits : Alphabet downstream.UnitState
  outsideDefault : E
  evidence : List (Entry (Test I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (evidence.map Entry.id).Nodup

def Baseline.setup (base : Baseline I O V J P W E firstWorlds nextWorlds) : Setup I O V J P W E where
  face := base.face
  original := base.original
  replacement := base.original
  downstream := base.downstream
  Link := base.original.UnitState
  links := base.originalUnits
  originalUnit := id
  replacementUnit := id
  originalUnits := base.originalUnits.labels
  replacementUnits := base.originalUnits.labels
  downstreamUnits := base.downstreamUnits
  outsideDefault := base.outsideDefault

def Baseline.ledger (base : Baseline I O V J P W E firstWorlds nextWorlds) :
    Ledger base.setup firstWorlds nextWorlds :=
  ⟨base.evidence.map beforeEntry, by rw [List.map_map]; exact base.uniqueIds⟩

/-- The new component's unit law and responses come from the supplied
macro itself. Only its registered setting and visible readouts enter the
host interface. Extra constraints may restrict the joint installation. -/
structure Installation (base : Baseline I O V J P W E firstWorlds nextWorlds)
    (coarse : ObservedSignature.{0}) where
  model : ExactModel coarse
  signal : model.latent.Assignment → V
  setting : I → HardIntervention coarse
  readout : coarse.Assignment → O
  Link : Type
  links : Alphabet Link
  oldUnit : Link → base.original.UnitState
  newUnit : Link → model.latent.Assignment
  constraints : List (Entry (Run I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (base.evidence.map Entry.id ++ constraints.map Entry.id).Nodup

variable {base : Baseline I O V J P W E firstWorlds nextWorlds}
variable {coarse : ObservedSignature.{0}}

def Installation.setup (install : Installation base coarse) : Setup I O V J P W E where
  face := base.face
  original := base.original
  replacement := Component.ofModel install.model install.signal install.setting install.readout
  downstream := base.downstream
  Link := install.Link
  links := install.links
  originalUnit := install.oldUnit
  replacementUnit := install.newUnit
  originalUnits := base.originalUnits.labels
  replacementUnits := FiniteProduct.finiteWitness install.model.latent.count install.model.latent.Value
    install.model.latent.valueEnumeration install.model.latent.value_complete
    install.model.latent.valueDecidableEq
  downstreamUnits := base.downstreamUnits
  outsideDefault := base.outsideDefault

def Installation.ledger (install : Installation base coarse) :
    Ledger install.setup firstWorlds nextWorlds :=
  ⟨base.evidence.map beforeEntry ++ install.constraints, by
    rw [List.map_append, List.map_map]
    exact install.uniqueIds⟩

/-- Forget the new unit while retaining the complete original joint
environment, upstream and downstream response data. -/
def Installation.project (install : Installation base coarse) (host : Host install.setup) :
    Host base.setup :=
  ⟨host.UnitState, host.law, fun unit =>
    let cell := host.response unit
    (cell.1, install.oldUnit cell.2.1, cell.2.2)⟩

private theorem Installation.before_read (install : Installation base coarse)
    (host : Host install.setup) (entry : Entry (Test I O V J P W E firstWorlds nextWorlds)) :
    (beforeEntry entry).experiment.read (install.project host).unitVerdict =
      (beforeEntry entry).experiment.read host.unitVerdict := by
  funext unit
  refine ((install.project host).read_eq_response (beforeEntry entry).experiment unit).trans ?_
  refine Eq.trans ?_ (host.read_eq_response (beforeEntry entry).experiment unit).symm
  cases entry with
  | mk _ experiment law => cases experiment <;> rfl

/-- Every installed population projects to a compatible baseline. -/
theorem Installation.project_fits (install : Installation base coarse) (host : Host install.setup)
    (fits : install.ledger.Fits host) : base.ledger.Fits (install.project host) := by
  obtain ⟨outside, upstream, _, downstream, experiments⟩ :=
    (install.ledger.fits_iff_reads host).mp fits
  apply (base.ledger.fits_iff_reads (install.project host)).mpr
  refine ⟨outside, upstream, upstream, downstream, ?_⟩
  intro entry listed
  change entry ∈ base.evidence.map beforeEntry at listed
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp listed
  have installed : beforeEntry row ∈ install.ledger.entries :=
    List.mem_append_left _ (List.mem_map_of_mem member)
  have observed := experiments (beforeEntry row) installed
  intro event
  have same := install.before_read host row
  rw [same]
  exact observed event

/-- Each compatible baseline law must still be available after
installation. Equality is of all events on the original joint data,
so changing the coupling while preserving individual marginals fails. -/
def Installation.Covers (install : Installation base coarse) : Prop :=
  ∀ original : Host base.setup, base.ledger.Fits original →
    ∃ joint : Host install.setup, install.ledger.Fits joint ∧
      (install.project joint).responseLaw.SameLaw original.responseLaw

/-- An explicit section of the old-unit projection suffices when its
new-unit marginal is the macro law and there are no extra restrictions.
Lift each original atom through that section and leave the environment
and downstream occurrence intact. -/
theorem Installation.covers_of_section (install : Installation base coarse)
    (chooseLink : base.original.UnitState → install.Link)
    (keepsOld : ∀ old, install.oldUnit (chooseLink old) = old)
    (keepsNewLaw : (base.original.law.map (install.newUnit ∘ chooseLink)).SameLaw ⟨install.model.prior⟩)
    (extra : install.constraints = []) : install.Covers := by
  intro original fits
  let joint : Host install.setup :=
    ⟨original.UnitState, original.law, fun unit =>
      let cell := original.response unit
      (cell.1, chooseLink cell.2.1, cell.2.2)⟩
  have projects : install.project joint = original := by
    obtain ⟨unit, law, response⟩ := original
    change Host.mk unit law
      (fun u => ((response u).1, install.oldUnit (chooseLink (response u).2.1), (response u).2.2)) =
      Host.mk unit law response
    congr
    funext u
    rw [keepsOld]
  obtain ⟨outside, upstream, _, downstream, _⟩ := (base.ledger.fits_iff_reads original).mp fits
  have jointFits : install.ledger.Fits joint := by
    apply (install.ledger.fits_iff_reads joint).mpr
    refine ⟨outside, ?_, ?_, downstream, ?_⟩
    · intro event
      change QProb.Equiv
        (original.law.record.probVal (fun u => event (install.oldUnit (chooseLink (original.response u).2.1))))
        (base.original.law.record.probVal event)
      simpa only [keepsOld] using upstream event
    · intro event
      exact QProb.equiv_trans (upstream (event ∘ install.newUnit ∘ chooseLink))
        (QProb.equiv_trans (QProb.equiv_symm (base.original.law.map_probVal (install.newUnit ∘ chooseLink) event))
          (keepsNewLaw event))
    · intro entry listed
      change entry ∈ base.evidence.map beforeEntry ++ install.constraints at listed
      rw [extra, List.append_nil] at listed
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp listed
      have readProjected := ((base.ledger.fits_iff_reads (install.project joint)).mp
        (projects.symm ▸ fits)).2.2.2.2 (beforeEntry row) (List.mem_map_of_mem member)
      intro event
      unfold Host.ReadsLaw at readProjected
      rw [install.before_read joint row] at readProjected
      exact readProjected event
  exact ⟨joint, jointFits, projects.symm ▸ Distro.SameLaw.refl _⟩

end Thesis.Causality.HostMacroInstallation
