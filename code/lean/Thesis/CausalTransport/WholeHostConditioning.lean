import Thesis.CausalTransport.WholeHostSynthesis

/-!
# Condition the original host class on pre-installation readings

Append observations to the original ledger. An installed law must meet
the new data through its old projection. The signed risks, macro margin,
and link are inherited from the same declared installation.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros CoupledSerialHost SharedResponse

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}

abbrev BeforeRun (I O V J U W E : Type) (firstWorlds nextWorlds : Nat) := Test I O V J U W E firstWorlds nextWorlds

structure BeforeEvidence (install : Installation base coarse) where
  entries : List (IntervalEntry (BeforeRun I O V J U W E firstWorlds nextWorlds))
  unique : ((base.evidence ++ entries).map IntervalEntry.id ++ install.evidence.map IntervalEntry.id).Nodup

variable {install : Installation base coarse}

def BeforeEvidence.original (more : BeforeEvidence install) : Base fine I O V J U W E firstWorlds nextWorlds :=
  { base with
    evidence := base.evidence ++ more.entries
    uniqueIds := (List.nodup_append.mp more.unique).1 }

def BeforeEvidence.condition (more : BeforeEvidence install) : Installation more.original coarse where
  port := install.port
  Link := install.Link
  links := install.links
  old := install.old
  new := install.new
  evidence := install.evidence
  uniqueIds := more.unique

theorem BeforeEvidence.original_iff (more : BeforeEvidence install) (old : Distro base.Cell) :
    more.original.Fits old ↔ base.Fits old ∧ ∀ row ∈ more.entries, row.Fits base.verdict old := by
  constructor
  · intro ⟨outside, downstream, exact, bounded, bands⟩
    exact ⟨⟨outside, downstream, exact, bounded, fun row listed => bands row (List.mem_append_left _ listed)⟩,
      fun row listed => bands row (List.mem_append_right _ listed)⟩
  · rintro ⟨⟨outside, downstream, exact, bounded, bands⟩, added⟩
    exact ⟨outside, downstream, exact, bounded, fun row listed =>
      (List.mem_append.mp listed).elim (bands row) (added row)⟩

theorem BeforeEvidence.installation_iff (more : BeforeEvidence install)
    (law : Distro install.Cell) (target : Distro (TaggedUnit coarse V)) :
    more.condition.FixedFits target law ↔ install.FixedFits target law ∧
      ∀ row ∈ more.entries, row.Fits base.verdict (install.project law) := by
  change (more.original.Fits (install.project law) ∧
    (∀ entry ∈ install.evidence, entry.Fits install.verdict law)) ∧ (install.macroPrior law).SameLaw target ↔ _
  rw [more.original_iff]
  exact ⟨fun ⟨⟨⟨original, added⟩, installed⟩, margin⟩ => ⟨⟨⟨original, installed⟩, margin⟩, added⟩,
    fun ⟨⟨⟨original, installed⟩, margin⟩, added⟩ => ⟨⟨⟨original, added⟩, installed⟩, margin⟩⟩

theorem beforeFits_congr {old other : Distro base.Cell} (same : old.SameLaw other)
    (entry : IntervalEntry (BeforeRun I O V J U W E firstWorlds nextWorlds)) :
    entry.Fits base.verdict old ↔ entry.Fits base.verdict other := by
  letI := entry.experiment.labels.decidableEq
  exact forall_congr' (fun outcome => (entry.bands outcome).contains_congr (same _))

end Thesis.Causality.WholeHost
