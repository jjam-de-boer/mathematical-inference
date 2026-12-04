import Thesis.CausalTransport.CheckedSampleReport
import Thesis.CausalTransport.IntervalReplacementVerdict

/-!
# Statistical validity of a decisive replacement verdict

Use the fixed native installation and its existing evidence throughout
sampling and decision. The error event combines a false safety claim
and a false universal-violation claim. Inconsistency and an unresolved
verdict issue neither claim.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros ReplacementExperimentDesign

variable {I O V J U W E : Type} {setup : Setup I O V J U W E}
variable {firstWorlds nextWorlds : Nat}

def IntervalLedger.ids (ledger : IntervalLedger setup firstWorlds nextWorlds) : List Nat :=
  ledger.exactPart.entries.map Entry.id ++ ledger.bands.map IntervalEntry.id

def IntervalLedger.addBand (ledger : IntervalLedger setup firstWorlds nextWorlds)
    (entry : IntervalEntry (Run I O V J U W E firstWorlds nextWorlds)) (fresh : entry.id ∉ ledger.ids) :
    IntervalLedger setup firstWorlds nextWorlds :=
  ⟨ledger.exactPart, ledger.bands ++ [entry], by
    simpa only [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc] using
      (List.nodup_append.mpr ⟨ledger.uniqueIds, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
        fun id used last listed equal => fresh ((equal.trans (List.mem_singleton.mp listed)) ▸ used)⟩ :
        (ledger.ids ++ [entry.id]).Nodup)⟩

theorem IntervalLedger.fits_addBand (ledger : IntervalLedger setup firstWorlds nextWorlds)
    (entry : IntervalEntry (Run I O V J U W E firstWorlds nextWorlds)) (fresh : entry.id ∉ ledger.ids)
    (host : Host setup) :
    (ledger.addBand entry fresh).Fits host ↔ ledger.Fits host ∧ entry.Fits host.unitVerdict host.law := by
  constructor
  · intro holds
    exact ⟨⟨holds.1, fun band listed => holds.2 band (List.mem_append_left _ listed)⟩,
      holds.2 entry (List.mem_append_right _ (List.mem_cons_self ..))⟩
  · rintro ⟨old, new⟩
    refine ⟨old.1, ?_⟩
    intro band listed
    rcases List.mem_append.mp listed with prior | more
    · exact old.2 band prior
    · cases List.mem_singleton.mp more
      exact new

structure SampledReplacement (setup : Setup I O V J U W E) (firstWorlds nextWorlds : Nat) where
  prior : IntervalLedger setup firstWorlds nextWorlds
  plan : SamplePlan (Run I O V J U W E firstWorlds nextWorlds)
  fresh : plan.id ∉ prior.ids

namespace SampledReplacement

variable (study : SampledReplacement setup firstWorlds nextWorlds)
variable (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)

def ledger (report : study.plan.CountReport) : IntervalLedger setup firstWorlds nextWorlds :=
  study.prior.addBand report.entry study.fresh

def decideReport (report : study.plan.CountReport) : IntervalLedger.Verdict (study.ledger report) tolerance tests :=
  (study.ledger report).check tolerance tests

inductive ReportVerdict where
  | malformed
  | checked (report : study.plan.CountReport) (verdict : IntervalLedger.Verdict (study.ledger report) tolerance tests)

/-- Shape and total errors remain distinct from compatible-shaped data
that disagree with the installation's earlier evidence. -/
def check (histogram : List (study.plan.experiment.Outcome × Nat)) : study.ReportVerdict tolerance tests :=
  match study.plan.checkReport histogram with
  | none => .malformed
  | some report => .checked report (study.decideReport tolerance tests report)

def wrong (population : Host setup) (report : study.plan.CountReport) : Bool :=
  letI : Decidable (Safe tolerance tests population) :=
    inferInstanceAs (Decidable (∀ test ∈ tests, Within tolerance (population.change test)))
  match study.decideReport tolerance tests report with
  | .safe .. => !(decide (Safe tolerance tests population))
  | .violation .. => decide (Safe tolerance tests population)
  | _ => false

theorem wrong_false (population : Host setup) (fits : study.prior.Fits population)
    (report : study.plan.CountReport) (covered : report.entry.Fits population.unitVerdict population.law) :
    study.wrong tolerance tests population report = false := by
  have admitted := (study.prior.fits_addBand report.entry study.fresh population).mpr ⟨fits, covered⟩
  cases result : study.decideReport tolerance tests report with
  | safe reference refFits safe => simp [wrong, result, safe population admitted]
  | violation counterexample fails => simp [wrong, result, fails population admitted]
  | inconsistent _ => simp [wrong, result]
  | unresolved safeHost refFits safe witness => simp only [wrong, result]

/-- Under IID draws from a population satisfying the earlier evidence,
the probability of either erroneous decisive claim is bounded by the
confidence budget for this fixed cohort. -/
theorem decisiveError_le (population : Host setup) (fits : study.prior.Fits population) :
    QProb.LE ((iidWordDistro population.law study.plan.design.trials).record.probVal
      (study.plan.decisionError population.unitVerdict (study.wrong tolerance tests population)))
      study.plan.failureBound :=
  study.plan.decisionError_le population.unitVerdict population.law _
    (fun report covered => study.wrong_false tolerance tests population fits report covered)

end SampledReplacement

end Thesis.Causality.CoupledSerialHost
