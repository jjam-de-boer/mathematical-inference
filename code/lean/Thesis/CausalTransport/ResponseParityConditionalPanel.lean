import Thesis.CausalTransport.ResponseParityConditionalProgram
import Thesis.CausalTransport.ResponseParityReporterEvidence
import Thesis.CausalTransport.ResponseParityReporterRouting
import Thesis.CausalTransport.BoundedNativeConditionalInspection
import Thesis.CausalTransport.ProjectedHiddenDAGModels

namespace Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program

open Probability FiniteProbRecord RegisterWiring QualitativeTies ReporterRouting
open MenuNative (input output selector reporter valueInput valueOutput valueSelector valueReporter)
open MenuNative.PairedReadout (arm)

variable (p : Program)

attribute [local irreducible] Program.commands

/-!
# Put both reporter rows in one fixed experiment

Insert the joint row and then the support row. Selectors remain uniform
over the enlarged menu, and all old arithmetic equations still constrain
one common bank. The terminal readout supplies both copied responses.
The query sets both original companion inputs to false and their shared
proxy to true. Conditioning uses the union of the two decisive reports.
-/

def armCount : Nat := RegisterWiring.count p.width p.commands.length

def baseLaw (rate : BoundedRate) := (BoundedCircuit.calibratedProgram p.commands p.calibration rate).law

def law (rate : BoundedRate) := withFirstRow (withFirstRow (p.baseLaw rate) p.jointArms) p.supportArms

def defaultMenu : Fin (BoundedCircuit.calibratedMenuCount p.commands + 2) := 0

def firstCopy : Fin p.armCount := p.supportArms.index 1
def secondCopy : Fin p.armCount := p.jointArms.index 1
def proxy : Fin p.armCount := spare p.width p.commands.length

private theorem register_away (index : Fin p.width) : register p.commands.length index ≠ p.proxy := by
  intro same
  have values := congrArg Fin.val same
  change 3 * index.val + 0 = 3 * p.width + 35 * p.commands.length at values
  have bound := index.isLt
  omega

theorem copy_away (side : Bool) : arm p.firstCopy p.secondCopy side ≠ p.proxy := by
  cases side
  · exact p.register_away p.nullBit
  · exact p.register_away p.jointComplement

theorem distinct_copies : p.firstCopy ≠ p.secondCopy := by
  intro same
  have values := congrArg Fin.val same
  change 3 * p.null.switchRegister.val + 0 =
    3 * (p.null.registerCount + p.supported.registerCount + p.disagreement.registerCount + 2) + 0 at values
  have bound := p.null.switchRegister.isLt
  omega

abbrev extension : TerminalVariableSpec (MenuNative.signature p.defaultMenu p.armCount) := MenuNative.PairedReadout.spec p.defaultMenu p.proxy

abbrev signature : ObservedSignature := p.extension.extendSignature

def graph : ObservedGraph p.signature :=
  MenuNative.PairedReadout.graph p.defaultMenu p.firstCopy p.secondCopy p.proxy

def reference (rate : BoundedRate) : FiniteProbRecord p.signature.Assignment :=
  MenuNative.PairedReadout.reference p.defaultMenu (p.law rate) p.firstCopy p.secondCopy p.proxy

def NativeFit (rate : BoundedRate) :=
  { native : ProjectedHiddenDAGModel p.graph //
    ∀ event, (native.model.observationalValue event).Equiv ((p.reference rate).probVal event) }

abbrev readout (side : Bool) : CopiedInputs p.signature :=
  MenuNative.PairedReadout.pair p.defaultMenu p.firstCopy p.secondCopy p.proxy side (p.copy_away side)

abbrev intervention : HardIntervention p.signature :=
  MenuNative.PairedReadout.splitAction p.defaultMenu p.firstCopy p.secondCopy p.proxy p.copy_away

def selected := MenuNative.PairedReadout.selected p.defaultMenu p.proxy

def row (side : Bool) : Fin (BoundedCircuit.calibratedMenuCount p.commands + 2) :=
  if side then Fin.succ (0 : Fin (BoundedCircuit.calibratedMenuCount p.commands + 1)) else 0

def reporterArms (side : Bool) : TestedArms 2 p.armCount :=
  if side then p.jointArms else p.supportArms

theorem reporter_copy (side : Bool) : arm p.firstCopy p.secondCopy side = (p.reporterArms side).index 1 := by
  cases side <;> rfl

def decisive (side : Bool) : Event p.signature.Assignment :=
  MenuNative.PairedReadout.decisiveReport p.defaultMenu p.proxy (p.readout side)
    (p.row side) (some ((p.reporterArms side).index 0))

/-- One conditional query, fixed before choosing the calibration rate. -/
def query : NativeConditionalQuery p.signature :=
  ⟨p.intervention, union (p.decisive false) (p.decisive true), fun sample => singletonEvent (p.row true) (p.selected sample)⟩

theorem admissible (rate : BoundedRate) : (p.law rate).Admissible :=
  extendedAdmissible _ p.supportArms
    (extendedAdmissible _ p.jointArms
      ((BoundedCircuit.calibratedProgram p.commands p.calibration rate).law_admissible)
      MenuLaw.endpointSettings_positive)
    MenuLaw.endpointSettings_positive

variable {p} {rate : BoundedRate}

def restrictedRoot (fit : p.NativeFit rate) :=
  MenuNative.PairedReadout.restricted p.defaultMenu p.proxy fit.val.model

theorem restricted_projected (fit : p.NativeFit rate) (i j : MenuNative.Node p.armCount) :
    (restrictedRoot fit).latent.rootProjection.observedGraph.bidirected i j =
      (MenuNative.graph p.defaultMenu p.armCount).bidirected i j :=
  (MenuNative.PairedReadout.restricted_projected _ _ fit.val.model i j).trans
    ((fit.val.projected i.castSucc j.castSucc).trans (MenuNative.PairedReadout.graph_old _ _ _ _ i j))

theorem restricted_fits (fit : p.NativeFit rate) (event : Event (MenuNative.signature p.defaultMenu p.armCount).Assignment) :
    ((LatentRootNative.model (restrictedRoot fit)).observationalValue event).Equiv
      ((MenuNative.reference p.defaultMenu (p.law rate)).probVal event) :=
  MenuNative.PairedReadout.restricted_fits _ _ _ _ _ fit.val.model fit.property event

def allocation (fit : p.NativeFit rate) : MenuAllocation (p.law rate) :=
  MenuNative.nativeAllocation p.defaultMenu (LatentRootNative.model (restrictedRoot fit))
    (restricted_projected fit) (p.admissible rate) (restricted_fits fit)

def calibratedBank (fit : p.NativeFit rate) : BoundedCircuit.CalibratedBank p.commands p.calibration rate :=
  let rows := BoundedCircuit.calibratedProgram p.commands p.calibration rate
  let bank := allocation fit
  have products : (p.law rate).ProductEquations bank.factors :=
    MenuNative.fitted_menu_products p.defaultMenu (LatentRootNative.model (restrictedRoot fit))
      (restricted_projected fit) (p.admissible rate) (restricted_fits fit)
  ⟨bank.factors, rows.constraints_of_rows bank.factors
    (fun row => products row.succ.succ) (fun row arm => bank.pass_le_avoids row.succ.succ arm)⟩

end Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program
