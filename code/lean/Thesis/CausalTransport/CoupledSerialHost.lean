import Thesis.CausalTransport.SerialPartialAccessReplacement

/-!
# A serial host with a shared unit before and after replacement

The surrounding context and second component stay fixed. One joint
unit supplies the outside draw, a link between the old and new local
units, and the second unit. The link and its two projections explicitly
specify which old and new units can coexist. A product link permits every
pair; a diagonal link can express reuse of one local unit. The law on
these data is allowed to be dependent.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros PartialAccessSCM FeedForwardSCM

structure Setup (I O V J P W E : Type) where
  face : SerialInterface I O V J P W E
  original : Component I O V
  replacement : Component I O V
  downstream : Component J P W
  Link : Type
  links : Alphabet Link
  originalUnit : Link → original.UnitState
  replacementUnit : Link → replacement.UnitState
  originalUnits : FiniteWitness original.UnitState
  replacementUnits : FiniteWitness replacement.UnitState
  downstreamUnits : Alphabet downstream.UnitState
  outsideDefault : E

variable {I O V J P W E : Type}

abbrev Setup.Cell (setup : Setup I O V J P W E) :=
  E × (setup.Link × setup.downstream.UnitState)

def Setup.cellAlphabet (setup : Setup I O V J P W E) : Alphabet setup.Cell :=
  ⟨setup.face.first.outsideLabels.product
    (setup.links.labels.product setup.downstreamUnits.labels),
    (setup.outsideDefault, setup.links.default, setup.downstreamUnits.default)⟩

inductive Phase where
  | before
  | after

abbrev Test (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) :=
  SerialContext I O V J P W E firstWorlds nextWorlds

abbrev Run (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) :=
  Phase × Test I O V J P W E firstWorlds nextWorlds

def Setup.table (setup : Setup I O V J P W E)
    (run : Run I O V J P W E firstWorlds nextWorlds) (cell : setup.Cell) :
    SharedResponse.Table (setup.face.signature firstWorlds nextWorlds) :=
  match run.1 with
  | .before => setup.face.table setup.original setup.downstream run.2
      (cell.1, setup.originalUnit cell.2.1, cell.2.2)
  | .after => setup.face.table setup.replacement setup.downstream run.2
      (cell.1, setup.replacementUnit cell.2.1, cell.2.2)

def Setup.verdict (setup : Setup I O V J P W E)
    (run : Run I O V J P W E firstWorlds nextWorlds) (cell : setup.Cell) : Bool :=
  match run.1 with
  | .before => run.2.verdict setup.original setup.downstream
      cell.1 (setup.originalUnit cell.2.1) cell.2.2
  | .after => run.2.verdict setup.replacement setup.downstream
      cell.1 (setup.replacementUnit cell.2.1) cell.2.2

theorem Setup.evalTable_verdict (setup : Setup I O V J P W E)
    (run : Run I O V J P W E firstWorlds nextWorlds) (cell : setup.Cell) :
    SharedResponse.evalNode (setup.face.signature firstWorlds nextWorlds)
      (HardIntervention.empty (setup.face.signature firstWorlds nextWorlds)).value
      (setup.table run cell) (3 : Fin 4) = setup.verdict run cell := by
  rcases run with ⟨phase, context⟩
  cases phase
  · exact setup.face.evalTable_verdict setup.original setup.downstream context _
  · exact setup.face.evalTable_verdict setup.replacement setup.downstream context _

/-- The same exogenous unit supplies both realizations and every experiment.
Different underlying populations can have the same finite joint law of
the data that enter the host equations. -/
structure Host (setup : Setup I O V J P W E) where
  UnitState : Type
  law : Distro UnitState
  response : UnitState → setup.Cell

variable {setup : Setup I O V J P W E}

def Host.ofLaw (law : Distro setup.Cell) : Host setup := ⟨setup.Cell, law, id⟩

def Host.responseLaw (host : Host setup) : Distro setup.Cell := host.law.map host.response

def Host.model (host : Host setup) (run : Run I O V J P W E firstWorlds nextWorlds) :
    ExactModel (setup.face.signature firstWorlds nextWorlds) :=
  SharedResponse.model _ (host.law.record.map fun unit => setup.table run (host.response unit))

/-- Evaluate a native host table before forgetting which exogenous unit
produced it. Two such verdicts can be read on a common unit. -/
def Host.unitVerdict (host : Host setup) (run : Run I O V J P W E firstWorlds nextWorlds)
    (unit : host.UnitState) : Bool :=
  SharedResponse.evalNode (setup.face.signature firstWorlds nextWorlds)
    (HardIntervention.empty (setup.face.signature firstWorlds nextWorlds)).value
    (setup.table run (host.response unit)) (3 : Fin 4)

def Host.risk (host : Host setup) (run : Run I O V J P W E firstWorlds nextWorlds) : QProb :=
  (host.model run).interventionalValue
    (HardIntervention.empty (setup.face.signature firstWorlds nextWorlds)).value
    (fun state => state (3 : Fin 4))

theorem Host.risk_eq_verdict (host : Host setup) (run : Run I O V J P W E firstWorlds nextWorlds) :
    QProb.Equiv (host.risk run) (host.law.record.probVal (host.unitVerdict run)) := by
  refine QProb.equiv_trans (SharedResponse.model_interventionalValue _ _ _ _) ?_
  exact FiniteProbRecord.map_probVal _ _ _

theorem Host.risk_eq_responseLaw (host : Host setup)
    (run : Run I O V J P W E firstWorlds nextWorlds) :
    QProb.Equiv (host.risk run) (host.responseLaw.record.probVal (setup.verdict run)) := by
  refine QProb.equiv_trans (host.risk_eq_verdict run) ?_
  refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
    (QProb.equiv_symm (host.law.map_probVal host.response _))
  intro unit
  exact setup.evalTable_verdict run (host.response unit)

/-- A paired experiment runs two declared tests on the same unit. The
two runs can use distinct policies, settings or replacement phases. -/
inductive Experiment (RunType : Type) where
  | single (run : RunType)
  | paired (first second : RunType)

def Experiment.Outcome : Experiment RunType → Type
  | .single _ => Bool
  | .paired .. => Bool × Bool

def Experiment.labels (experiment : Experiment RunType) : FiniteWitness experiment.Outcome :=
  match experiment with
  | .single _ => Alphabet.bool.labels
  | .paired .. => Alphabet.bool.labels.product Alphabet.bool.labels

def Experiment.read (experiment : Experiment RunType) (verdict : RunType → UnitState → Bool)
    (unit : UnitState) : experiment.Outcome :=
  match experiment with
  | .single run => verdict run unit
  | .paired first second => (verdict first unit, verdict second unit)

theorem Host.read_eq_response (host : Host setup)
    (experiment : Experiment (Run I O V J P W E firstWorlds nextWorlds)) (unit : host.UnitState) :
    experiment.read host.unitVerdict unit = experiment.read setup.verdict (host.response unit) := by
  cases experiment with
  | single run => exact setup.evalTable_verdict run (host.response unit)
  | paired first second =>
    apply Prod.ext
    · exact setup.evalTable_verdict first (host.response unit)
    · exact setup.evalTable_verdict second (host.response unit)

end Thesis.Causality.CoupledSerialHost
