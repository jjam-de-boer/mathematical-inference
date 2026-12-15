import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.Distros.SharedSeedInterventions
import Thesis.Probability.FiniteRecordAlmostSure

/-!
# Certain parity experiments and invariant-coordinate couplings

At certain acceptance, a live component produces its modal word. The
pair of modal words is a deterministic readout of the common seed.
Conversely, an admissible pair can be used as the seed itself. Its
setting-specific projection is an allowed local readout because the two
words coincide at every coordinate that cannot read the switch.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions

open FiniteProbRecord FiniteProduct

namespace CertainParity

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The projections are in false-then-true intervention order. -/
def pick (words : Word n × Word n) (s : Bool) : Word n := if s then words.2 else words.1

/-- Both output laws are those of the genuine proposal and rejection is
zero in both settings. With probability-one acceptance this agrees with
giving the accepted law under supported conditioning. -/
structure Fits [DecidableEq Z] (model : Model Z n) (targets : Bool → Distro (Word n)) : Prop where
  same : ∀ s, (⟨(model.atSetting s).proposal⟩ : Distro (Word n)).SameLaw (targets s)
  certain : ∀ s, QProb.Equiv ((model.atSetting s).proposal.probVal Parity.odd) QProb.zero

/-- A coupling supplies both marginals and agrees at each coordinate
whose mechanism has no switch parent. Its invariant property concerns
positive atom weights, including in a record with retained null atoms. -/
structure InvariantCoupling (read : Fin n → Bool) (targets : Bool → Distro (Word n)) where
  law : Distro (Word n × Word n)
  grid : EntropyGrid (Word n × Word n)
  support : law.AlmostSurely (fun w => w ∈ grid.cells)
  same : ∀ s, (law.map (fun words => pick words s)).SameLaw (targets s)
  agreement : law.AlmostSurely (fun words => ∀ i, read i = false → words.1 i = words.2 i)

variable {read : Fin n → Bool} {targets : Bool → Distro (Word n)}

def InvariantCoupling.cost (coupling : InvariantCoupling read targets) : ExactLog :=
  coupling.law.entropy coupling.grid coupling.support

/-- The complete finite alphabet of responses to the two settings. -/
def pairGrid (n : Nat) : EntropyGrid (Word n × Word n) :=
  let words := ExchangeableCountEntropy.binaryGrid n
  ⟨ConstructivePermutation.pairList words.cells words.cells,
    ConstructivePermutation.pairList_nodup _ _ words.distinct words.distinct⟩

theorem pairGrid_complete (words : Word n × Word n) : words ∈ (pairGrid n).cells := by
  obtain ⟨a,b⟩ := words
  exact (ConstructivePermutation.mem_pairList _ _ _ _).mpr
    ⟨ExchangeableCountEntropy.binaryGrid_complete _ a,ExchangeableCountEntropy.binaryGrid_complete _ b⟩

theorem certain_modal_law [DecidableEq Z] (model : Protocol Z n)
    (certain : QProb.Equiv (model.proposal.probVal Parity.odd) QProb.zero) :
    (model.seed.map model.modalWord).SameLaw (⟨model.proposal⟩ : Distro (Word n)) := by
  let agrees : Event (Z × Word n) := fun pair => singletonEvent (model.modalWord pair.1) pair.2
  have failed := Parity.tagged_mismatch model
  have zero : QProb.Equiv (model.tagged.probVal (fun pair => !agrees pair)) QProb.zero := by
    have bound := QProb.le_congr (QProb.equiv_refl _) (QProb.scale_congr 2 certain) failed
    change (eventMass model.tagged.atoms (fun pair => !agrees pair))*1 ≤ 0*model.tagged.den at bound
    change (eventMass model.tagged.atoms (fun pair => !agrees pair))*1 = 0*model.tagged.den
    omega
  have split := (eventMass_add_complement model.tagged.atoms agrees).trans model.tagged.total_mass
  have full : QProb.Equiv (model.tagged.probVal agrees) QProb.one := by
    change eventMass model.tagged.atoms (fun pair => !agrees pair)*1 = 0*model.tagged.den at zero
    change eventMass model.tagged.atoms agrees*1 = 1*model.tagged.den
    omega
  intro event
  refine QProb.equiv_trans (model.seed.record.map_probVal model.modalWord event) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (model.tagged_seed_marginal (fun z => event (model.modalWord z)))) ?_
  refine QProb.equiv_trans (model.tagged.probVal_congr_on_probability_one agrees _ _ full (fun pair e => ?_))
    (model.tagged_output event)
  exact congrArg event (of_decide_eq_true e : pair.2 = model.modalWord pair.1).symm

private def modalPair [DecidableEq Z] (model : Model Z n) (z : Z) : Word n × Word n :=
  ((model.atSetting false).modalWord z,(model.atSetting true).modalWord z)

private theorem fixed_pair [DecidableEq Z] (model : Model Z n) (z : Z) (i : Fin n)
    (fixed : model.canRead i = false) : (modalPair model z).1 i = (modalPair model z).2 i := by
  change modalBit (model.chance z i false) = modalBit (model.chance z i true)
  rw [model.chance_of_fixed i fixed false z,model.chance_of_fixed i fixed true z]

/-- Extract a coupling at no greater entropy cost than the given shared
seed. Ties in the modal bit use the same deterministic rule on the two
settings, so fixed coordinates agree even at a tie. -/
def fromModel [DecidableEq Z] (model : Model Z n) (targets : Bool → Distro (Word n)) (fit : Fits model targets) :
    InvariantCoupling model.canRead targets where
  law := model.seed.map (modalPair model)
  grid := pairGrid n
  support := fun atom _ _ => pairGrid_complete atom.1
  same s := by
    rw [Distro.map_comp]
    have projection : (fun z => pick (modalPair model z) s) = (model.atSetting s).modalWord := by
      cases s <;> rfl
    rw [projection]
    exact Distro.SameLaw.trans (certain_modal_law (model.atSetting s) (fit.certain s)) (fit.same s)
  agreement := by
    intro atom listed _ i fixed
    obtain ⟨parent,_,rfl⟩ := List.mem_map.mp listed
    exact fixed_pair model parent.1 i fixed

theorem fromModel_cost [DecidableEq Z] (model : Model Z n) (targets : Bool → Distro (Word n)) (fit : Fits model targets) :
    ExactLog.LE (fromModel model targets fit).cost model.cost :=
  model.seed.entropy_map_le_supported (modalPair model) model.grid (pairGrid n) model.support
    (fun atom _ _ => pairGrid_complete atom.1) (fun z _ => pairGrid_complete (modalPair model z))

/-- Use a pair as a shared seed and copy its setting-specific word.
The actual mechanism can only inspect a supplied switch parent. -/
def toModel (coupling : InvariantCoupling read targets) : Model (Word n × Word n) n where
  seed := coupling.law
  grid := coupling.grid
  support := coupling.support
  canRead := read
  row words i s := if pick words s i then QProb.one else QProb.zero
  bounded := by intro pair i s; cases hz : pick pair s i <;> simp only [hz,Bool.false_eq_true,if_false,if_true] <;> decide

/-- The constructed model has the coupling's entropy literally and
realizes the two marginals. The compatibility requirement only needs
support at each target and agreement of each positive seed. -/
theorem toModel_fits (coupling : InvariantCoupling read targets)
    (even : ∀ s, QProb.Equiv ((targets s).record.probVal Parity.odd) QProb.zero) :
    Fits (toModel coupling) targets := by
  let model := toModel coupling
  have output (s : Bool) : (⟨(model.atSetting s).proposal⟩ : Distro (Word n)).SameLaw (targets s) := by
    let observed := fun words i => pick words (s && read i) i
    have implemented : model.atSetting s = Protocol.deterministic coupling.law coupling.grid coupling.support observed := rfl
    rw [implemented]
    refine Distro.SameLaw.trans (Protocol.deterministic_sameLaw coupling.law coupling.grid coupling.support observed) ?_
    refine Distro.SameLaw.trans ?_ (coupling.same s)
    intro event
    refine QProb.equiv_trans (coupling.law.record.map_probVal observed event) ?_
    refine QProb.equiv_trans (coupling.law.probVal_congr_positive _ _ ?_)
      (QProb.equiv_symm (coupling.law.record.map_probVal (fun words => pick words s) event))
    intro atom listed live
    apply congrArg event
    funext i
    have agree := coupling.agreement atom listed live i
    cases bit : read i <;> cases s <;> simp only [observed,bit,Bool.and_false,Bool.and_true,pick,if_false,if_true,
      Bool.false_eq_true] <;> first | rfl | exact agree bit
  exact ⟨output,fun s => QProb.equiv_trans (output s Parity.odd) (even s)⟩

theorem toModel_cost (coupling : InvariantCoupling read targets) : (toModel coupling).cost = coupling.cost := rfl

end CertainParity
end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions
