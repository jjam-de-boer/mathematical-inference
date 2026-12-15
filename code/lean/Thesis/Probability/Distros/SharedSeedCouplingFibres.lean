import Thesis.Probability.Distros.SharedSeedParityCoupling
import Thesis.Probability.Distros.EntropyFibreJoin

/-!
# Disintegrating invariant-coordinate couplings

The two intervention marginals determine a common law of the invariant
coordinates. Conditioning a feasible coupling on a supported readout
gives a coupling of the two conditioned marginals. Conversely, those
couplings can be chosen independently and recombined at the common
readout weights, including when some readouts have zero mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.CertainParity

open FiniteProbRecord FiniteProduct

local instance invariantFibreWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Coordinates that read the intervention are erased. The remaining
Boolean word determines precisely the invariant-coordinate readout. -/
def invariantRead (access : Fin n → Bool) (word : Word n) : Word n :=
  fun i => if access i then false else word i

/-- On a compatible response pair either arm gives the shared readout.
Use the false arm to define the projection on every pair. -/
def pairRead (access : Fin n → Bool) (pair : Word n × Word n) : Word n :=
  invariantRead access pair.1

variable {access : Fin n → Bool} {targets : Bool → Distro (Word n)}

/-- Both arms share the same readout law whenever a coupling exists.
The law can be computed using only the false-arm target. -/
def sharedReadLaw (access : Fin n → Bool) (targets : Bool → Distro (Word n)) : Distro (Word n) :=
  (targets false).map (invariantRead access)

private theorem read_agrees (coupling : InvariantCoupling access targets) (s : Bool) :
    coupling.law.AlmostSurely (fun pair => pairRead access pair = invariantRead access (pick pair s)) := by
  intro atom seen mass
  cases s
  · rfl
  · funext i
    change (if access i then false else atom.1.1 i) = (if access i then false else atom.1.2 i)
    cases active : access i
    · simpa only [active,Bool.false_eq_true,if_false] using coupling.agreement atom seen mass i active
    · simp only [if_true]

/-- Every feasible coupling induces the prescribed common readout law. -/
theorem InvariantCoupling.readout_same (coupling : InvariantCoupling access targets) :
    (coupling.law.map (pairRead access)).SameLaw (sharedReadLaw access targets) := by
  have law := (coupling.same false).map (invariantRead access)
  rw [Distro.map_comp] at law
  exact law

private theorem projected_fibre_mass (coupling : InvariantCoupling access targets) (s : Bool)
    (b : Word n) (event : Event (Word n)) :
    QProb.Equiv (coupling.law.record.probVal (fun pair => fibreEvidence (pairRead access) b pair && event (pick pair s)))
      ((targets s).record.probVal (fun word => fibreEvidence (invariantRead access) b word && event word)) := by
  let condition := fun word => fibreEvidence (invariantRead access) b word && event word
  refine QProb.equiv_trans (coupling.law.probVal_congr_positive _ (fun pair => condition (pick pair s)) ?_)
    (QProb.equiv_trans (QProb.equiv_symm (coupling.law.record.map_probVal (fun pair => pick pair s) condition))
      (coupling.same s condition))
  intro atom seen mass
  simp only [condition,fibreEvidence,read_agrees coupling s atom seen mass]

/-- The support comparison uses only the actual shared readout mass. -/
theorem InvariantCoupling.read_mass (coupling : InvariantCoupling access targets) (b : Word n) :
    QProb.Equiv (coupling.law.record.probVal (fibreEvidence (pairRead access) b))
      ((sharedReadLaw access targets).pmf b) :=
  QProb.equiv_trans (QProb.equiv_symm (coupling.law.record.map_probVal (pairRead access) (singletonEvent b)))
    (coupling.readout_same (singletonEvent b))

private theorem target_fibre_mass (coupling : InvariantCoupling access targets) (s : Bool) (b : Word n) :
    QProb.Equiv (coupling.law.record.probVal (fibreEvidence (pairRead access) b))
      ((targets s).record.probVal (fibreEvidence (invariantRead access) b)) := by
  simpa only [topEvent,Bool.and_true] using projected_fibre_mass coupling s b topEvent

/-- The target marginals conditioned on the shared readout. A feasible
anchor coupling supplies the support proof for each arm. The normalized
records depend only on the targets and the readout, since those proof
arguments are irrelevant. -/
def fibreTargets (anchor : InvariantCoupling access targets) (b : Word n)
    (live : 0 < ((sharedReadLaw access targets).pmf b).num) (s : Bool) : Distro (Word n) :=
  fibreConditional (targets s) (invariantRead access) b
    ((QProb.equiv_num_pos_iff (target_fibre_mass anchor s b)).mp
      ((QProb.equiv_num_pos_iff (anchor.read_mass b)).mpr live))

/-- The conditioned joint record is feasible for the two conditioned
targets. Removing zero-weight atoms or preserving them yields the
same marginal and agreement proofs. -/
def InvariantCoupling.conditionFibre (coupling anchor : InvariantCoupling access targets) (b : Word n)
    (live : 0 < ((sharedReadLaw access targets).pmf b).num) :
    InvariantCoupling access (fibreTargets anchor b live) where
  law := fibreConditional coupling.law (pairRead access) b ((QProb.equiv_num_pos_iff (coupling.read_mass b)).mpr live)
  grid := pairGrid n
  support := fun atom _ _ => pairGrid_complete atom.1
  same s := by
    intro event
    let jLive : coupling.law.record.EventPositive (fibreEvidence (pairRead access) b) :=
      (QProb.equiv_num_pos_iff (coupling.read_mass b)).mpr live
    let tLive : (targets s).record.EventPositive (fibreEvidence (invariantRead access) b) :=
      (QProb.equiv_num_pos_iff (target_fibre_mass coupling s b)).mp jLive
    let selected := fun pair => event (pick pair s)
    let joint := fibreConditional coupling.law (pairRead access) b jLive
    refine QProb.equiv_trans (joint.record.map_probVal (fun pair => pick pair s) event) ?_
    exact QProb.equiv_trans (coupling.law.record.conditionOn_probVal _ selected jLive)
      (QProb.equiv_trans (QProb.div_congr (projected_fibre_mass coupling s b event) (target_fibre_mass coupling s b) jLive tLive)
        (QProb.equiv_symm ((targets s).record.conditionOn_probVal _ event tLive)))
  agreement := by
    intro atom seen mass
    exact coupling.agreement atom (List.mem_filter.mp seen).1 mass

/-- A coupling of the conditional targets occupies its declared fibre.
This property follows from only the false projection's conditional law. -/
theorem conditional_coupling_readout (anchor : InvariantCoupling access targets) (b : Word n)
    (live : 0 < ((sharedReadLaw access targets).pmf b).num)
    (row : InvariantCoupling access (fibreTargets anchor b live)) :
    row.law.AlmostSurely (fun p => pairRead access p = b) := by
  let bad := fun word => !(fibreEvidence (invariantRead access) b word)
  let target := fibreTargets anchor b live false
  have targetNull : QProb.Equiv (target.record.probVal bad) QProb.zero := by
    refine QProb.equiv_trans (target.probVal_congr_positive bad (fun _ => false) ?_) target.record.probVal_false
    intro atom seen mass
    have readout : invariantRead access atom.1 = b := fibreConditional_readout _ _ _ _ atom seen mass
    simp only [bad,fibreEvidence,readout,decide_true,Bool.not_true]
  have jointNull := QProb.equiv_trans (QProb.equiv_symm (row.law.record.map_probVal
    (fun p => pick p false) bad)) (QProb.equiv_trans (row.same false bad) targetNull)
  intro atom seen mass
  by_cases value : pairRead access atom.1 = b
  · exact value
  · have positive : row.law.record.EventPositive (fun p => bad (pick p false)) :=
      (eventMass_pos_iff_exists_atom _ _).mpr ⟨atom,seen,mass,by
        have different : invariantRead access (pick atom.1 false) ≠ b := value
        simp only [bad,fibreEvidence,decide_eq_false different,Bool.not_false]⟩
    exact False.elim (Nat.not_lt_zero _ ((QProb.equiv_num_pos_iff jointNull).mp positive))

private def readoutGrid (n : Nat) : EntropyGrid (Word n) :=
  ExchangeableCountEntropy.binaryGrid n

private theorem readoutComplete (b : Word n) : b ∈ (readoutGrid n).cells :=
  ExchangeableCountEntropy.binaryGrid_complete _ b

variable (anchor : InvariantCoupling access targets)
variable (rows : ∀ b (live : 0 < ((sharedReadLaw access targets).pmf b).num),
  InvariantCoupling access (fibreTargets anchor b live))

private def installedLaw : Distro (Word n × Word n) :=
  joinFibres (sharedReadLaw access targets) (readoutGrid n) (fun atom _ _ => readoutComplete atom.1)
    (fun b live => (rows b live).law) anchor.law

/-- Recombine any independently chosen conditional couplings to realize
the original two marginal laws and agreement. The resulting law uses
the same readout weights as the anchor. -/
def joinCouplings : InvariantCoupling access targets where
  law := installedLaw anchor rows
  grid := pairGrid n
  support := fun atom _ _ => pairGrid_complete atom.1
  same s := by
    refine Distro.SameLaw.trans (joinFibres_map_same (sharedReadLaw access targets) (readoutGrid n)
      (fun atom _ _ => readoutComplete atom.1) (pairRead access) (fun b live => (rows b live).law) anchor.law
      (fun b live => conditional_coupling_readout anchor b live (rows b live)) anchor.law readoutComplete anchor.readout_same (fun p => pick p s) ?_)
      (anchor.same s)
    intro b live _
    exact Distro.SameLaw.trans ((rows b live).same s) (((anchor.conditionFibre anchor b live).same s).symm)
  agreement := joinFibres_support (sharedReadLaw access targets) (readoutGrid n)
    (fun atom _ _ => readoutComplete atom.1) (fun b live => (rows b live).law)
    anchor.law _ (fun b live => (rows b live).agreement)

/-- Each chosen conditional coupling is recovered as the actual
conditional law of the combined coupling. -/
theorem joinCouplings_condition (b : Word n) (live : 0 < ((sharedReadLaw access targets).pmf b).num) :
    (((joinCouplings anchor rows).conditionFibre anchor b live).law).SameLaw (rows b live).law := by
  obtain ⟨_,same⟩ := joinFibres_condition (sharedReadLaw access targets) (readoutGrid n)
    (fun atom _ _ => readoutComplete atom.1) (pairRead access) (fun b live => (rows b live).law)
    anchor.law (fun b live => conditional_coupling_readout anchor b live (rows b live)) b (readoutComplete b) live
  exact same


/-- Shared-readout entropy plus the average of the supplied conditional
costs. The branch at zero mass reads neither a conditional nor a cost. -/
def fibreFamilyCost : ExactLog :=
  let shared := sharedReadLaw access targets
  ExactLog.add (shared.entropy (readoutGrid n) (fun atom _ _ => readoutComplete atom.1))
    (ExactLog.listSum ((readoutGrid n).cells.map (fun b =>
      if live : 0 < (shared.pmf b).num then ExactLog.scaleRatio (shared.pmf b) (rows b live).cost
      else ExactLog.zero)))

/-- The entropy chain rule on any feasible coupling, using the common
readout probabilities and the coupling's own supported conditionals. -/
theorem InvariantCoupling.cost_split (coupling : InvariantCoupling access targets) :
    ExactLog.Equiv coupling.cost (fibreFamilyCost anchor (coupling.conditionFibre anchor)) := by
  let shared := sharedReadLaw access targets
  refine ExactLog.equiv_trans (coupling.law.entropy_complete_grid coupling.grid (pairGrid n)
    coupling.support pairGrid_complete) ?_
  refine ExactLog.equiv_trans (fibre_entropy_chain coupling.law (pairRead access) (pairGrid n)
    pairGrid_complete (readoutGrid n) readoutComplete) ?_
  apply ExactLog.add_congr (Distro.entropy_sameLaw coupling.readout_same _ _ _)
  apply ExactLog.listSum_map_congr
  intro b _
  have mass := coupling.read_mass b
  change ExactLog.Equiv (if h : coupling.law.record.EventPositive (fibreEvidence (pairRead access) b) then
    ExactLog.scaleRatio (coupling.law.record.probVal (fibreEvidence (pairRead access) b))
      ((fibreConditional coupling.law (pairRead access) b h).entropy (pairGrid n)
        (fun atom _ _ => pairGrid_complete atom.1)) else ExactLog.zero)
    (if h : 0 < (shared.pmf b).num then ExactLog.scaleRatio (shared.pmf b)
      (coupling.conditionFibre anchor b h).cost else ExactLog.zero)
  by_cases live : 0 < (shared.pmf b).num
  · have measured : coupling.law.record.EventPositive (fibreEvidence (pairRead access) b) :=
      (QProb.equiv_num_pos_iff mass).mpr live
    rw [dif_pos measured,dif_pos live]
    exact ExactLog.scaleRatio_weight_congr mass _
  · have absent : ¬ coupling.law.record.EventPositive (fibreEvidence (pairRead access) b) :=
      fun positive => live ((QProb.equiv_num_pos_iff mass).mp positive)
    rw [dif_neg absent,dif_neg live]
    exact ExactLog.equiv_refl _

/-- The recombined coupling attains the exact sum of the supplied fibre
costs, with the fixed entropy of the shared readout added once. -/
theorem joinCouplings_cost : ExactLog.Equiv (joinCouplings anchor rows).cost (fibreFamilyCost anchor rows) := by
  refine ExactLog.equiv_trans (InvariantCoupling.cost_split anchor (joinCouplings anchor rows)) ?_
  apply ExactLog.add_congr (ExactLog.equiv_refl _)
  apply ExactLog.listSum_map_congr
  intro b _
  change ExactLog.Equiv (if live : 0 < ((sharedReadLaw access targets).pmf b).num then
    ExactLog.scaleRatio ((sharedReadLaw access targets).pmf b)
      (((joinCouplings anchor rows).conditionFibre anchor b live).cost) else ExactLog.zero)
    (if live : 0 < ((sharedReadLaw access targets).pmf b).num then
      ExactLog.scaleRatio ((sharedReadLaw access targets).pmf b) (rows b live).cost else ExactLog.zero)
  by_cases live : 0 < ((sharedReadLaw access targets).pmf b).num
  · rw [dif_pos live,dif_pos live]
    apply ExactLog.scaleRatio_value_congr
    have same := Distro.entropy_sameLaw (joinCouplings_condition anchor rows b live) (pairGrid n)
      (fun atom _ _ => pairGrid_complete atom.1) (fun atom _ _ => pairGrid_complete atom.1)
    exact ExactLog.equiv_trans same (ExactLog.equiv_symm
      ((rows b live).law.entropy_complete_grid (rows b live).grid (pairGrid n) (rows b live).support pairGrid_complete))
  · rw [dif_neg live,dif_neg live]
    exact ExactLog.equiv_refl _

/-- Independent minimization on each supported fibre is sufficient for
global optimality. The hypotheses are local certified minimizers. The
converse bound quantifies over every compatible rational coupling and
the combination attains it. -/
theorem joinCouplings_minimal
    (minimal : ∀ b live (alternative : InvariantCoupling access (fibreTargets anchor b live)),
      ExactLog.LE (rows b live).cost alternative.cost)
    (coupling : InvariantCoupling access targets) :
    ExactLog.LE (joinCouplings anchor rows).cost coupling.cost := by
  apply (ExactLog.le_congr (joinCouplings_cost anchor rows) (InvariantCoupling.cost_split anchor coupling)).mpr
  apply ExactLog.add_le_add (ExactLog.le_refl _)
  apply ExactLog.listSum_map_le
  intro b _
  change ExactLog.LE (if live : 0 < ((sharedReadLaw access targets).pmf b).num then
    ExactLog.scaleRatio ((sharedReadLaw access targets).pmf b) (rows b live).cost else ExactLog.zero)
    (if live : 0 < ((sharedReadLaw access targets).pmf b).num then
      ExactLog.scaleRatio ((sharedReadLaw access targets).pmf b) (coupling.conditionFibre anchor b live).cost else ExactLog.zero)
  by_cases live : 0 < ((sharedReadLaw access targets).pmf b).num
  · rw [dif_pos live,dif_pos live]
    exact (ExactLog.scaleRatio_le_scaleRatio_iff _ live _ _).mpr (minimal b live (coupling.conditionFibre anchor b live))
  · rw [dif_neg live,dif_neg live]
    exact ExactLog.le_refl _

private theorem isolate_cost [DecidableEq B] (cells : List B) (distinct : cells.Nodup) (b : B)
    (listed : b ∈ cells) (left right : B → ExactLog)
    (same : ∀ c ∈ cells, c ≠ b → ExactLog.Equiv (left c) (right c))
    (total : ExactLog.LE (ExactLog.listSum (cells.map left)) (ExactLog.listSum (cells.map right))) :
    ExactLog.LE (left b) (right b) := by
  induction cells with
  | nil => cases listed
  | cons c rest ih =>
    have nodup := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp listed with here | later
    · subst c
      have tail := ExactLog.listSum_map_congr rest left right
        (fun z hz => same z (.tail _ hz) (fun equal => nodup.1 (equal ▸ hz)))
      change ExactLog.LE (ExactLog.add (left b) (ExactLog.listSum (rest.map left)))
        (ExactLog.add (right b) (ExactLog.listSum (rest.map right))) at total
      apply (ExactLog.add_le_add_right_iff _ _ (ExactLog.listSum (rest.map right))).mp
      exact (ExactLog.le_congr (ExactLog.add_congr (ExactLog.equiv_refl _) tail) (ExactLog.equiv_refl _)).mp total
    · have off : c ≠ b := fun equal => nodup.1 (equal.symm ▸ later)
      change ExactLog.LE (ExactLog.add (left c) (ExactLog.listSum (rest.map left)))
        (ExactLog.add (right c) (ExactLog.listSum (rest.map right))) at total
      apply ih nodup.2 later (fun z hz off => same z (.tail _ hz) off)
      apply (ExactLog.add_le_add_left_iff _ _ (right c)).mp
      exact (ExactLog.le_congr (ExactLog.add_congr (same c List.mem_cons_self off) (ExactLog.equiv_refl _))
        (ExactLog.equiv_refl _)).mp total

/-- Global optimality forces optimality on every positive-mass fibre.
Replacing one conditional coupling yields another feasible joint law,
so global minimality compares their costs after all common terms
cancel. This direction requires no supplied local minimizers. -/
theorem InvariantCoupling.fibre_minimal (coupling : InvariantCoupling access targets)
    (optimal : ∀ other : InvariantCoupling access targets, ExactLog.LE coupling.cost other.cost)
    (b : Word n) (live : 0 < ((sharedReadLaw access targets).pmf b).num)
    (other : InvariantCoupling access (fibreTargets anchor b live)) :
    ExactLog.LE (coupling.conditionFibre anchor b live).cost other.cost := by
  let chosen (c : Word n) (active : 0 < ((sharedReadLaw access targets).pmf c).num) :
      InvariantCoupling access (fibreTargets anchor c active) :=
    if equal : c = b then (by subst c; exact other) else coupling.conditionFibre anchor c active
  have global := optimal (joinCouplings anchor chosen)
  have both := (ExactLog.le_congr (InvariantCoupling.cost_split anchor coupling) (joinCouplings_cost anchor chosen)).mp global
  let weight := fun c => (sharedReadLaw access targets).pmf c
  let left := fun c => if active : 0 < (weight c).num then
    ExactLog.scaleRatio (weight c) (coupling.conditionFibre anchor c active).cost else ExactLog.zero
  let right := fun c => if active : 0 < (weight c).num then
    ExactLog.scaleRatio (weight c) (chosen c active).cost else ExactLog.zero
  have comparison : ExactLog.LE (ExactLog.listSum ((readoutGrid n).cells.map left))
      (ExactLog.listSum ((readoutGrid n).cells.map right)) :=
    (ExactLog.add_le_add_left_iff _ _ _).mp both
  have localBound := isolate_cost (readoutGrid n).cells (readoutGrid n).distinct b (readoutComplete b) left right
    (fun c _ off => by
      dsimp only [left,right,chosen]
      simp only [dif_neg off]
      exact ExactLog.equiv_refl _) comparison
  have act : 0 < (weight b).num := live
  dsimp only [left,right,chosen] at localBound
  rw [dif_pos act,dif_pos act,dif_pos rfl] at localBound
  exact (ExactLog.scaleRatio_le_scaleRatio_iff _ live _ _).mp localBound

/-- The weighted optimum is a universal lower bound on the actual
shared seed entropy of any certain protocol. The missing-parent
constraints enter through extraction of an invariant coupling. -/
theorem seed_cost_ge_fibre_minima [DecidableEq Z] (model : Model Z n)
    (anchor : InvariantCoupling model.canRead targets)
    (rows : ∀ b (live : 0 < ((sharedReadLaw model.canRead targets).pmf b).num),
      InvariantCoupling model.canRead (fibreTargets anchor b live))
    (minimal : ∀ b live (alternative : InvariantCoupling model.canRead (fibreTargets anchor b live)),
      ExactLog.LE (rows b live).cost alternative.cost)
    (fit : Fits model targets) :
    ExactLog.LE (fibreFamilyCost anchor rows) model.cost := by
  have bound := joinCouplings_minimal anchor rows minimal (fromModel model targets fit)
  exact (ExactLog.le_congr (joinCouplings_cost anchor rows) (ExactLog.equiv_refl _)).mp
    (ExactLog.le_trans bound (fromModel_cost model targets fit))

/-- The fixed mechanisms obtained by copying an optimal combined
response pair realize the two certain laws at the weighted optimum. -/
theorem seed_cost_fibre_witness
    (even : ∀ s, QProb.Equiv ((targets s).record.probVal Parity.odd) QProb.zero) :
    Fits (toModel (joinCouplings anchor rows)) targets ∧
      ExactLog.Equiv (toModel (joinCouplings anchor rows)).cost (fibreFamilyCost anchor rows) :=
  ⟨toModel_fits (joinCouplings anchor rows) even,joinCouplings_cost anchor rows⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.CertainParity
