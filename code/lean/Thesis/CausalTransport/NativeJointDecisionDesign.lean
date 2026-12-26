import Thesis.CausalTransport.NativeBlockCatalogue
import Thesis.CausalTransport.AdaptivePriorDesign

/-!
Select a deterministic terminal classifier together with the measurement
tree. Outputs are the two stated target sides or abstention. Each relevant
native model has its own exact success inequality. The earlier posterior
unanimity selector remains available for problems requiring unanimity.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {actions outcomes n depth : Nat} {S : ObservedSignature}

abbrev TerminalRule (X : Type) := X → Option Bool
abbrev TerminalTable (X : Type) := List (X × Option Bool)

def TerminalTable.read [DecidableEq X] (table : TerminalTable X) (x : X) : Option Bool :=
  ((table.find? (fun row => decide (row.1 = x))).map Prod.snd).getD none

/-- All assignments of answers and abstentions on a finite transcript grid. -/
def terminalTables : List X → List (TerminalTable X)
  | [] => [[]]
  | x :: tail => [none, some false, some true].flatMap fun decision =>
      (terminalTables tail).map (List.cons (x, decision))

private theorem compiled_mem (cells : List X) (rule : TerminalRule X) :
    (cells.map fun x => (x, rule x)) ∈ terminalTables cells := by
  induction cells with
  | nil => exact List.mem_cons_self
  | cons x tail ih =>
      apply List.mem_flatMap.mpr
      refine ⟨rule x, ?_, List.mem_map_of_mem ih⟩
      cases (rule x) with
      | none => exact List.mem_cons_self
      | some b => cases b <;> simp

private theorem read_compiled [DecidableEq X] (cells : List X) (rule : TerminalRule X)
    (x : X) (member : x ∈ cells) :
    TerminalTable.read (cells.map fun y => (y, rule y)) x = rule x := by
  induction cells with
  | nil => contradiction
  | cons y tail ih =>
      by_cases same : y = x
      · subst y
        simp [TerminalTable.read]
      · simp only [TerminalTable.read, List.map_cons, List.find?_cons, decide_eq_false same]
        rcases List.mem_cons.mp member with eq | later
        · exact False.elim (same eq.symm)
        · exact ih later

namespace PriorStudy

variable (study : PriorStudy n)

/-- Correct classification under one true model. Both wrong results and
abstentions are outside this event, including at a null transcript. -/
def ruleSuccess (protocol : CatalogueDesign.Protocol n) (rule : TerminalRule protocol.Transcript)
    (i : Fin n) : QProb :=
  (protocol.law i).record.probVal (fun reading => rule reading == some (study.realisedSide i))

def RuleQualifies (minimum : QProb) (protocol : CatalogueDesign.Protocol n)
    (rule : TerminalRule protocol.Transcript) : Prop :=
  ∀ i, study.relevant i = true → QProb.LE minimum (study.ruleSuccess protocol rule i)

theorem unanimity_qualifies_iff (minimum : QProb) (protocol : CatalogueDesign.Protocol n) :
    study.RuleQualifies minimum protocol (study.decision protocol) ↔ study.Qualifies minimum protocol := Iff.rfl

theorem ruleSuccess_congr (protocol : CatalogueDesign.Protocol n)
    (rule rival : TerminalRule protocol.Transcript)
    (agrees : ∀ data ∈ protocol.grid.cells, rule data = rival data) (i : Fin n) :
    QProb.Equiv (study.ruleSuccess protocol rule i) (study.ruleSuccess protocol rival i) :=
  (protocol.law i).probVal_congr_positive _ _ (fun atom listed positive =>
    congrArg (fun answer => answer == some (study.realisedSide i)) (agrees _ (protocol.covered i atom listed positive)))

def ruleChecks (minimum : QProb) (protocol : CatalogueDesign.Protocol n)
    (rule : TerminalRule protocol.Transcript) : Bool :=
  (List.finRange n).all (fun i => !study.relevant i || decide (QProb.LE minimum (study.ruleSuccess protocol rule i)))

theorem ruleChecks_iff (minimum : QProb) (protocol : CatalogueDesign.Protocol n)
    (rule : TerminalRule protocol.Transcript) :
    study.ruleChecks minimum protocol rule = true ↔ study.RuleQualifies minimum protocol rule := by
  rw [ruleChecks, List.all_eq_true]
  constructor
  · intro test i live
    have checked := test i (List.mem_finRange i)
    simp [live] at checked
    exact checked
  · intro valid i _
    cases live : study.relevant i with
    | false => simp
    | true => simp [valid i live]

end PriorStudy

variable (study : PriorStudy n) (menu : Menu S actions outcomes) (models : Fin n → ExactModel S)
variable (fresh held : Fin actions → Nat) (budget depthLimit : Nat) (minimum : QProb)

/-- Worst-path cost uses the declared fresh and held prices. The initial
unit is drawn independently at no measurement cost, as in
`Policy.transcriptLaw`. Null branches count toward the syntactic path budget. -/
def JointAccepts (policy : Policy menu.reuse outcomes depthLimit)
    (rule : TerminalRule (Transcript actions outcomes)) : Prop :=
  policy.cost fresh held ≤ budget ∧ study.RuleQualifies minimum (menu.protocol models policy) rule

private abbrev Plan := Policy menu.reuse outcomes depthLimit × TerminalTable (Transcript actions outcomes)

private def plans : List (Plan menu depthLimit) :=
  (Policy.enumerate menu.reuse outcomes depthLimit).flatMap fun policy =>
    (terminalTables (menu.protocol models policy).grid.cells).map (fun table => (policy, table))

/-- Use a single check per depth-bounded block class containing at least
one evidence-relevant model. A class label may itself have zero posterior
mass; it still has the same true side and transcript law as its members. -/
def relevantBlockClasses : List (Fin n) :=
  deduplicate (((List.finRange n).filter study.relevant).map (menu.blockClass models depthLimit study.target))

private theorem representative (i : Fin n) (policy : Policy menu.reuse outcomes depthLimit)
    (rule : TerminalRule (Transcript actions outcomes)) :
    QProb.Equiv (study.ruleSuccess (menu.protocol models policy) rule i)
      (study.ruleSuccess (menu.protocol models policy) rule (menu.blockClass models depthLimit study.target i)) := by
  let j := menu.blockClass models depthLimit study.target i
  have preserve : CatalogueDesign.Preserves study.target (menu.protocols models depthLimit) i j := by
    rw [show j = CatalogueDesign.protocolClass study.target (menu.protocols models depthLimit) i
      from menu.blockClass_eq_protocolClass models depthLimit study.target i]
    exact CatalogueDesign.protocolClass_preserves study.target _ _
  have side : study.realisedSide i = study.realisedSide j := by
    apply Bool.eq_iff_iff.mpr
    simp only [PriorStudy.realisedSide, decide_eq_true_eq]
    exact SignedRatio.le_congr (SignedRatio.equiv_refl _) preserve.1
  unfold PriorStudy.ruleSuccess
  rw [← side]
  exact preserve.2 _ (menu.protocol_mem_protocols models policy) _

/-- Pruning preserves qualification for arbitrary classifiers, hence also
the least cost returned by the joint search. The prior constraints still
run on the original catalogue to determine relevance. -/
theorem relevantBlockClasses_iff (policy : Policy menu.reuse outcomes depthLimit)
    (rule : TerminalRule (Transcript actions outcomes)) :
    (∀ i ∈ relevantBlockClasses study menu models depthLimit,
      QProb.LE minimum (study.ruleSuccess (menu.protocol models policy) rule i)) ↔
      study.RuleQualifies minimum (menu.protocol models policy) rule := by
  constructor
  · intro qualified i relevant
    have member : menu.blockClass models depthLimit study.target i ∈ relevantBlockClasses study menu models depthLimit :=
      (mem_deduplicate _ _).mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, relevant⟩))
    exact QProb.le_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (representative study menu models depthLimit i policy rule)) (qualified _ member)
  · intro qualified j member
    have listed := (mem_deduplicate _ _).mp member
    obtain ⟨i, relevant, rfl⟩ := List.mem_map.mp listed
    exact QProb.le_congr (QProb.equiv_refl _) (representative study menu models depthLimit i policy rule)
      (qualified i (List.mem_filter.mp relevant).2)

def PermanentPair (i j : Fin n) : Prop :=
  study.relevant i = true ∧ study.relevant j = true ∧ study.realisedSide i ≠ study.realisedSide j ∧
    BlockAgreement menu.reuse (actions + 1) (menu.responseLaw (models i)) (menu.responseLaw (models j))

private def decidablePermanentPair (i j : Fin n) : Decidable (PermanentPair study menu models i j) :=
  letI : Decidable (BlockAgreement menu.reuse (actions + 1)
      (menu.responseLaw (models i)) (menu.responseLaw (models j))) :=
    match compareBlocks menu.reuse (actions + 1) (menu.responseLaw (models i)) (menu.responseLaw (models j)) with
    | .inl same => isTrue same
    | .inr diff => isFalse (fun same => diff.different (same diff.reading diff.length diff.legal))
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ BlockAgreement menu.reuse (actions + 1)
    (menu.responseLaw (models i)) (menu.responseLaw (models j))))

structure PermanentWitness where
  left : Fin n
  right : Fin n
  pair : PermanentPair study menu models left right

/-- Exhaustive finite catalogue check for an opposite-side pair that is
indistinguishable under all protocols. A negative result excludes every
such pair. The positive result obstructs success strictly above one half. -/
def findPermanent : PSum (PermanentWitness study menu models)
    (∀ i j, ¬ PermanentPair study menu models i j) := by
  let pairs := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))
  let test (ij : Fin n × Fin n) := @decide (PermanentPair study menu models ij.1 ij.2)
    (decidablePermanentPair study menu models ij.1 ij.2)
  cases found : pairs.find? test with
  | none =>
      refine .inr (fun i j witness => ?_)
      have member : (i,j) ∈ pairs := List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_finRange j)⟩
      have yes : test (i,j) = true :=
        @decide_eq_true _ (decidablePermanentPair study menu models i j) witness
      exact (List.find?_eq_none.mp found (i,j) member) yes
  | some ij =>
      have yes : test ij = true := List.find?_some found
      exact .inl ⟨ij.1, ij.2, @of_decide_eq_true _ (decidablePermanentPair study menu models ij.1 ij.2) yes⟩

theorem PermanentWitness.noPolicy (witness : PermanentWitness study menu models)
    (aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one)
    (policy : Policy menu.reuse outcomes depth) (rule : TerminalRule (Transcript actions outcomes)) :
    ¬ study.RuleQualifies minimum (menu.protocol models policy) rule := by
  intro qualifies
  obtain ⟨left, right, opposite, blocks⟩ := witness.pair
  exact indistinguishable_decision_obstruction ((blockAgreement_allDepth blocks depth).transcriptLaw policy)
    opposite rule minimum aboveHalf ⟨qualifies witness.left left, qualifies witness.right right⟩

inductive JointDesignResult where
  | incompatible (refute : (study.current (fun _ => SignedRatio.zero)).Prior → False)
  | unsupported (witness : (study.current (fun _ => SignedRatio.zero)).Prior)
      (refute : (study.current (fun _ => SignedRatio.zero)).SupportedPrior → False)
  | chosen (policy : Policy menu.reuse outcomes depthLimit) (table : TerminalTable (Transcript actions outcomes))
      (qualifies : JointAccepts study menu models fresh held budget depthLimit minimum policy table.read)
      (least : ∀ other rule, JointAccepts study menu models fresh held budget depthLimit minimum other rule →
        policy.cost fresh held ≤ other.cost fresh held)
  | permanent (witness : PermanentWitness study menu models)
      (aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one)
  | noPolicy (refutes : ∀ policy rule, ¬ JointAccepts study menu models fresh held budget depthLimit minimum policy rule)

private theorem checked_compilation (policy : Policy menu.reuse outcomes depthLimit)
    (rule : TerminalRule (Transcript actions outcomes))
    (qualified : JointAccepts study menu models fresh held budget depthLimit minimum policy rule) :
    let grid := (menu.protocol models policy).grid.cells
    let table := grid.map (fun data => (data, rule data))
    (policy, table) ∈ plans menu models depthLimit ∧
      JointAccepts study menu models fresh held budget depthLimit minimum policy (TerminalTable.read table) := by
  intro grid table
  refine ⟨List.mem_flatMap.mpr ⟨policy, policy.mem_enumerate, List.mem_map_of_mem (compiled_mem grid rule)⟩,
    qualified.1, ?_⟩
  intro i relevant
  let compiled : TerminalRule (Transcript actions outcomes) := TerminalTable.read table
  exact QProb.le_congr (QProb.equiv_refl _) (study.ruleSuccess_congr (menu.protocol models policy)
    rule compiled
    (fun data listed => (read_compiled (X := Transcript actions outcomes) grid rule data listed).symm) i) (qualified.2 i relevant)

private def searchPlans : JointDesignResult study menu models fresh held budget depthLimit minimum :=
  let reps := relevantBlockClasses study menu models depthLimit
  let qualifies (entry : Plan menu depthLimit) :=
    JointAccepts study menu models fresh held budget depthLimit minimum entry.1 entry.2.read
  let check (entry : Plan menu depthLimit) : Decidable (qualifies entry) :=
    decidable_of_iff (entry.1.cost fresh held ≤ budget ∧
      (reps.all fun i => decide (QProb.LE minimum
        (study.ruleSuccess (menu.protocol models entry.1) entry.2.read i))) = true)
      (and_congr_right (fun _ => by
        rw [List.all_eq_true]
        simp only [decide_eq_true_eq]
        exact relevantBlockClasses_iff study menu models depthLimit minimum entry.1 entry.2.read))
  match CausalScaleSelection.selectBy (fun entry => entry.1.cost fresh held)
      qualifies check (plans menu models depthLimit) with
  | .none rejects => .noPolicy (fun policy rule admits =>
      let compiled := checked_compilation study menu models fresh held budget depthLimit minimum policy rule admits
      rejects _ compiled.1 compiled.2)
  | .best entry _ admits least =>
      .chosen entry.1 entry.2 admits (fun other rule qualified =>
        let compiled := checked_compilation study menu models fresh held budget depthLimit minimum other rule qualified
        least _ compiled.1 compiled.2)

/-- Search both the deterministic tree and its terminal answers.
Optimality and the negative certificate quantify over all classifiers
on the transcript carrier, by compilation on the actual finite grid. -/
def jointDesign : JointDesignResult study menu models fresh held budget depthLimit minimum :=
  match (study.current (fun _ => SignedRatio.zero)).solve with
  | .incompatible refute => .incompatible refute
  | .unsupported witness refute => .unsupported witness refute
  | .bounded _ =>
      if aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one then
        match findPermanent study menu models with
        | .inl witness => .permanent witness aboveHalf
        | .inr _ => searchPlans study menu models fresh held budget depthLimit minimum
      else searchPlans study menu models fresh held budget depthLimit minimum

end Thesis.Causality.NativeProtocols
