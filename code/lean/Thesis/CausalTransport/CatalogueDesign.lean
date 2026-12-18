import Thesis.CausalTransport.CatalogueInference
import Thesis.Probability.Distros.Entropy
import Thesis.Probability.Distros.PositiveSupport

namespace Thesis.Causality.CatalogueDesign

open Probability Probability.Distros

/-!
# Separating a causal target by permitted transcript laws

A protocol supplies its actual finite transcript law under each catalogue
model. Different protocols may have different transcript types. A model pair
needs separation only if both models are relevant and their target values
differ. The returned design is a sublist of the permitted protocols. If all
permitted laws agree on a disagreeing pair, every sublist has that obstruction.

This compares laws, including transcript cells of zero probability. Two
different laws can have overlapping support, so separation here does not
promise a verdict from one sampled transcript. Admissibility of a same-unit
or adaptive protocol belongs to the source of its transcript law.
-/

structure Protocol (models : Nat) where
  Transcript : Type
  decidableEq : DecidableEq Transcript
  grid : EntropyGrid Transcript
  law : Fin models → Distro Transcript
  covered : ∀ i, (law i).AlmostSurely (fun cell => cell ∈ grid.cells)

namespace Protocol

variable {models : Nat}

/-- Check singleton masses on the shared transcript grid. -/
def agrees (protocol : Protocol models) (i j : Fin models) : Bool :=
  letI := protocol.decidableEq
  protocol.grid.cells.all fun cell => decide (QProb.Equiv ((protocol.law i).pmf cell) ((protocol.law j).pmf cell))

theorem agrees_iff (protocol : Protocol models) (i j : Fin models) :
    protocol.agrees i j = true ↔ (protocol.law i).SameLaw (protocol.law j) := by
  letI := protocol.decidableEq
  constructor
  · intro agrees
    apply Distro.sameLaw_of_pmf
    intro cell
    by_cases listed : cell ∈ protocol.grid.cells
    · exact of_decide_eq_true (List.all_eq_true.mp agrees cell listed)
    · have zero (k : Fin models) := (protocol.law k).pmf_zero_of_almostSure_ne cell
        (fun atom member live same => listed (same ▸ protocol.covered k atom member live))
      exact QProb.equiv_trans (zero i) (QProb.equiv_symm (zero j))
  · intro same
    exact List.all_eq_true.mpr (fun cell _ => decide_eq_true (same (FiniteProbRecord.singletonEvent cell)))

end Protocol

variable {models : Nat}

/-- The model equivalence relation induced by the declared protocols. -/
def Indistinguishable (tests : List (Protocol models)) (i j : Fin models) : Prop :=
  ∀ protocol ∈ tests, (protocol.law i).SameLaw (protocol.law j)

theorem indistinguishable_refl (tests : List (Protocol models)) (i : Fin models) :
    Indistinguishable tests i i := fun _ _ _ => QProb.equiv_refl _

theorem indistinguishable_symm {tests : List (Protocol models)} {i j : Fin models}
    (same : Indistinguishable tests i j) : Indistinguishable tests j i :=
  fun protocol listed event => QProb.equiv_symm (same protocol listed event)

theorem indistinguishable_trans {tests : List (Protocol models)} {i j k : Fin models}
    (first : Indistinguishable tests i j) (second : Indistinguishable tests j k) : Indistinguishable tests i k :=
  fun protocol listed event => QProb.equiv_trans (first protocol listed event) (second protocol listed event)

private def pairs (models : Nat) : List (Fin models × Fin models) :=
  (List.finRange models).flatMap fun i => (List.finRange models).map (fun j => (i, j))

private theorem pair_listed (i j : Fin models) : (i, j) ∈ pairs models :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_finRange j)⟩

private def bad (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) (pair : Fin models × Fin models) : Bool :=
  relevant pair.1 && relevant pair.2 &&
    !decide (SignedRatio.Equiv (target pair.1) (target pair.2)) &&
      tests.all (fun protocol => protocol.agrees pair.1 pair.2)

/-- An actual relevant pair that all permitted protocols leave indistinguishable. -/
structure Obstruction (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) where
  left : Fin models
  right : Fin models
  leftRelevant : relevant left = true
  rightRelevant : relevant right = true
  disagree : ¬ SignedRatio.Equiv (target left) (target right)
  sameLaws : Indistinguishable tests left right

private theorem bad_iff (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) (i j : Fin models) :
    bad relevant target tests (i, j) = true ↔ relevant i = true ∧ relevant j = true ∧
      ¬ SignedRatio.Equiv (target i) (target j) ∧ Indistinguishable tests i j := by
  simp only [bad, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, Protocol.agrees_iff, Indistinguishable, and_assoc]

/-- Every equivalence class represented among the relevant models has one
target value. The predicate also covers an empty relevant catalogue. -/
def Identifies (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) : Prop :=
  ∀ i j, relevant i = true → relevant j = true → Indistinguishable tests i j →
    SignedRatio.Equiv (target i) (target j)

theorem Obstruction.excludes {relevant : Fin models → Bool} {target : Fin models → SignedRatio}
    {tests : List (Protocol models)} (witness : Obstruction relevant target tests)
    (used : List (Protocol models)) (permitted : ∀ protocol ∈ used, protocol ∈ tests) :
    ¬ Identifies relevant target used := fun identifies =>
  witness.disagree (identifies witness.left witness.right witness.leftRelevant witness.rightRelevant
    (fun protocol listed => witness.sameLaws protocol (permitted protocol listed)))

private def accepts (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) : Bool :=
  ((pairs models).find? (bad relevant target tests)).isNone

private theorem accepts_iff (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) :
    accepts relevant target tests = true ↔ Identifies relevant target tests := by
  simp only [accepts, Option.isNone_iff_eq_none, List.find?_eq_none]
  constructor
  · intro none i j hi hj agree
    by_cases equal : SignedRatio.Equiv (target i) (target j)
    · exact equal
    · exact False.elim (none (i, j) (pair_listed i j)
        ((bad_iff relevant target tests i j).mpr ⟨hi, hj, equal, agree⟩))
  · intro identifies ⟨i, j⟩ _ found
    obtain ⟨hi, hj, different, agree⟩ := (bad_iff relevant target tests i j).mp found
    exact different (identifies i j hi hj agree)

inductive Result (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) where
  | design (used : List (Protocol models)) (permitted : ∀ protocol ∈ used, protocol ∈ tests)
      (correct : Identifies relevant target used)
  | obstructed (witness : Obstruction relevant target tests)

/-- Search permitted subsets by cardinality. A failed exhaustive search
includes failure of the full family, from which we extract one pair that
obstructs every permitted subset. -/
def check (relevant : Fin models → Bool) (target : Fin models → SignedRatio)
    (tests : List (Protocol models)) : Result relevant target tests := by
  let indices := List.finRange tests.length
  let protocol := fun i : Fin tests.length => tests[i.val]
  let acceptsIndices := fun (design : List (Fin tests.length)) => accepts relevant target (design.map protocol)
  let candidates := CatalogueInference.combinationsBySize indices
  cases chosen : CatalogueInference.firstSatisfying acceptsIndices candidates with
  | some used =>
      refine .design (used.map protocol) (fun test member => ?_)
        ((accepts_iff relevant target _).mp (CatalogueInference.firstSatisfying_some (p := acceptsIndices) candidates used chosen))
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact List.getElem_mem i.isLt
  | none =>
      have failed := CatalogueInference.firstSatisfying_none_mem (p := acceptsIndices) candidates chosen indices
        (CatalogueInference.mem_combinationsBySize_self indices)
      have allTests : indices.map protocol = tests := by
        simpa only [indices, protocol, List.finRange, List.map_ofFn, Function.comp_def] using
          (List.ofFn_getElem (xs := tests))
      change accepts relevant target (indices.map protocol) = false at failed
      rw [allTests] at failed
      cases witness : (pairs models).find? (bad relevant target tests) with
      | none => simp [accepts, witness] at failed
      | some pair =>
          have premise := (bad_iff relevant target tests pair.1 pair.2).mp (List.find?_some witness)
          exact .obstructed ⟨pair.1, pair.2, premise.1, premise.2.1, premise.2.2.1, premise.2.2.2⟩

end Thesis.Causality.CatalogueDesign
