import Thesis.CausalTransport.CatalogueDesign
import Thesis.CausalTransport.CatalogueReadoutQuotient

/-!
# Compute the coarsest preserving quotient for a finite protocol family

A model class may merge two entries only when they have the same target
and agree on the entire transcript law of each declared protocol.
The representative is the first entry in that equivalence class.
The resulting quotient is universal for this preservation requirement.
Executability as a macro SCM is a separate realization check.
-/

namespace Thesis.Causality.CatalogueDesign

open Probability Probability.Distros

variable {models : Nat}

def Preserves (target : Fin models → SignedRatio) (protocols : List (Protocol models)) (i j : Fin models) : Prop :=
  SignedRatio.Equiv (target i) (target j) ∧ Indistinguishable protocols i j

private def preservesCheck (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i j : Fin models) : Bool :=
  decide (SignedRatio.Equiv (target i) (target j)) && protocols.all (fun protocol => protocol.agrees i j)

private theorem preservesCheck_iff (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i j : Fin models) : preservesCheck target protocols i j = true ↔ Preserves target protocols i j := by
  simp only [preservesCheck, Preserves, Indistinguishable, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Protocol.agrees_iff]

theorem Preserves.refl (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i : Fin models) : Preserves target protocols i i :=
  ⟨SignedRatio.equiv_refl _, indistinguishable_refl protocols i⟩

theorem Preserves.symm {target : Fin models → SignedRatio} {protocols : List (Protocol models)}
    {i j : Fin models} (same : Preserves target protocols i j) : Preserves target protocols j i :=
  ⟨SignedRatio.equiv_symm same.1, indistinguishable_symm same.2⟩

theorem Preserves.trans {target : Fin models → SignedRatio} {protocols : List (Protocol models)}
    {i j k : Fin models} (first : Preserves target protocols i j) (second : Preserves target protocols j k) :
    Preserves target protocols i k :=
  ⟨SignedRatio.equiv_trans first.1 second.1, indistinguishable_trans first.2 second.2⟩

/-- Class labels use the first preserving catalogue representative.
The original entry is always an available witness. -/
def protocolClass (target : Fin models → SignedRatio) (protocols : List (Protocol models)) (i : Fin models) :
    Fin models := ((List.finRange models).find? (preservesCheck target protocols i)).getD i

theorem protocolClass_preserves (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i : Fin models) : Preserves target protocols i (protocolClass target protocols i) := by
  unfold protocolClass
  cases found : (List.finRange models).find? (preservesCheck target protocols i) with
  | none => exact Preserves.refl target protocols i
  | some member => exact (preservesCheck_iff target protocols i member).mp (List.find?_some found)

theorem protocolClass_eq_iff (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i j : Fin models) : protocolClass target protocols i = protocolClass target protocols j ↔
      Preserves target protocols i j := by
  constructor
  · intro equality
    have left := protocolClass_preserves target protocols i
    rw [equality] at left
    exact left.trans (protocolClass_preserves target protocols j).symm
  · intro same
    have predicate : preservesCheck target protocols i = preservesCheck target protocols j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      exact (preservesCheck_iff target protocols i k).trans
        ((⟨fun related => same.symm.trans related, fun related => same.trans related⟩ :
          Preserves target protocols i k ↔ Preserves target protocols j k).trans
          (preservesCheck_iff target protocols j k).symm)
    have available := (preservesCheck_iff target protocols j j).mpr (Preserves.refl target protocols j)
    unfold protocolClass
    rw [predicate]
    cases found : (List.finRange models).find? (preservesCheck target protocols j) with
    | none =>
        have missing := List.find?_eq_none.mp found j (List.mem_finRange j)
        exact False.elim (missing available)
    | some member => rfl

/-- An equivalent family of transcript tests computes the very same
representative, because both scans use the same catalogue order. -/
theorem protocolClass_congr_protocols (target : Fin models → SignedRatio)
    (left right : List (Protocol models))
    (same : ∀ i j, Indistinguishable left i j ↔ Indistinguishable right i j)
    (i : Fin models) : protocolClass target left i = protocolClass target right i := by
  have predicate : preservesCheck target left i = preservesCheck target right i := by
    funext j
    apply Bool.eq_iff_iff.mpr
    exact (preservesCheck_iff target left i j).trans
      ((and_congr_right (fun _ => same i j)).trans (preservesCheck_iff target right i j).symm)
  simp only [protocolClass, predicate]

/-- Every representation preserving these data refines the computed
classes. The theorem quantifies over all supplied comparison maps. -/
theorem protocolClass_coarsest (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (other : Fin models → A) (valid : ∀ i j, other i = other j → Preserves target protocols i j) :
    ∀ i j, other i = other j → protocolClass target protocols i = protocolClass target protocols j :=
  fun i j same => (protocolClass_eq_iff target protocols i j).mpr (valid i j same)

/-- An inadmissible merge has either a target discrepancy or a concrete
transcript cell with different probabilities in a permitted protocol. -/
inductive MergeConflict (target : Fin models → SignedRatio) (protocols : List (Protocol models)) (i j : Fin models)
    where
  | targetDiffers (different : ¬ SignedRatio.Equiv (target i) (target j))
  | observation (protocol : Protocol models) (permitted : protocol ∈ protocols)
      (transcript : protocol.Transcript) (listed : transcript ∈ protocol.grid.cells)
      (different : ¬ QProb.Equiv
        ((protocol.law i).record.probVal (@FiniteProbRecord.singletonEvent protocol.Transcript protocol.decidableEq transcript))
        ((protocol.law j).record.probVal (@FiniteProbRecord.singletonEvent protocol.Transcript protocol.decidableEq transcript)))

private theorem true_of_negated_search_miss (flag : Bool) (miss : ¬ (!flag) = true) : flag = true := by
  cases flag with
  | false => exact False.elim (miss rfl)
  | true => rfl

def compareForMerge (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (i j : Fin models) : PSum (Preserves target protocols i j) (MergeConflict target protocols i j) := by
  if values : SignedRatio.Equiv (target i) (target j) then
    cases found : protocols.find? (fun protocol => !(protocol.agrees i j)) with
    | none =>
        exact .inl ⟨values, fun protocol listed => (protocol.agrees_iff i j).mp
          (true_of_negated_search_miss _ (List.find?_eq_none.mp found protocol listed))⟩
    | some protocol =>
        letI := protocol.decidableEq
        have permitted := List.mem_of_find?_eq_some found
        have bad := List.find?_some found
        let equal := fun cell : protocol.Transcript =>
          decide (QProb.Equiv ((protocol.law i).pmf cell) ((protocol.law j).pmf cell))
        cases witness : protocol.grid.cells.find? (fun cell => !equal cell) with
        | none =>
            have all : protocol.agrees i j = true :=
              List.all_eq_true.mpr (fun cell listed =>
                true_of_negated_search_miss _ (List.find?_eq_none.mp witness cell listed))
            simp only [all, Bool.not_true, Bool.false_eq_true] at bad
        | some cell =>
            have different : ¬ QProb.Equiv ((protocol.law i).pmf cell) ((protocol.law j).pmf cell) := by
              intro same
              have failed := List.find?_some witness
              simp only [equal, same, decide_true, Bool.not_true, Bool.false_eq_true] at failed
            exact .inr (.observation protocol permitted cell (List.mem_of_find?_eq_some witness) different)
  else exact .inr (.targetDiffers values)

end Thesis.Causality.CatalogueDesign
