import Thesis.CausalTransport.CliqueDistrictNative

namespace Thesis.Causality.Examples.CliqueDistrictResponse

open Probability

/-!
# Two interleaved districts on a directed chain

The districts are {0, 2} and {1, 3}; each edge of 0 → 1 → 2 → 3 crosses
districts. The factual law assigns probability one to the all-false
assignment. Setting node 0 to true propagates through every district,
so the final node's true event changes from null to certain.
-/

private def signature : ObservedSignature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ value => by cases value <;> decide
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun first second => decide (first.val + 1 = second.val)
  directed_earlier := by
    intro first second edge
    have equal := of_decide_eq_true edge
    omega

private def owner (node : Fin signature.count) : Fin 2 :=
  ⟨node.val % 2, Nat.mod_lt _ (by decide)⟩

private def graph : ObservedGraph signature where
  bidirected := fun first second => decide (first ≠ second ∧ owner first = owner second)
  bidirected_symmetric := by
    intro _ _ present
    have both := of_decide_eq_true present
    exact decide_eq_true ⟨Ne.symm both.1, both.2.symm⟩
  bidirected_irreflexive := by
    intro _
    exact decide_eq_false fun present => present.1 rfl

private def districts : CliqueDistrictPartition graph :=
  ⟨2, owner, fun _ _ => decide_eq_true_iff⟩

private def copyRow (child : Fin signature.count) : SharedResponse.LocalTable signature child :=
  FiniteFunctionTable.tabulate (SharedResponse.parentWitness signature child) fun parents =>
    if first : child.val = 0 then false
    else
      let parent : Fin signature.count := ⟨child.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) child.isLt⟩
      parents parent (decide_eq_true (show (child.val - 1) + 1 = child.val by omega))

private def laws : districts.ResponseLaws :=
  fun _ => ⟨[(fun child _ => copyRow child, 1)], 1, Nat.zero_lt_one, rfl⟩

private def lastTrue : Event signature.Assignment := fun values => values ⟨3, by decide⟩
private def forceFirst : HardIntervention signature :=
  (HardIntervention.empty signature).set ⟨0, by decide⟩ true

theorem null_factual : ((districts.responseModel laws).observationalValue lastTrue).num = 0 := by
  decide +kernel

theorem intervention_crosses_districts :
    QProb.Equiv ((districts.nativeModel laws).interventionalValue forceFirst lastTrue) QProb.one :=
  QProb.equiv_trans (districts.nativeModel_interventionalValue laws forceFirst lastTrue) (by decide +kernel)

theorem native_laws_round_trip :
    let original := districts.asProjectedModel laws
    QProb.Equiv ((districts.asProjectedModel (districts.lawsOfNative original)).model.interventionalValue
      forceFirst lastTrue) QProb.one :=
  QProb.equiv_trans (districts.lawsOfNative_interventionalValue _ forceFirst lastTrue) intervention_crosses_districts

theorem factual_rows :
    ∀ reference node, districts.prefixRow laws (districts.responseModel laws).observationalDist reference node :=
  (districts.observationalFit_iff_prefixRows laws _).mp (fun _ => QProb.equiv_refl _)

/-- The reverse fitting implication retains a factual zero in the native
realization of any candidate satisfying the district-local rows. -/
theorem rows_force_factual_zero (candidate : districts.ResponseLaws)
    (rows : ∀ reference node, districts.prefixRow candidate
      (districts.responseModel laws).observationalDist reference node) :
    ((districts.nativeModel candidate).observationalValue lastTrue).num = 0 :=
  (QProb.equiv_num_zero_iff ((districts.nativeFit_iff_prefixRows candidate _).mpr rows lastTrue)).mpr null_factual

end Thesis.Causality.Examples.CliqueDistrictResponse
