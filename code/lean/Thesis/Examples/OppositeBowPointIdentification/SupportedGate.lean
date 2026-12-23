import Thesis.Causality.OppositeBowParity
import Thesis.Examples.OppositeBowPointIdentification.EdgeModel

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Supported parity choices on the opposite-bow graph

Factual even parity makes the same Boolean value appear as A ⊕ B and
C ⊕ D. This value can read only the inputs on DA and BC. Finite tests
on the positive factor supports decide whether each input can change
it. If both can, every fitted mechanism induces one Boolean table and
the table also controls B at a forced A input.
-/

private def supportedValues (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :
    List (Supported original edge) :=
  ((grouped original).latent.valueEnumeration edge).filterMap fun value =>
    if present : (grouped original).factorSupport edge value = true then some ⟨value, present⟩
    else none

private theorem supportedValues_complete (original : ProjectedHiddenDAGModel graph) (edge : Fin 4)
    (value : Supported original edge) : value ∈ supportedValues original edge := by
  apply List.mem_filterMap.mpr
  refine ⟨value.val, (grouped original).latent.value_complete edge value.val, ?_⟩
  rw [dif_pos value.property]

private theorem supported_nonempty (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :
    Nonempty (Supported original edge) := by
  let factor := (grouped original).factor edge
  letI := (grouped original).latent.valueDecidableEq edge
  have full : factor.EventPositive topEvent := by
    change 0 < FiniteProbRecord.eventMass factor.atoms topEvent
    rw [FiniteProbRecord.eventMass_top, factor.total_mass]
    exact factor.den_pos
  obtain ⟨value, present, _⟩ := (factor.eventPositive_iff_exists_supported topEvent).mp full
  exact ⟨⟨value, present⟩⟩

/-- The shared factual parity either ignores DA, ignores BC while B
depends only on AB, or reduces to a two-input table. The last case
retains a formula for the equation of B for every parent setting. -/
theorem parityCases (original : ProjectedHiddenDAGModel graph)
    (zero : (original.model.observationalValue odd).num = 0) :
    ∃ (parity : Supported original 3 → Supported original 1 → Bool),
      (∀ (u : Supported original 0) (r : Supported original 3) (v : Supported original 1),
        Bool.xor (outputA original u.val r.val)
        (outputB original (outputA original u.val r.val) u.val v.val) = parity r v) ∧
      ((∃ fromBC : Supported original 1 → Bool, ∀ r v, parity r v = fromBC v) ∨
       (∃ (fromDA : Supported original 3 → Bool) (fromAB : Supported original 0 → Bool),
          (∀ r v, parity r v = fromDA r) ∧ ∀ (action : Bool) (u : Supported original 0) (v : Supported original 1),
            outputB original action u.val v.val = fromAB u) ∨
       ∃ (offset : Supported original 0 → Bool) (incoming : Supported original 3 → Bool)
         (outgoing : Supported original 1 → Bool) (gate : Bool → Bool → Bool),
           (∀ (u : Supported original 0) (r : Supported original 3), outputA original u.val r.val = Bool.xor (offset u) (incoming r)) ∧
           (∀ r v, parity r v = gate (incoming r) (outgoing v)) ∧
           (∀ (action : Bool) (u : Supported original 0) (v : Supported original 1),
            outputB original action u.val v.val =
             Bool.xor action (gate (Bool.xor (offset u) action) (outgoing v))) ∧
           (∃ v, gate false v ≠ gate true v) ∧ (∃ r, gate r false ≠ gate r true)) := by
  obtain ⟨baseU⟩ := supported_nonempty original 0
  obtain ⟨baseV⟩ := supported_nonempty original 1
  obtain ⟨baseW⟩ := supported_nonempty original 2
  obtain ⟨baseR⟩ := supported_nonempty original 3
  let a := fun (u : Supported original 0) (r : Supported original 3) => outputA original u.val r.val
  let b := fun action (u : Supported original 0) (v : Supported original 1) => outputB original action u.val v.val
  let c := fun (w : Supported original 2) (v : Supported original 1) => outputC original w.val v.val
  let d := fun action (w : Supported original 2) (r : Supported original 3) => outputD original action w.val r.val
  obtain ⟨parity, left, right⟩ := OppositeBowParity.commonParity a b c d baseU baseW
    (fun u v w r => supported_pairParity original zero u v w r)
  refine ⟨parity, left, ?_⟩
  rcases OppositeBowParity.incomingVariation (supportedValues original 3) (supportedValues original 1)
      (supportedValues_complete original 3) (supportedValues_complete original 1) parity baseR with
    ⟨highR, probeV, different⟩ | independentR
  · rcases OppositeBowParity.incomingVariation (supportedValues original 1) (supportedValues original 3)
        (supportedValues_complete original 1) (supportedValues_complete original 3)
        (fun v r => parity r v) baseV with ⟨highV, probeR, differentV⟩ | independentV
    · exact Or.inr (Or.inr (OppositeBowParity.twoInputGate a b c d parity left right baseU baseW
        ⟨baseR, highR, probeV, different⟩ ⟨baseV, highV, probeR, differentV⟩))
    · let rows := OppositeBowParity.incomingClasses a b parity left baseU baseR highR probeV different
      let fromAB := fun u => Bool.xor (rows.offset u) (parity baseR baseV)
      have separated : parity baseR baseV ≠ parity highR baseV := by
        intro same
        apply different
        exact (independentV probeV baseR).trans (same.trans (independentV probeV highR).symm)
      have cancels : ∀ (low high shift action : Bool), low ≠ high →
          Bool.xor action (if Bool.xor shift action then high else low) = Bool.xor shift low := by decide
      refine Or.inr (Or.inl ⟨fun r => parity r baseV, fromAB, fun r v => independentV v r, ?_⟩)
      intro action u v
      change b action u v = fromAB u
      rw [rows.child_eq, independentV v]
      have moved : parity (if Bool.xor (rows.offset u) action then highR else baseR) baseV =
          if Bool.xor (rows.offset u) action then parity highR baseV else parity baseR baseV := by
        cases Bool.xor (rows.offset u) action <;> rfl
      change Bool.xor action (parity (if Bool.xor (rows.offset u) action then highR else baseR) baseV) = fromAB u
      rw [moved]
      exact cancels _ _ _ _ separated
  · exact Or.inl ⟨parity baseR, independentR⟩

end Thesis.Causality.Examples.OppositeBowPointIdentification
