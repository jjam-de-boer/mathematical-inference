import Thesis.Causality.QualitativeTieBinary
import Thesis.Causality.QualitativeTieLocalExecution
import Thesis.Causality.BoundedMonomialEquations

namespace Thesis.Causality.QualitativeTies
open Probability BitStream LocalTies

/-!
# Compact exact certificates for the local solver

A table has two true rates per vertex, in vertex order. The first rate is
for the false parent row, the second for the true parent row. Both are
retained even when a parent reading has zero observational mass because a
hard setting may use its row. Each number is sent as explicit binary digits
of its numerator and positive denominator. The interpreter reconstructs
the same fractions, without enumerating any positions in an urn.
-/

abbrev RateRow := BoundedRate × BoundedRate

structure RateTable (count : Nat) where
  rows : List RateRow
  complete : rows.length = count

def RateTable.ofRates (rates : Rates n) : RateTable n where
  rows := (List.finRange n).map fun node => (rates node false, rates node true)
  complete := by simp

def RateTable.rates (table : RateTable n) : Rates n := fun node row =>
  let entry := table.rows[node.val]'(table.complete.symm ▸ node.isLt)
  if row then entry.2 else entry.1

theorem RateTable.rates_ofRates (rates : Rates n) : (ofRates rates).rates = rates := by
  funext node row
  cases row <;> simp [RateTable.rates, ofRates]

private abbrev RateBits := BinaryNatural × BinaryNatural
private abbrev RowBits := RateBits × RateBits

private def rateBits (rate : BoundedRate) : RateBits :=
  (BinaryNatural.encode rate.val.num, BinaryNatural.encode rate.val.den)

private def rateOfBits (bits : RateBits) : Option BoundedRate :=
  let numerator := bits.1.decode
  let denominator := bits.2.decode
  if positive : 0 < denominator then
    if bounded : numerator ≤ denominator then
      some ⟨⟨numerator, denominator, positive⟩, by
        simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using bounded⟩
    else none
  else none

private theorem rateOfBits_rateBits (rate : BoundedRate) : rateOfBits (rateBits rate) = some rate := by
  unfold rateOfBits rateBits
  simp only [BinaryNatural.decode_encode]
  rw [dif_pos rate.val.den_pos]
  have fit : rate.val.num ≤ rate.val.den := by
    simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using rate.property
  rw [dif_pos fit]

private def rowBits (row : RateRow) : RowBits := (rateBits row.1, rateBits row.2)

private def rowOfBits (row : RowBits) : Option RateRow :=
  (rateOfBits row.1).bind fun first => (rateOfBits row.2).map fun second => (first, second)

private theorem rowOfBits_rowBits (row : RateRow) : rowOfBits (rowBits row) = some row := by
  rcases row with ⟨first, second⟩
  unfold rowOfBits rowBits
  dsimp only
  rw [rateOfBits_rateBits, Option.bind_some, rateOfBits_rateBits, Option.map_some]

private def tableCodec : Codec (List RowBits) :=
  let digits := Codec.bit.sequence
  let rat := digits.product digits
  (rat.product rat).sequence

private def reifyRows : List RowBits → Option (List RateRow)
  | [] => some []
  | head :: tail =>
    (rowOfBits head).bind fun row => (reifyRows tail).map (row :: ·)

private theorem reifyRows_map (rows : List RateRow) : reifyRows (rows.map rowBits) = some rows := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, reifyRows, rowOfBits_rowBits, Option.bind_some, ih, Option.map_some]

def RateTable.encode (table : RateTable n) : Bits := tableCodec.encode (table.rows.map rowBits)

def RateTable.decode (count : Nat) (bits : Bits) : Option (RateTable count) :=
  (tableCodec.decode bits).bind fun coded =>
    (reifyRows coded).bind fun rows =>
      if length : rows.length = count then some ⟨rows, length⟩ else none

theorem RateTable.decode_encode (table : RateTable n) : decode n table.encode = some table := by
  unfold decode encode
  rw [(tableCodec.decode_iff _ _).mpr rfl, Option.bind_some, reifyRows_map, Option.bind_some, dif_pos table.complete]

private def writeNumber (n : Nat) : Writer.Write :=
  let digits := BinaryNatural.encodeCounted n
  let field := Writer.binaryDigits digits.value
  ⟨field.value, digits.visits + field.visits + 2⟩

private theorem writeNumber_value (n : Nat) :
    (writeNumber n).value = Codec.bit.sequence.encode (BinaryNatural.encode n) := by
  simp only [writeNumber, Writer.binaryDigits_value, BinaryNatural.encodeCounted_value]
  rfl

private def writeRate (rate : UnitRate) : Writer.Write :=
  Writer.join (writeNumber rate.val.num) (writeNumber rate.val.den)

private theorem writeRate_value (rate : UnitRate) :
    (writeRate rate).value =
      (Codec.bit.sequence.product Codec.bit.sequence).encode (rateBits rate) := by
  simp only [writeRate, Writer.join_value, writeNumber_value, rateBits, Codec.product]

private def rateWriteCost (rate : UnitRate) : Nat :=
  let encoded := writeRate rate
  encoded.visits + 4 * encoded.value.length + 10

private def writeRow (witness : LocalWitnessRun problem) (node : Fin problem.count) : Writer.Write :=
  let low := witness.row node false
  let high := witness.row node true
  let joined := Writer.join (writeRate low.value) (writeRate high.value)
  ⟨joined.value, low.visits + high.visits + joined.visits + 2⟩

private theorem writeRow_value (witness : LocalWitnessRun problem) (node : Fin problem.count)
    (rates : Rates problem.count) (agreement : ∀ node bit, (witness.row node bit).value = rates node bit) :
    (writeRow witness node).value =
      ((Codec.bit.sequence.product Codec.bit.sequence).product
        (Codec.bit.sequence.product Codec.bit.sequence)).encode (rowBits (rates node false, rates node true)) := by
  simp only [writeRow, Writer.join_value, writeRate_value, agreement, rowBits, Codec.product]

private def writeWitness (witness : LocalWitnessRun problem) : Writer.Write :=
  let sites := Counted.finRange problem.count
  let written := Writer.sequence (writeRow witness) sites.value
  ⟨written.value, sites.visits + written.visits + 2⟩

private theorem sequence_map (item : β → Bits) (convert : α → β) (input : List α) :
    FiniteBinaryEncoding.sequence item (input.map convert) =
      FiniteBinaryEncoding.sequence (fun a => item (convert a)) input := by
  induction input with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, FiniteBinaryEncoding.sequence, ih]

private theorem writeWitness_value (witness : LocalWitnessRun problem) (rates : Rates problem.count)
    (agreement : ∀ node bit, (witness.row node bit).value = rates node bit) :
    (writeWitness witness).value = (RateTable.ofRates rates).encode := by
  simp only [writeWitness, Writer.sequence_value, Counted.finRange_value, RateTable.encode,
    RateTable.ofRates, List.map_map, tableCodec, Codec.sequence, sequence_map]
  apply congrArg (fun format => FiniteBinaryEncoding.sequence format (List.finRange problem.count))
  funext node
  exact writeRow_value witness node rates agreement

private theorem writeWitness_visits (witness : LocalWitnessRun problem) (cap fee : Nat)
    (access : ∀ node bit, (witness.row node bit).visits ≤ cap ∧ rateWriteCost (witness.row node bit).value ≤ fee) :
    (writeWitness witness).visits ≤ problem.count * (2 * cap + 2 * fee + 4) + 4 := by
  have metered := Writer.sequence_visits (writeRow witness) (Counted.finRange problem.count).value
    (2 * cap + 2 * fee) (by
      intro node _
      have l := access node false
      have h := access node true
      unfold rateWriteCost at l h
      dsimp only at l h
      simp only [writeRow, Writer.join_visits, Writer.join_value, List.length_append]
      simp only [Nat.mul_add]
      omega)
  rw [Counted.finRange_value, List.length_finRange] at metered
  simp only [writeWitness, Counted.finRange_visits, Counted.finRange_value, Nat.mul_add]
  simp only [Nat.mul_add] at metered
  rw [Nat.mul_comm problem.count 4]
  omega

/-- Decode once, run the checker, and serialize the verdict with exactly
the chosen rate table. In particular the last branch never constructs
tickets or visits cells of the semantic urn. -/
def decideLocalBitsCounted (input : Bits) : Writer.Write :=
  let decoded := ExplicitInstance.decodeCounted input
  match decoded.value with
  | none => ⟨[false, false], decoded.visits + 4⟩
  | some problem =>
    let checked := problem.decideLocalWitness
    match checked.value with
    | none => ⟨[false, true], decoded.visits + checked.visits + 5⟩
    | some answer =>
      match answer.result with
      | .infeasible _ => ⟨[true, false], decoded.visits + checked.visits + 5⟩
      | .feasible _ _ =>
        let output := writeWitness answer
        ⟨true :: true :: output.value, decoded.visits + checked.visits + output.visits + 6⟩

/-- The first two bits encode malformed input, a tie crossing components,
a proof of infeasibility, or a rate certificate, in that order. Only the
certificate carries a payload. -/
def decideLocalBits (input : Bits) : Bits := (decideLocalBitsCounted input).value

theorem decideLocalBits_eq (input : Bits) : decideLocalBits input =
    (match ExplicitInstance.decode input with
    | none => [false, false]
    | some problem =>
      match problem.decideLocal with
      | none => [false, true]
      | some (.infeasible _) => [true, false]
      | some (.feasible rates _) => true :: true :: (RateTable.ofRates rates).encode) := by
  unfold decideLocalBits decideLocalBitsCounted ExplicitInstance.decode
  dsimp only
  cases (ExplicitInstance.decodeCounted input).value with
  | none => rfl
  | some problem =>
    dsimp only
    rw [← problem.decideLocalWitness_result]
    cases seen : problem.decideLocalWitness.value with
    | none => rfl
    | some witness =>
      have agreement := witness.rowAgreement
      rw [Option.map_some]
      dsimp only
      cases status : witness.result with
      | infeasible _ => rfl
      | feasible rates valid =>
        rw [status] at agreement
        change true :: true :: (writeWitness witness).value = true :: true :: (RateTable.ofRates rates).encode
        rw [writeWitness_value witness rates agreement]

/-- Each tag is characterized against the original decoder and the checked
solver. In the successful case the decoded table itself satisfies every
tie under the row-mass formula. The urn theorem then supplies one common
game, whose evaluated ties include those under forced zero-support rows. -/
def LocalSerializedSpec (input : Bits) : Prop :=
    (match ExplicitInstance.decode input with
    | none => decideLocalBits input = [false, false]
    | some problem =>
      match problem.decideLocal with
      | none => decideLocalBits input = [false, true] ∧ problem.isLocal = false
      | some (.infeasible _) => decideLocalBits input = [true, false] ∧ ¬ problem.toInstance.Realizable
      | some (.feasible rates _) => ∃ table : RateTable problem.count,
          decideLocalBits input = true :: true :: table.encode ∧
          RateTable.decode problem.count table.encode = some table ∧
          table.rates = rates ∧
          ∀ tie ∈ problem.ties, QProb.Equiv
            (tie.left.massFromRows problem.toInstance.graph table.rates.rowMass tie.experiment)
            (tie.right.massFromRows problem.toInstance.graph table.rates.rowMass tie.experiment))

theorem decideLocalBits_spec (input : Bits) : LocalSerializedSpec input := by
  unfold LocalSerializedSpec
  cases parsed : ExplicitInstance.decode input with
  | none => rw [decideLocalBits_eq, parsed]
  | some problem =>
    rw [decideLocalBits_eq, parsed]
    dsimp only
    cases solved : problem.decideLocal with
    | none =>
      refine ⟨rfl, ?_⟩
      cases localFlag : problem.isLocal
      · rfl
      · rw [ExplicitInstance.decideLocal, dif_pos localFlag] at solved
        cases solved
    | some result =>
      cases result with
      | infeasible refutes => exact ⟨rfl, refutes⟩
      | feasible rates holds =>
        exact ⟨RateTable.ofRates rates, rfl, RateTable.decode_encode _, RateTable.rates_ofRates _,
          by rw [RateTable.rates_ofRates]; exact holds⟩

theorem RateTable.realizes (problem : ExplicitInstance) (table : RateTable problem.count)
    (satisfies : ∀ tie ∈ problem.ties, QProb.Equiv
      (tie.left.massFromRows problem.toInstance.graph table.rates.rowMass tie.experiment)
      (tie.right.massFromRows problem.toInstance.graph table.rates.rowMass tie.experiment)) :
    problem.toInstance.Realizable :=
  problem.toInstance.realizable_iff_rates.mpr ⟨table.rates, satisfies⟩


def localVisitBound (cap bits : Nat) : Nat :=
  ExplicitInstance.decodeVisitBound bits + (11 + bits * (2 * bits + 11) +
    bits * (bits * (3 * bits + 901) + cap + 496)) +
    (bits * (2 * (4 * bits + 5) + 2 * cap + 4) + 4) + 6

/-- The coefficient is a proof-only maximum over normalized component
inputs. It includes the kernel run and the largest rate-field write of
any kernel output. No enumeration of those inputs occurs in the local
solver, and the polynomial uses the original raw input length. -/
theorem decideLocalBitsCounted_visits :
    ∃ cap, ∀ input : Bits, (decideLocalBitsCounted input).visits ≤ localVisitBound cap input.length := by
  obtain ⟨cap, zero, normalized⟩ := component_execution_bound rateWriteCost
  refine ⟨cap, fun input => ?_⟩
  have decoded := ExplicitInstance.decodeCounted_visits input
  unfold decideLocalBitsCounted localVisitBound
  dsimp only
  cases found : (ExplicitInstance.decodeCounted input).value with
  | none =>
    change (ExplicitInstance.decodeCounted input).visits + 4 ≤ _
    omega
  | some problem =>
    dsimp only
    let n := input.length
    have same : input = problem.encode := (ExplicitInstance.decode_iff _ _).mp found
    have vertices := problem.vertices_le_bits
    have ties := problem.ties_le_bits
    rw [← ExplicitInstance.encode_length, ← same] at vertices ties
    change problem.count ≤ n at vertices
    change problem.ties.length ≤ n at ties
    have checking := problem.decideLocalWitness_visits cap (fun js => (normalized js).1)
    have mainScan : problem.ties.length * (2 * problem.count + 11) ≤ n * (2 * n + 11) :=
      Nat.mul_le_mul ties (Nat.add_le_add_right (Nat.mul_le_mul_left 2 vertices) _)
    have componentScan : problem.ties.length * (3 * problem.count + 901) ≤ n * (3 * n + 901) :=
      Nat.mul_le_mul ties (Nat.add_le_add_right (Nat.mul_le_mul_left 3 vertices) _)
    have everyComponent : problem.count * (problem.ties.length * (3 * problem.count + 901) + cap + 496) ≤
        n * (n * (3 * n + 901) + cap + 496) :=
      Nat.mul_le_mul vertices (Nat.add_le_add_right (Nat.add_le_add_right componentScan cap) _)
    have checkedWork : problem.decideLocalWitness.visits ≤
        11 + n * (2 * n + 11) + n * (n * (3 * n + 901) + cap + 496) := by omega
    change _ ≤ ExplicitInstance.decodeVisitBound input.length +
      (11 + n * (2 * n + 11) + n * (n * (3 * n + 901) + cap + 496)) +
      (n * (2 * (4 * n + 5) + 2 * cap + 4) + 4) + 6
    cases output : problem.decideLocalWitness.value with
    | none =>
      change (ExplicitInstance.decodeCounted input).visits + problem.decideLocalWitness.visits + 5 ≤ _
      omega
    | some witness =>
      dsimp only
      cases verdict : witness.result with
      | infeasible _ =>
        change (ExplicitInstance.decodeCounted input).visits + problem.decideLocalWitness.visits + 5 ≤ _
        omega
      | feasible rates valid =>
        have serialization := writeWitness_visits witness (4 * problem.count + 5) cap
          (fun node bit => problem.decideLocalWitness_rows _ cap zero (fun js => (normalized js).2) witness output node bit)
        change (writeWitness witness).visits ≤ problem.count * (2 * (4 * problem.count + 5) + 2 * cap + 4) + 4 at serialization
        have budget : problem.count * (2 * (4 * problem.count + 5) + 2 * cap + 4) ≤
            n * (2 * (4 * n + 5) + 2 * cap + 4) :=
          Nat.mul_le_mul vertices (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 4 vertices) 5)) _) _)
        change (ExplicitInstance.decodeCounted input).visits + problem.decideLocalWitness.visits +
          (writeWitness witness).visits + 6 ≤ _
        omega

end Thesis.Causality.QualitativeTies
