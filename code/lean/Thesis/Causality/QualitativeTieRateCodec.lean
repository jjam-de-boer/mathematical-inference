import Thesis.Causality.QualitativeTieBinary
import Thesis.Causality.BoundedMonomialEquations

namespace Thesis.Causality.QualitativeTies
open Probability BitStream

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

/-- The first two bits encode malformed input, a tie crossing components,
a proof of infeasibility, or a rate certificate, in that order. Only the
certificate carries a payload. -/
def decideLocalBits (input : Bits) : Bits :=
  match ExplicitInstance.decode input with
  | none => [false, false]
  | some problem =>
    match problem.decideLocal with
    | none => [false, true]
    | some (.infeasible _) => [true, false]
    | some (.feasible rates _) => true :: true :: (RateTable.ofRates rates).encode

/-- Each tag is characterized against the original decoder and the checked
solver. In the successful case the decoded table itself satisfies every
tie under the row-mass formula. The urn theorem then supplies one common
game, whose evaluated ties include those under forced zero-support rows. -/
theorem decideLocalBits_spec (input : Bits) :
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
            (tie.right.massFromRows problem.toInstance.graph table.rates.rowMass tie.experiment)) := by
  cases parsed : ExplicitInstance.decode input with
  | none => rw [decideLocalBits, parsed]
  | some problem =>
    rw [decideLocalBits, parsed]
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

end Thesis.Causality.QualitativeTies
