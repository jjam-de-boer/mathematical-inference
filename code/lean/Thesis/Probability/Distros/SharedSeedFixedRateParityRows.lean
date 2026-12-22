import Thesis.Probability.Distros.SharedSeedFixedRateCode
import Thesis.Probability.BitStreamWriter
import Thesis.Probability.Distros.FiniteGridMoments

/-!
# Literal even-parity rows

Only the free parity coordinates are enumerated. Each prefix remembers its
parity and is extended twice, once with each choice of free bit. Appending
the remembered parity then gives one accepted parity row per prefix.
The routine never generates the odd completions or enumerates words on
any of the ambient vertex, filler or gate coordinates.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream FiniteProduct

/-- Literal serialization in increasing coordinate order. -/
def rowOf {n : Nat} (w : Word n) : Bits := (List.finRange n).map w

theorem rowOf_length {n : Nat} (w : Word n) : (rowOf w).length = n := by
  simp [rowOf]

theorem rowOf_extend {n : Nat} (w : Word n) (b : Bool) :
    rowOf (extend (Value := fun _ => Bool) b w) = rowOf w ++ [b] := by
  simp [rowOf,List.finRange_succ_last,Function.comp_def,extend_castSucc,extend_last]

private def appendBit (b : Bool) (row : Bits × Bool) : Counted (Bits × Bool) :=
  let written := Counted.append row.1 [b]
  ⟨(written.value,Bool.xor row.2 b),written.visits+2⟩

private def partialRows : Nat → Counted (List (Bits × Bool))
  | 0 => ⟨[([],false)],2⟩
  | f+1 =>
    let earlier := partialRows f
    let lows := Counted.map (appendBit false) earlier.value
    let highs := Counted.map (appendBit true) earlier.value
    let combined := Counted.append lows.value highs.value
    ⟨combined.value,earlier.visits+lows.visits+highs.visits+combined.visits+4⟩

private theorem grid_step (f : Nat) :
    (ExchangeableCountEntropy.binaryGrid (f+1)).cells =
      ((ExchangeableCountEntropy.binaryGrid f).cells.map (extend (Value := fun _ => Bool) false)) ++
      ((ExchangeableCountEntropy.binaryGrid f).cells.map (extend (Value := fun _ => Bool) true)) := by
  let values (f : Nat) : Fin f → List Bool := fun _ => [false,true]
  change FiniteProduct.enumeration (f+1) (fun _ => Bool) (values (f+1)) =
    ((FiniteProduct.enumeration f (fun _ => Bool) (values f)).map (extend (Value := fun _ => Bool) false)) ++
    ((FiniteProduct.enumeration f (fun _ => Bool) (values f)).map (extend (Value := fun _ => Bool) true))
  rw [FiniteProduct.enumeration.eq_def]
  simp only [values,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem partialRows_value (f : Nat) :
    (partialRows f).value = (ExchangeableCountEntropy.binaryGrid f).cells.map
      (fun w => (rowOf w,Parity.odd w)) := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [partialRows,Counted.append_value,Counted.map_value,ih,grid_step,
      List.map_append,List.map_map,Function.comp_def,rowOf_extend,appendBit,Parity.odd_extend]

private theorem partialRows_length (f : Nat) : (partialRows f).value.length = 2^f := by
  rw [partialRows_value,List.length_map]
  simpa only [Parity.code,Parity.cells,List.length_map] using Parity.code_size f

/-- Block cost in terms of the free width and the actual number of
generated rows. This latter count is (M), the polynomially bounded
padding size selected by the graph-size constraints. -/
private theorem partialRows_visits (f : Nat) :
    (partialRows f).visits ≤ 2+16*(f+1)*2^f := by
  induction f with
  | zero => decide +kernel
  | succ f ih =>
    let prior := (partialRows f).value
    have size : prior.length = 2^f := partialRows_length f
    have pay (b : Bool) : (Counted.map (appendBit b) prior).visits ≤ 1+2^f*(2*f+5) := by
      have estimate := Counted.map_visits (appendBit b) prior (2*f+3) (fun v appears => by
        have seen : v ∈ (ExchangeableCountEntropy.binaryGrid f).cells.map
            (fun w => (rowOf w,Parity.odd w)) := partialRows_value f ▸ appears
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp seen
        simp only [appendBit,Counted.append_visits,rowOf_length]
        omega)
      simpa only [size] using estimate
    have merged : (Counted.append (Counted.map (appendBit false) prior).value
        (Counted.map (appendBit true) prior).value).visits = 2*2^f+1 := by
      simp only [Counted.append_visits,Counted.map_value,List.length_map,size]
    change (partialRows f).visits+(Counted.map (appendBit false) prior).visits+
      (Counted.map (appendBit true) prior).visits+
        (Counted.append (Counted.map (appendBit false) prior).value
          (Counted.map (appendBit true) prior).value).visits+4 ≤ _
    rw [merged,Nat.pow_succ]
    let p : Nat := 2^f
    have facts : 1 ≤ p := Nat.pow_pos (by decide)
    have allowances :
        16*(f+1)*p + (4*f+10)*p + 2*p + 7*p ≤ (32*(f+2))*p := by
      simpa only [Nat.add_mul] using
        (Nat.mul_le_mul_right p (show 16*(f+1)+(4*f+10)+2+7 ≤ 32*(f+2) by omega))
    have absorb := Nat.mul_le_mul_left 7 facts
    rw [Nat.mul_one] at absorb
    have pfalse := pay false
    have ptrue := pay true
    change (Counted.map (appendBit false) prior).visits ≤ 1 + p*(2*f+5) at pfalse
    change (Counted.map (appendBit true) prior).visits ≤ 1 + p*(2*f+5) at ptrue
    have pair : p*(2*f+5)+p*(2*f+5) = (4*f+10)*p := by
      rw [← Nat.mul_add, Nat.mul_comm p, show 2*f+5+(2*f+5) = 4*f+10 by omega]
    have shape : 16*(f+1+1)*(p*2) = 32*(f+2)*p := by
      change 16*(f+2)*(p*2) = (16*2)*(f+2)*p
      ac_rfl
    change (partialRows f).visits+_+_+(2*p+1)+4 ≤ 2+16*(f+1+1)*(p*2)
    rw [shape]
    change (partialRows f).visits ≤ 2+16*(f+1)*p at ih
    omega

/-- Produce each even row by emitting its single correct last bit. -/
def parityRows (free : Nat) : Counted (List Bits) :=
  let prefixes :=  partialRows free
  let completed := Counted.map (fun v => Counted.append v.1 [v.2]) prefixes.value
  ⟨completed.value,prefixes.visits+completed.visits+2⟩

theorem parityRows_value (free : Nat) :
    (parityRows free).value = (Parity.code free).grid.cells.map rowOf := by
  simp only [parityRows,Counted.map_value,partialRows_value,Parity.code,Parity.cells,
    List.map_map,Function.comp_def,Counted.append_value,Parity.complete,rowOf_extend]

theorem parityRows_visits (free : Nat) :
    (parityRows free).visits ≤ 5+16*(free+1)*2^free+2^free*(2*free+3) := by
  have work := Counted.map_visits (fun (v : Bits × Bool) => Counted.append v.1 [v.2])
    (partialRows free).value (2*free+1) (fun v appears => by
      rw [partialRows_value] at appears
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp appears
      rw [Counted.append_visits,rowOf_length]
      exact Nat.le_refl _)
  rw [partialRows_length] at work
  change _ ≤ 1+2^free*(2*free+3) at work
  have prefixCost := partialRows_visits free
  change _+_+2 ≤ _
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
