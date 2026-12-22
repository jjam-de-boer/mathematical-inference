import Thesis.Probability.Distros.SharedSeedFixedRateParityRows
import Thesis.Probability.Distros.SharedSeedFrontierWordGraph
import Thesis.Probability.CountedFractions

/-!
# Assembling the explicit fixed-budget codebook

The row generator takes the already counted layout and upper-triangle
edge list. The edge block writes only the two selected vertex coordinates.
The filler block writes a single run of ones in each half, at independently
calculated offsets. Each row emits a last zero, which is the thinning bit
used in the all-seed theorem. The generator constructs the accepted rows
directly and charges each append of their bits.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open MotzkinStraus BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

theorem rowOf_join {l r : Nat} (x : Word l) (y : Word r) :
    rowOf (join x y) = rowOf x ++ rowOf y := by
  apply List.ext_getElem
  · simp [rowOf_length]
  · intro i left right
    have span : i < l+r := by simpa only [rowOf_length] using left
    by_cases inside : i < l
    · have fits : i < (rowOf x).length := by simpa only [rowOf_length]
      rw [List.getElem_append_left fits]
      simp only [rowOf,List.getElem_map,List.getElem_finRange,Fin.val_cast]
      change join x y ((⟨i,inside⟩ : Fin l).castAdd r) = x ⟨i,inside⟩
      exact join_left x y _
    · have past : (rowOf x).length ≤ i := by rw [rowOf_length]; omega
      rw [List.getElem_append_right past]
      simp only [rowOf,List.getElem_map,List.getElem_finRange,List.length_map,List.length_finRange]
      have h : i-l < r := by omega
      have index : (⟨i,span⟩ : Fin (l+r)) = Fin.natAdd l (⟨i-l,h⟩ : Fin r) :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      exact (congrArg (join x y) index).trans (join_right x y _)

theorem rowOf_zero (n : Nat) :
    rowOf (GraphCode.zeroWord : Word n) = List.replicate n false := by
  apply List.ext_getElem
  · simp [rowOf_length]
  · intro i left right
    simp only [rowOf,List.getElem_map,GraphCode.zeroWord,List.getElem_replicate]

private def zeros (n : Nat) : Writer.Write := Writer.replicate n false

private def withParity (n width : Nat) (bits : Bits) : Writer.Write :=
  Writer.join (Writer.join (Writer.join ⟨bits,0⟩ (zeros n)) (zeros width)) (zeros 1)

private def withEdge (indices : List (Fin n)) (width free : Nat) (p : Fin n × Fin n) : Writer.Write :=
  Writer.join (Writer.join (Writer.join (zeros (free+1))
    (wordBits indices (GraphCode.pairWord p.1 p.2))) (zeros width)) (zeros 1)

/-- The filler is written in three runs in each half, without computing
a quotient for every coordinate. -/
private def maskHalf (count height j : Nat) : Writer.Write :=
  let pre := Scalar.natMul j height
  let rest := Scalar.natSub count (j+1)
  let post := Scalar.natMul rest.value height
  let mask := Writer.join (zeros pre.value) (Writer.join (Writer.replicate height true) (zeros post.value))
  ⟨mask.value,mask.visits+pre.visits+rest.visits+post.visits+3⟩

private def withFiller (n count height free j : Nat) : Writer.Write :=
  let half := maskHalf count height j
  let pair := Writer.join half ⟨half.value,0⟩
  Writer.join (Writer.join (Writer.join (zeros (free+1)) (zeros n)) pair) (zeros 1)

private theorem maskHalf_value (graph : Graph (Fin n)) (j : Fin (fillerCount graph)) :
    (maskHalf (fillerCount graph) (fillerHalf graph) j.val).value = rowOf (fillerMask graph j) := by
  let h := fillerHalf graph
  let count := fillerCount graph
  let earlier := j.val*h
  let suffix := (count-(j.val+1))*h
  have hp : 0 < h := fillerHalf_pos graph
  have jc := j.isLt
  have cover : earlier+h+suffix = fillerWidth graph := by
    change j.val*h+h+(count-(j.val+1))*h = count*h
    calc
      j.val*h+h+(count-(j.val+1))*h = (j.val+1+(count-(j.val+1)))*h := by
        simp only [Nat.add_mul,Nat.one_mul]
      _ = count*h := by rw [show j.val+1+(count-(j.val+1)) = count by omega]
  simp only [maskHalf,Scalar.natMul,Scalar.natSub,zeros,Writer.join_value,Writer.replicate_value]
  change List.replicate earlier false ++ (List.replicate h true ++ List.replicate suffix false) = _
  apply List.ext_getElem
  · simpa only [List.length_append,List.length_replicate,rowOf_length,Nat.add_assoc] using
      (show earlier+(h+suffix) = fillerWidth graph by omega)
  · intro i left right
    have fit : i < fillerWidth graph := by simpa only [rowOf_length] using right
    simp only [rowOf,List.getElem_map,List.getElem_finRange,Fin.val_cast,fillerMask]
    by_cases early : i < earlier
    · have first : i < (List.replicate earlier false).length := by simpa
      rw [List.getElem_append_left first,List.getElem_replicate]
      have below : i/h < j.val := (Nat.div_lt_iff_lt_mul hp).mpr early
      rw [decide_eq_false (show ¬ i/h = j.val by omega)]
    · have later : (List.replicate earlier false).length ≤ i := by simp; omega
      rw [List.getElem_append_right later]
      simp only [List.length_replicate]
      by_cases marked : i-earlier < h
      · have second : i-earlier < (List.replicate h true).length := by simpa
        rw [List.getElem_append_left second,List.getElem_replicate]
        have lo : j.val ≤ i/h := (Nat.le_div_iff_mul_le hp).mpr (by omega)
        have hi : i/h < j.val+1 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.add_mul,Nat.one_mul]; omega)
        rw [decide_eq_true (show i/h = j.val by omega)]
      · have after : (List.replicate h true).length ≤ i-earlier := by simp; omega
        rw [List.getElem_append_right after,List.getElem_replicate]
        have lo : j.val+1 ≤ i/h := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.add_mul,Nat.one_mul]; omega)
        rw [decide_eq_false (show ¬ i/h = j.val by omega)]

/-- Construct the explicit accepted rows with the layout quantities
already supplied by the counted size computation. -/
def buildRows (n free fillers height width : Nat) (edges : List (Fin n × Fin n)) : Counted (List Bits) :=
  let parity := parityRows free
  let a := Counted.map (withParity n width) parity.value
  let indices := Counted.finRange n
  let b := Counted.map (withEdge indices.value width free) edges
  let labels := Counted.finRange fillers
  let c := Counted.map (fun j => withFiller n fillers height free j.val) labels.value
  let last := Counted.append b.value c.value
  let all := Counted.append a.value last.value
  ⟨all.value,parity.visits+a.visits+indices.visits+b.visits+labels.visits+c.visits+
    last.visits+all.visits+6⟩

/-- The measured generator serializes the precise Lean codebook used in
the witness and all-seed converse. It preserves row order as well as
each individual bit. -/
theorem buildRows_value (graph : Graph (Fin n)) :
    (buildRows n (parityFree graph) (fillerCount graph) (fillerHalf graph)
      (fillerWidth graph+fillerWidth graph) (GraphCode.edges graph)).value =
      (code graph).grid.cells.map rowOf := by
  change _ = (words graph).map rowOf
  rw [words]
  simp only [buildRows,Counted.append_value,Counted.map_value,Counted.finRange_value,
    parityRows_value,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  congr 2
  · funext w
    simp only [withParity,Writer.join_value,zeros,Writer.replicate_value,parityWord,dimension,rowOf_join,rowOf_zero,List.append_assoc]
  · apply List.map_congr_left
    intro p _
    simp only [withEdge,Writer.join_value,zeros,Writer.replicate_value,edgeWord,dimension,rowOf_join,rowOf_zero,
      wordBits_value,List.append_assoc]
    rfl
  · apply List.map_congr_left
    intro j _
    simp only [withFiller,Writer.join_value,zeros,Writer.replicate_value,fillerWord,dimension,rowOf_join,rowOf_zero,
      maskHalf_value graph j,List.append_assoc]

/-- A common polynomial charge for writing any one literal row. -/
def rowWriterBound (B : Nat) : Nat := 3 * tariff (2*B+2) + 60*((B+1)^2) + 60

private theorem productCap (B a b : Nat) (ha : a ≤ B) (hb : b ≤ B) :
    a*b ≤ (B+1)^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_trans ha (Nat.le_succ _)) (Nat.le_trans hb (Nat.le_succ _))

private theorem baseCap (B : Nat) : B ≤ (B+1)^2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem parityWrite_visits (B n width f : Nat) (bits : Bits)
    (hn : n ≤ B) (hw : width ≤ B) (hf : f ≤ B) (hb : bits.length = f+1) :
    (withParity n width bits).visits ≤ rowWriterBound B := by
  have cap := baseCap B
  simp only [withParity,Writer.join_visits,Writer.join_value,zeros,Writer.replicate_value,
    Writer.replicate_visits,List.length_append,List.length_replicate,hb,rowWriterBound]
  omega

set_option maxHeartbeats 650000 in
private theorem edgeWrite_visits (B n width f : Nat) (indices : List (Fin n)) (p : Fin n × Fin n)
    (hn : indices.length ≤ B) (hw : width ≤ B) (hf : f ≤ B) :
    (withEdge indices width f p).visits ≤ rowWriterBound B := by
  let w := wordBits indices (GraphCode.pairWord p.1 p.2)
  have length : w.value.length = indices.length := by simp only [w,wordBits_value,List.length_map]
  have cost : w.visits ≤ 1+indices.length*6 := wordBits_visits ..
  have cap := baseCap B
  simp only [withEdge,Writer.join_visits,Writer.join_value,zeros,Writer.replicate_value,
    Writer.replicate_visits,List.length_append,List.length_replicate]
  change (f+1+1)+w.visits+2*(f+1)+2+(width+1)+2*(f+1+w.value.length)+2+
    (1+1)+2*(f+1+w.value.length+width)+2 ≤ _
  rw [length]
  unfold rowWriterBound
  omega

private theorem maskHalf_bound (B count height j : Nat) (hc : count ≤ B) (hh : height ≤ B) (hj : j ≤ B) :
    (maskHalf count height j).value.length ≤ 3*(B+1)^2 ∧
    (maskHalf count height j).visits ≤ 3*tariff (2*B+2)+7*(B+1)^2+10 := by
  have clip : count-(j+1) ≤ count := Nat.sub_le ..
  have first := productCap B j height hj hh
  have last := productCap B (count-(j+1)) height (Nat.le_trans clip hc) hh
  have short := Nat.le_trans hh (baseCap B)
  have p := Formula.tariff_mono (show j+height+1 ≤ 2*B+2 by omega)
  have q := Formula.tariff_mono (show count+(j+1)+1 ≤ 2*B+2 by omega)
  have r := Formula.tariff_mono (show count-(j+1)+height+1 ≤ 2*B+2 by omega)
  simp only [maskHalf,zeros,Scalar.natMul,Scalar.natSub,Writer.join_visits,Writer.join_value,
    Writer.replicate_visits,Writer.replicate_value,List.length_append,List.length_replicate]
  constructor <;> omega

private theorem fillerWrite_visits (B n count height f j : Nat) (hn : n ≤ B)
    (hc : count ≤ B) (hh : height ≤ B) (hf : f ≤ B) (hj : j ≤ B) :
    (withFiller n count height f j).visits ≤ rowWriterBound B := by
  obtain ⟨len,visits⟩ := maskHalf_bound B count height j hc hh hj
  have cap := baseCap B
  simp only [withFiller,Writer.join_visits,Writer.join_value,zeros,Writer.replicate_visits,
    Writer.replicate_value,List.length_append,List.length_replicate,rowWriterBound]
  omega

/-- Count all generated rows, all counted lookups and all appended
copies. The caller supplies one bound on the explicit layout fields. -/
def buildRowsBound (B : Nat) : Nat :=
  (5+16*(B+1)*B+B*(2*B+3))+3*(1+B*(rowWriterBound B+2))+2*(4*B+1)+2*(2*B+1)+6

set_option maxHeartbeats 850000 in
theorem buildRows_visits (n free fillers height width : Nat) (edges : List (Fin n × Fin n)) (B : Nat)
    (hn : n ≤ B) (hf : free ≤ B) (hg : fillers ≤ B) (hh : height ≤ B) (hw : width ≤ B)
    (he : edges.length ≤ B) (hp : 2^free ≤ B) :
    (buildRows n free fillers height width edges).visits ≤ buildRowsBound B := by
  let p := (parityRows free).value
  let idx := (Counted.finRange n).value
  let fs := (Counted.finRange fillers).value
  have plen : p.length = 2^free := by simp only [p,parityRows_value,List.length_map,Parity.code_size]
  have ilen : idx.length = n := by simp only [idx,Counted.finRange_value,List.length_finRange]
  have flen : fs.length = fillers := by simp only [fs,Counted.finRange_value,List.length_finRange]
  have parityFits (row : Bits) (seen : row ∈ p) : row.length = free+1 := by
    change row ∈ (parityRows free).value at seen
    rw [parityRows_value] at seen
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp seen
    exact rowOf_length w
  have aCost := Counted.map_visits (withParity n width) p (rowWriterBound B)
    (fun row seen => parityWrite_visits B n width free row hn hw hf (parityFits row seen))
  have bCost := Counted.map_visits (withEdge idx width free) edges (rowWriterBound B)
    (fun cell _ => edgeWrite_visits B n width free idx cell (by omega) hw hf)
  have cCost := Counted.map_visits (fun (j : Fin fillers) => withFiller n fillers height free j.val) fs (rowWriterBound B)
    (fun j _ => fillerWrite_visits B n fillers height free j.val hn hg hh hf (Nat.le_trans (Nat.le_of_lt j.isLt) hg))
  rw [plen] at aCost
  rw [flen] at cCost
  let row := rowWriterBound B + 2
  have paidA := Nat.le_trans aCost (Nat.add_le_add_left (Nat.mul_le_mul_right row hp) 1)
  have paidB := Nat.le_trans bCost (Nat.add_le_add_left (Nat.mul_le_mul_right row he) 1)
  have paidC := Nat.le_trans cCost (Nat.add_le_add_left (Nat.mul_le_mul_right row hg) 1)
  have growA := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hf 1)) hp
  have growB := Nat.mul_le_mul hp (show 2*free+3 ≤ 2*B+3 by omega)
  have measure := parityRows_visits free
  let A := (Counted.map (withParity n width) p)
  let C := (Counted.map (fun (j : Fin fillers) => withFiller n fillers height free j.val) fs)
  let E := (Counted.map (withEdge idx width free) edges)
  have appendE : (Counted.append E.value C.value).visits = 2*edges.length+1 := by
    simp only [E,Counted.append_visits,Counted.map_value,List.length_map]
  have appendA : (Counted.append A.value (Counted.append E.value C.value).value).visits = 2*2^free+1 := by
    simp only [A,Counted.append_visits,Counted.map_value,List.length_map,plen]
  change (parityRows free).visits+A.visits+(Counted.finRange n).visits+E.visits+
    (Counted.finRange fillers).visits+C.visits+(Counted.append E.value C.value).visits+
    (Counted.append A.value (Counted.append E.value C.value).value).visits+6 ≤ _
  rw [appendE,appendA,Counted.finRange_visits,Counted.finRange_visits]
  change A.visits ≤ 1+B*row at paidA
  change E.visits ≤ 1+B*row at paidB
  change C.visits ≤ 1+B*row at paidC
  unfold buildRowsBound
  change _ ≤ (5+16*(B+1)*B+B*(2*B+3))+3*(1+B*row)+2*(4*B+1)+2*(2*B+1)+6
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
