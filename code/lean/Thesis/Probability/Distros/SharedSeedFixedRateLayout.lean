import Thesis.Probability.Distros.SharedSeedFixedRateCode
import Thesis.Probability.CountedFractions
import Thesis.Probability.FrontierWordArithmetic

/-!
# Counted arithmetic for the fixed-rejection layout

Only small structural quantities are decoded as natural loop counts.
The sixths in the radius constraints use a running remainder in six
states. The number of rounds is bounded by the polynomial input
magnitudes of those constraints. The dyadic size uses a binary digit
count and a succession of charged doublings. These are the size
computations used by the row writer and numerical threshold, so their
cost is distinct from the output-length estimate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord

private def sixthState : Nat → Counted (Nat × Fin 6)
  | 0 => ⟨(0,0),1⟩
  | input+1 =>
    let before := sixthState input
    let quotient := before.value.1
    let r := before.value.2
    if next : r.val+1 < 6 then
      ⟨(quotient,⟨r.val+1,next⟩),before.visits+7⟩
    else
      let increased := Scalar.natAdd quotient 1
      ⟨(increased.value,0),before.visits+increased.visits+7⟩

private theorem sixthState_value (input : Nat) :
    6*(sixthState input).value.1+(sixthState input).value.2.val = input := by
  induction input with
  | zero => rfl
  | succ input ih =>
    simp only [sixthState]
    split
    · simp only
      omega
    · rename_i saturated
      have bounded := (sixthState input).value.2.isLt
      simp only [Scalar.natAdd,Fin.val_zero,Nat.mul_add,Nat.mul_one,Nat.add_zero]
      omega

private theorem sixthState_visits (input : Nat) :
    (sixthState input).visits ≤ 1+input*(tariff (input+2)+7) := by
  induction input with
  | zero => decide +kernel
  | succ input ih =>
    have quantity := sixthState_value input
    have oldBound := Formula.tariff_mono (show input+2 ≤ input+1+2 by omega)
    have previous := Nat.mul_le_mul_left input
      (Nat.add_le_add_right oldBound 7)
    have update := Formula.tariff_mono
      (show (sixthState input).value.1+1+1 ≤ input+1+2 by omega)
    simp only [sixthState]
    split
    · change (sixthState input).visits+7 ≤ _
      rw [Nat.succ_mul]
      omega
    · change (sixthState input).visits+tariff ((sixthState input).value.1+1+1)+7 ≤ _
      rw [Nat.succ_mul]
      omega

/-- Counted division by six for the small radius numerators. -/
def sixth (input : Nat) : Counted Nat :=
  let work := sixthState input
  ⟨work.value.1,work.visits+1⟩

theorem sixth_value (input : Nat) : (sixth input).value = input/6 := by
  let q := (sixthState input).value.1
  let r := (sixthState input).value.2
  have work : 6*q+r.val = input := sixthState_value input
  have bound : r.val < 6 := r.isLt
  have lower : q ≤ input/6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have upper : input/6 < q+1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  change q = _
  omega

theorem sixth_visits (input : Nat) :
    (sixth input).visits ≤ 2+input*(tariff (input+2)+7) := by
  have cost := sixthState_visits input
  change (sixthState input).visits+1 ≤ _
  omega

/-- Maximum on small naturals through their original binary strings. -/
def smallMax (a b : Nat) : Counted Nat :=
  let w := BinaryNatural.encodeCounted a
  let v := BinaryNatural.encodeCounted b
  let result := order w.value v.value
  ⟨if result.value == .gt then a else b,w.visits+v.visits+result.visits+3⟩

theorem smallMax_value (a b : Nat) : (smallMax a b).value = max a b := by
  simp only [smallMax,BinaryNatural.encodeCounted_value,order_value,BinaryNatural.decode_encode]
  by_cases higher : b < a
  · rw [Nat.compare_eq_gt.mpr higher,BEq.rfl,Nat.max_eq_left (Nat.le_of_lt higher)]
    rfl
  · have lower : a ≤ b := by omega
    rw [Nat.max_eq_right lower]
    cases h : compare a b with
    | lt => rfl
    | eq => rfl
    | gt => exact False.elim (higher (Nat.compare_eq_gt.mp h))

theorem smallMax_visits (a b : Nat) : (smallMax a b).visits ≤ 11*(a+b)+6 := by
  have xv := BinaryNatural.encode_length_le a
  have yv := BinaryNatural.encode_length_le b
  have loop := order_visits (BinaryNatural.encode a) (BinaryNatural.encode b)
  simp only [smallMax,BinaryNatural.encodeCounted_value,BinaryNatural.encodeCounted_visits]
  omega

/-- Compute the base-two size by constructing and counting binary digits. -/
def binaryLog2 (input : Nat) : Counted Nat :=
  let bits := BinaryNatural.encodeCounted input
  let width := Scalar.log2Digits bits.value
  ⟨width.value,bits.visits+width.visits+2⟩

theorem binaryLog2_value (input : Nat) : (binaryLog2 input).value = input.log2 := by
  simp only [binaryLog2,BinaryNatural.encodeCounted_value,(Scalar.log2Digits_execution input).1]

theorem binaryLog2_visits (input : Nat) : (binaryLog2 input).visits ≤ 7*input+6 := by
  have fits := BinaryNatural.encode_length_le input
  simp only [binaryLog2,Scalar.log2Digits,BinaryNatural.encodeCounted_value,
    BinaryNatural.encodeCounted_visits,Counted.length_visits]
  omega

/-- Charged doubling, used for the least power and for the shared
logarithm denominator. The magnitude bound is only needed for callers
whose requested exponent grows logarithmically in input size. -/
def powerTwo : Nat → Counted Nat
  | 0 => ⟨1,1⟩
  | exponent+1 =>
    let preceding := powerTwo exponent
    let doubled := Scalar.natMul preceding.value 2
    ⟨doubled.value,preceding.visits+doubled.visits+2⟩

theorem powerTwo_value (exponent : Nat) : (powerTwo exponent).value = 2^exponent := by
  induction exponent with
  | zero => rfl
  | succ j ih => simp only [powerTwo,Scalar.natMul,ih,Nat.pow_succ]

theorem powerTwo_visits (exponent : Nat) :
    (powerTwo exponent).visits ≤ 1+exponent*(tariff (2^exponent+3)+2) := by
  induction exponent with
  | zero => decide +kernel
  | succ j ih =>
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ j+1 by omega)
    have increase := Formula.tariff_mono (Nat.add_le_add_right u 3)
    have old := Nat.mul_le_mul_left j (Nat.add_le_add_right increase 2)
    simp only [powerTwo,powerTwo_value,Scalar.natMul]
    rw [show 2^j+2+1 = 2^j+3 by omega,Nat.succ_mul]
    omega

/-- The selected layout fields used by the row writer. -/
structure Layout where
  free : Nat
  anchor : Nat
  total : Nat
  fillers : Nat
  half : Nat
  span : Nat

private def minimumCounted (n m : Nat) : Counted Nat :=
  let e1 := Scalar.natAdd m 5
  let e2 := Scalar.natMul 200 e1.value
  let e3 := Scalar.natAdd e2.value 2
  let r := sixth e3.value
  let v1 := Scalar.natMul 768 n
  let v2 := Scalar.natMul v1.value n
  let v3 := Scalar.natAdd v2.value 2
  let s := sixth v3.value
  let limits := smallMax r.value s.value
  let edges := smallMax 1 m
  let both := smallMax edges.value limits.value
  ⟨both.value,e1.visits+e2.visits+e3.visits+r.visits+v1.visits+v2.visits+v3.visits+s.visits+
    limits.visits+edges.visits+both.visits+9⟩

private theorem minimumCounted_value (n m : Nat) : (minimumCounted n m).value = minimumSize n m := by
  simp only [minimumCounted,Scalar.natAdd,Scalar.natMul,sixth_value,smallMax_value,minimumSize]

/-- Compute the least admissible dyadic codebook padding, then all
remaining layout fields. The selector checks its only boundary case
explicitly, namely that a minimum of one needs a zero exponent. -/
def measuredLayout (n m : Nat) : Counted Layout :=
  let minimum := minimumCounted n m
  let delta := Scalar.natSub minimum.value 1
  let digits := binaryLog2 delta.value
  let bump := Scalar.natAdd digits.value 1
  let free := if minimum.value = 1 then 0 else bump.value
  let anchor := powerTwo free
  let twice := Scalar.natMul 2 anchor.value
  let total := Scalar.natAdd twice.value 1
  let pad := Scalar.natAdd anchor.value 1
  let fillers := Scalar.natSub pad.value m
  let before := Scalar.natSub total.value 1
  let lg := binaryLog2 before.value
  let grew := Scalar.natAdd lg.value 1
  let half := Scalar.natMul 12 grew.value
  let side := Scalar.natMul fillers.value half.value
  let span := Scalar.natAdd side.value side.value
  ⟨⟨free,anchor.value,total.value,fillers.value,half.value,span.value⟩,
    minimum.visits+delta.visits+digits.visits+bump.visits+tariff (minimum.value+1)+anchor.visits+
    twice.visits+total.visits+pad.visits+fillers.visits+before.visits+lg.visits+grew.visits+
    half.visits+side.visits+span.visits+18⟩

/-- The measured fields coincide with the analytic construction. -/
theorem measuredLayout_value {n : Nat} (graph : MotzkinStraus.Graph (Fin n)) :
    (measuredLayout n (edgeCount graph)).value =
      ⟨parityFree graph,anchorCount graph,codeSize graph,fillerCount graph,fillerHalf graph,
        fillerWidth graph+fillerWidth graph⟩ := by
  simp only [measuredLayout,minimumCounted_value,Scalar.natSub,Scalar.natAdd,Scalar.natMul,
    binaryLog2_value,powerTwo_value]
  rfl

/-- The scan bounds (n) and (m) by simple polynomials in the
original vertex count. This cap also dominates both radius numerators. -/
def layoutInputBound (n : Nat) : Nat := 2048*(n+1)^2

/-- All fields used by the row generator are bounded on a wider scale,
because the filler span multiplies the number and width of blocks. -/
def layoutWidthBound (U : Nat) : Nat := 512*(U+1)^2

private def minimumBound (U : Nat) : Nat :=
  let step := tariff (2*U+3)
  6*step+2*(2+U*(step+7))+3*(22*U+6)+9

private theorem minimumCounted_visits (n m U : Nat) (hu : 768 ≤ U) (hn : n ≤ U) (hm : m ≤ U)
    (edges : 200*(m+5)+2 ≤ U) (vertices : 768*n*n+2 ≤ U) :
    (minimumCounted n m).visits ≤ minimumBound U := by
  let X := 200*(m+5)+2
  let Y := 768*n*n+2
  let T := tariff (2*U+3)
  have ex : X ≤ U := edges
  have ey : Y ≤ U := vertices
  have front : 768*n ≤ U := by
    cases n with
    | zero => simp
    | succ n =>
      have enlarge := Nat.le_mul_of_pos_right (768*(n+1)) (Nat.zero_lt_succ n)
      exact Nat.le_trans enlarge (Nat.le_trans (Nat.le_add_right _ 2) vertices)
  have e1 := Formula.tariff_mono (show m+5+1 ≤ 2*U+3 by unfold X at ex; omega)
  have e2 := Formula.tariff_mono (show 200+(m+5)+1 ≤ 2*U+3 by unfold X at ex; omega)
  have e3 := Formula.tariff_mono (show 200*(m+5)+2+1 ≤ 2*U+3 by unfold X at ex; omega)
  have v1 := Formula.tariff_mono (show 768+n+1 ≤ 2*U+3 by omega)
  have v2 := Formula.tariff_mono (show 768*n+n+1 ≤ 2*U+3 by omega)
  have v3 := Formula.tariff_mono (show 768*n*n+2+1 ≤ 2*U+3 by unfold Y at ey; omega)
  have paySix (value : Nat) (cap : value ≤ U) : (sixth value).visits ≤ 2+U*(T+7) := by
    refine Nat.le_trans (sixth_visits value) (Nat.add_le_add_left ?_ 2)
    exact Nat.mul_le_mul cap (Nat.add_le_add_right
      (Formula.tariff_mono (show value+2 ≤ 2*U+3 by omega)) 7)
  have r := paySix X ex
  have s := paySix Y ey
  have divCap (v : Nat) (cap : v ≤ U) : (sixth v).value ≤ U := by
    rw [sixth_value]
    exact Nat.le_trans (Nat.div_le_self _ _) cap
  have payMax (a b : Nat) (al : a ≤ U) (bl : b ≤ U) : (smallMax a b).visits ≤ 22*U+6 := by
    have bill := smallMax_visits a b
    omega
  have l := payMax (sixth X).value (sixth Y).value (divCap X ex) (divCap Y ey)
  have e := payMax 1 m (by omega) hm
  have maxCap (a b : Nat) (al : a ≤ U) (bl : b ≤ U) : (smallMax a b).value ≤ U := by
    rw [smallMax_value,Nat.max_le]
    exact ⟨al,bl⟩
  have both := payMax (smallMax 1 m).value (smallMax (sixth X).value (sixth Y).value).value
    (maxCap 1 m (by omega) hm) (maxCap _ _ (divCap X ex) (divCap Y ey))
  change tariff (m+5+1)+tariff (200+(m+5)+1)+tariff (200*(m+5)+2+1)+(sixth X).visits+
    tariff (768+n+1)+tariff (768*n+n+1)+tariff (768*n*n+2+1)+(sixth Y).visits+
    (smallMax (sixth X).value (sixth Y).value).visits+(smallMax 1 m).visits+
    (smallMax (smallMax 1 m).value (smallMax (sixth X).value (sixth Y).value).value).visits+9 ≤ _
  unfold minimumBound
  change _ ≤ 6*T+2*(2+U*(T+7))+3*(22*U+6)+9
  change tariff (m+5+1) ≤ T at e1
  change tariff (200+(m+5)+1) ≤ T at e2
  change tariff (200*(m+5)+2+1) ≤ T at e3
  change tariff (768+n+1) ≤ T at v1
  change tariff (768*n+n+1) ≤ T at v2
  change tariff (768*n*n+2+1) ≤ T at v3
  omega

/-- Plain polynomial in the radius-expression magnitudes. This covers
the actual size computation including both divisions and every charged
doubling. -/
def measuredLayoutBound (U : Nat) : Nat :=
  let V := layoutWidthBound U
  let T := tariff (2*V+3)
  minimumBound U+1+V*(T+2)+15*T+14*V+40

set_option maxHeartbeats 850000 in
/-- A common conservative bound for all literal layout fields and the
clock of their constructor. The graph scan supplies the edge-count cap. -/
theorem measuredLayout_bounds (n m U : Nat) (hu : 768 ≤ U) (hn : n ≤ U) (hm : m ≤ U)
    (edges : 200*(m+5)+2 ≤ U) (vertices : 768*n*n+2 ≤ U) :
    let V := layoutWidthBound U
    let out := (measuredLayout n m).value
    (measuredLayout n m).visits ≤ measuredLayoutBound U ∧
      out.free ≤ V ∧ out.anchor ≤ V ∧ out.total ≤ V ∧ out.fillers ≤ V ∧
      out.half ≤ V ∧ out.span ≤ V := by
  let V := layoutWidthBound U
  let T := tariff (2*V+3)
  let min := minimumSize n m
  let free := exponent n m
  let anchor := blockSize n m
  let total := 2*anchor+1
  let fillers := anchor+1-m
  let half := 12*(total-1).log2.succ
  let side := fillers*half
  have minCap : min ≤ U := by
    unfold min minimumSize
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,hm⟩,
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_self _ _) edges,Nat.le_trans (Nat.div_le_self _ _) vertices⟩⟩
  have freeCap : free ≤ U := by
    unfold free exponent
    split
    · exact Nat.zero_le _
    · rename_i many
      have positive := ((minimumSize_spec _ _ _).mp (Nat.le_refl (minimumSize n m))).1
      have log := Nat.log2_le_self (min-1)
      change min ≠ 1 at many
      change 1 ≤ min at positive
      change (min-1).log2+1 ≤ U
      omega
  have aCap : anchor ≤ 2*U := Nat.le_trans (blockSize_le n m) (Nat.mul_le_mul_left 2 minCap)
  have tCap : total ≤ 4*U+1 := by unfold total; omega
  have fCap : fillers ≤ 2*U+1 := by unfold fillers; omega
  have logCap : (total-1).log2 ≤ total-1 := Nat.log2_le_self _
  have hCap : half ≤ 48*U+24 := by
    unfold half
    change 12*((total-1).log2+1) ≤ _
    omega
  have sideCap : side ≤ (2*U+1)*(48*U+24) := Nat.mul_le_mul fCap hCap
  have Vlarge : 768 ≤ V := by
    have atLeast : 2 ≤ U+1 := by omega
    have square := Nat.mul_le_mul atLeast atLeast
    unfold V layoutWidthBound
    rw [Nat.pow_two]
    omega
  have Vwide : 2*((2*U+1)*(48*U+24))+48*U+24+4*U+10 ≤ V := by
    let x := U+1
    have low : 1 ≤ x := Nat.zero_lt_succ _
    have squeeze := Nat.mul_le_mul (show 2*U+1 ≤ 2*x by unfold x; omega)
      (show 48*U+24 ≤ 48*x by unfold x; omega)
    have first := Nat.mul_le_mul_left 2 squeeze
    have align : 2*((2*x)*(48*x)) = 192*x^2 := by
      rw [Nat.pow_two]
      change 2*((2*x)*(48*x)) = (2*2*48)*(x*x)
      ac_rfl
    rw [align] at first
    have little : 48*U+24+4*U+10 ≤ 100*x := by unfold x; omega
    have bigger : x ≤ x^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ low
    have second := Nat.le_trans little (Nat.mul_le_mul_left 100 bigger)
    change _ ≤ 512*x^2
    omega
  have capV : U ≤ V := by omega
  have clock (x y : Nat) (hx : x ≤ V) (hy : y ≤ V) : tariff (x+y+1) ≤ T :=
    Formula.tariff_mono (by omega)
  have c1 := clock min 1 (by omega) (by omega)
  have c2 := clock (min-1).log2 1 (by have d := Nat.log2_le_self (min-1); omega) (by omega)
  have choose := Formula.tariff_mono (show min+1 ≤ 2*V+3 by omega)
  have c3 := clock 2 anchor (by omega) (by omega)
  have c4 := clock (2*anchor) 1 (by omega) (by omega)
  have c5 := clock anchor 1 (by omega) (by omega)
  have c6 := clock (anchor+1) m (by omega) (by omega)
  have c7 := clock total 1 (by omega) (by omega)
  have c8 := clock (total-1).log2 1 (by omega) (by omega)
  have c9 := clock 12 ((total-1).log2+1) (by omega) (by omega)
  have c10 := clock fillers half (by omega) (by omega)
  have c11 := clock side side (by omega) (by omega)
  have payMin := minimumCounted_visits n m U (by omega) hn hm edges vertices
  have payD := binaryLog2_visits (min-1)
  have payL := binaryLog2_visits (total-1)
  have pow := powerTwo_visits free
  have chargePow := Nat.mul_le_mul (show free ≤ V by omega)
    (Nat.add_le_add_right (Formula.tariff_mono (show 2^free+3 ≤ 2*V+3 by change anchor+3 ≤ _; omega)) 2)
  change tariff (min+1) ≤ T at choose
  have powTotal : (powerTwo free).visits ≤ 1+V*(T+2) := Nat.le_trans pow (Nat.add_le_add_left chargePow 1)
  have dcap : (binaryLog2 (min-1)).visits ≤ 7*V+6 := by omega
  have lcap : (binaryLog2 (total-1)).visits ≤ 7*V+6 := by omega
  simp only [measuredLayout,minimumCounted_value,Scalar.natSub,Scalar.natAdd,Scalar.natMul,
    binaryLog2_value]
  change ((minimumCounted n m).visits+_+_+_+_+(powerTwo free).visits+_+_+_+_+_+_+_+_+_+_+18 ≤
      measuredLayoutBound U) ∧ free ≤ V ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [powerTwo_value]
  change _ ∧ free ≤ V ∧ anchor ≤ V ∧ total ≤ V ∧ fillers ≤ V ∧ half ≤ V ∧ side+side ≤ V
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  unfold measuredLayoutBound
  change (minimumCounted n m).visits + tariff (min+1+1) + (binaryLog2 (min-1)).visits +
    tariff ((min-1).log2+1+1) + tariff (min+1)+(powerTwo free).visits+
    tariff (2+anchor+1)+tariff (2*anchor+1+1)+tariff (anchor+1+1)+tariff (anchor+1+m+1)+
    tariff (total+1+1)+(binaryLog2 (total-1)).visits+tariff ((total-1).log2+1+1)+
    tariff (12+((total-1).log2+1)+1)+tariff (fillers+half+1)+tariff (side+side+1)+18 ≤
      minimumBound U+1+V*(T+2)+15*T+14*V+40
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
