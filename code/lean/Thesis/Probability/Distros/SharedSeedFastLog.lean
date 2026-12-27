import Thesis.Probability.Distros.SharedSeedFastLogRange
import Thesis.Probability.Distros.SharedSeedFastLogHorner

/-!
# Certified natural logarithms on positive binary ratios

The calculation extracts the exponent with shifts and comparisons, then
evaluates separate prefixes for the reduced ratio and for two. If the
extracted exponent is (k), using (p+k+1) terms gives total error at
most ((k+1)2^{-(p+k+1)}), which is at most (2^{-p}). This slightly
overestimates the required term count and avoids any precision search.
For arguments below one the evaluator exchanges the two words and
changes the sign. Exact powers of two need no separate certificate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal BitStream
open BitStream.BinaryWord hiding add
local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:70 " *ᶜ " => ConstructiveReal.mul

namespace LogFraction

def sum (a b : LogFraction) : Counted LogFraction :=
  let left := multiplyStack a.den b.num
  let right := multiplyStack b.den a.num
  let top := BinaryWord.addStack false left.value right.value
  let bot := multiplyStack a.den b.den
  ⟨⟨top.value,bot.value⟩,left.visits+right.visits+top.visits+bot.visits+4⟩

theorem sum_valid (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    (sum a b).value.Valid := by
  change 0 < BinaryNatural.decode (multiplyStack a.den b.den).value
  rw [multiplyStack_value]
  exact Nat.mul_pos ha hb

theorem sum_mass (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    (sum a b).value.mass (sum_valid a b ha hb) = QProb.add (a.mass ha) (b.mass hb) := by
  simp only [sum,mass,value,QProb.add,multiplyStack_value,addStack_value,Bool.toNat_false,Nat.zero_add]
  rw [Nat.add_comm, Nat.mul_comm (BinaryNatural.decode a.den), Nat.mul_comm (BinaryNatural.decode b.den)]

theorem sum_fits (a b : LogFraction) (W : Nat) (ha : a.Fits W) (hb : b.Fits W) :
    (sum a b).value.Fits (3*W+1) := by
  have left := multiplyStack_length a.den b.num
  have right := multiplyStack_length b.den a.num
  have bot := multiplyStack_length a.den b.den
  obtain ⟨an,ad⟩ := ha
  obtain ⟨bn,bd⟩ := hb
  refine ⟨?_,by change (multiplyStack a.den b.den).value.length ≤ _; omega⟩
  change (BinaryWord.addStack false (multiplyStack a.den b.num).value (multiplyStack b.den a.num).value).value.length ≤ _
  rw [addStack_length]
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨by omega,by omega⟩)

theorem sum_work (a b : LogFraction) (W : Nat) (ha : a.Fits W) (hb : b.Fits W) :
    (sum a b).visits ≤ 3*mulWork W+96*W+7 := by
  have left := one_mul_work a.den b.num W ha.2 hb.1
  have right := one_mul_work b.den a.num W hb.2 ha.1
  have bot := one_mul_work a.den b.den W ha.2 hb.2
  have wl := multiplyStack_length a.den b.num
  have wr := multiplyStack_length b.den a.num
  have join := addStack_visits false (multiplyStack a.den b.num).value (multiplyStack b.den a.num).value
  obtain ⟨an,ad⟩ := ha
  obtain ⟨bn,bd⟩ := hb
  simp only [sum]
  omega

end LogFraction

private abbrev decode := BinaryNatural.decode
private def two : PositiveRatio := PositiveRatio.ofNat 2 (by decide)
private def halfWord : LogFraction := ⟨[true],[false,true]⟩
private theorem halfWord_valid : halfWord.Valid := by change 0 < 2; decide +kernel

/-- Natural precision in bits, independent of the magnitudes of the
positive integers in the input words. -/
def logTerms (precision exponent : Nat) : Nat := precision+exponent+1

private def reducedWord (a b : Bits) : Counted LogFraction :=
  let diff := subtract a b
  ⟨⟨diff.value,a⟩,diff.visits+2⟩

private theorem reducedWord_valid (a b : Bits) (positive : 0 < decode a) :
    (reducedWord a b).value.Valid := positive

private theorem reducedWord_mass (a b : Bits) (positive : 0 < decode a) :
    (reducedWord a b).value.mass (reducedWord_valid a b positive) = logComplement (decode a) (decode b) positive := by
  simp only [LogFraction.mass,LogFraction.value,reducedWord,logComplement,subtract_value,decode]

/-- Unsigned computation used once the caller has compared the argument
with one. No positive-integer decoding occurs in the calculation. -/
def logMagnitude (a b : Bits) (precision : Nat) : Counted LogFraction :=
  let range := logRange a b
  let k := range.value.exponent
  let m := logTerms precision k
  let t := reducedWord a range.value.denominator
  let y := binaryLogPolynomial t.value m
  let two := binaryLogPolynomial halfWord m
  let exponent := BinaryNatural.encodeCounted k
  let scaled := LogFraction.product ⟨exponent.value,[true]⟩ two.value
  let joined := LogFraction.sum y.value scaled.value
  ⟨joined.value,range.visits+t.visits+y.visits+two.visits+exponent.visits+scaled.visits+
    joined.visits+precision+k+9⟩

private theorem exponent_valid (k : Nat) :
    (⟨(BinaryNatural.encodeCounted k).value,[true]⟩ : LogFraction).Valid := by
  exact Nat.zero_lt_one

theorem logMagnitude_valid (a b : Bits) (precision : Nat) (positive : 0 < decode a) :
    (logMagnitude a b precision).value.Valid :=
  LogFraction.sum_valid _ _
    (binaryLogPolynomial_valid _ (reducedWord_valid _ _ positive) _)
    (LogFraction.product_valid _ _ (exponent_valid _) (binaryLogPolynomial_valid _ halfWord_valid _))

private theorem exponent_mass (k : Nat) :
    LogFraction.mass ⟨(BinaryNatural.encodeCounted k).value,[true]⟩ (exponent_valid k) = QProb.ofNat k := by
  simp only [LogFraction.mass,LogFraction.value,BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode]
  rfl

private theorem logMagnitude_formula (a b : Bits) (precision : Nat) (positive : 0 < decode a) :
    let range := (logRange a b).value
    let k := range.exponent
    let t := readMass (logComplement (decode a) (decode range.denominator) positive)
    let m := logTerms precision k
    Equiv (readMass ((logMagnitude a b precision).value.mass (logMagnitude_valid a b precision positive)))
      (logPolynomial t m +ᶜ readMass (QProb.ofNat k) *ᶜ logPolynomial (readMass (halfWord.mass halfWord_valid)) m) := by
  intro range k t m
  let w := (reducedWord a range.denominator).value
  let y := (binaryLogPolynomial w m).value
  let z := (binaryLogPolynomial halfWord m).value
  let hn : y.Valid := binaryLogPolynomial_valid _ (reducedWord_valid _ _ positive) _
  let hz : z.Valid := binaryLogPolynomial_valid _ halfWord_valid _
  let e : LogFraction := ⟨(BinaryNatural.encodeCounted k).value,[true]⟩
  let he : e.Valid := exponent_valid k
  have leading : Equiv (readMass (y.mass hn)) (logPolynomial t m) := by
    have same := binaryLogPolynomial_value w (reducedWord_valid _ _ positive) m
    change Equiv (readMass (y.mass hn))
      (logPolynomial (readMass ((reducedWord a range.denominator).value.mass
        (reducedWord_valid _ _ positive))) m) at same
    rw [reducedWord_mass] at same
    exact same
  have scaling : Equiv (readMass ((e.product z).value.mass (LogFraction.product_valid e z he hz)))
      (readMass (QProb.ofNat k) *ᶜ logPolynomial (readMass (halfWord.mass halfWord_valid)) m) := by
    rw [LogFraction.product_mass e z he hz, exponent_mass]
    exact equiv_trans (readMass_mul _ _) (mul_congr (equiv_refl _) (binaryLogPolynomial_value halfWord halfWord_valid m))
  change Equiv (readMass ((LogFraction.sum y (e.product z).value).value.mass _)) _
  rw [LogFraction.sum_mass y _ hn (LogFraction.product_valid e z he hz)]
  exact equiv_trans (readMass_add _ _) (add_congr leading scaling)

private theorem logNats_split (x y : PositiveRatio) (k : Nat)
    (identity : PositiveRatio.Equiv x (y.mul (two.pow k))) :
    Equiv (logNats x) (logNats y +ᶜ readMass (QProb.ofNat k) *ᶜ logNats two) := by
  have same := (ExactLog.log_equiv_log_iff _ _).mpr identity
  unfold logNats
  refine equiv_trans (mul_congr (ExactLog.interpret_congr same) (equiv_refl _)) ?_
  rw [← ExactLog.log_mul, ExactLog.log_pow]
  exact equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl _))
    (equiv_trans (add_mul _ _ _) (add_congr (equiv_refl _)
      (equiv_trans (mul_congr (ExactLog.interpret_scaleNat _ _) (equiv_refl _))
        (equiv_trans (mul_congr (scaleNat_mul _ _) (equiv_refl _)) (mul_assoc _ _ _)))))

private theorem range_identity (x y : PositiveRatio) (k : Nat)
    (num : y.num = x.num) (den : y.den = 2^k*x.den) :
    PositiveRatio.Equiv x (y.mul (two.pow k)) := by
  change x.num * (y.den * 1^k) = (y.num * 2^k) * x.den
  rw [num,den,Nat.one_pow,Nat.mul_one,Nat.mul_assoc]

private theorem accumulated_error (precision k : Nat) :
    QProb.LE (QProb.scale (k+1) (logDyadicError (logTerms precision k))) (logDyadicError precision) := by
  change ((k+1)*1)*2^precision ≤ 1*2^(precision+k+1)
  have terms : k+1 ≤ 2^(k+1) := Nat.le_of_lt Nat.lt_two_pow_self
  rw [Nat.mul_one,Nat.one_mul,show precision+k+1 = precision+(k+1) by omega,Nat.pow_add,
    Nat.mul_comm (k+1)]
  exact Nat.mul_le_mul_left _ terms

private theorem weighted_tail (k m : Nat) (u v py p2 : ConstructiveReal)
    (yl : py ≤ᶜ u) (yu : u ≤ᶜ (py +ᶜ readMass (logDyadicError m)))
    (tl : p2 ≤ᶜ v) (tu : v ≤ᶜ (p2 +ᶜ readMass (logDyadicError m))) :
    let nn := readMass (QProb.ofNat k)
    (py +ᶜ nn*ᶜp2) ≤ᶜ (u +ᶜ nn*ᶜv) ∧ (u +ᶜ nn*ᶜv) ≤ᶜ
      (py +ᶜ nn*ᶜp2 +ᶜ readMass (QProb.scale (k+1) (logDyadicError m))) := by
  intro nn
  let err := readMass (logDyadicError m)
  have kp := readMass_nonnegative (QProb.ofNat k)
  refine ⟨add_le_add yl (mul_le_mul_nonnegative kp tl),?_⟩
  have bound : (u +ᶜ nn*ᶜv) ≤ᶜ ((py +ᶜ err) +ᶜ nn*ᶜ(p2 +ᶜ err)) :=
    add_le_add yu (mul_le_mul_nonnegative kp tu)
  have regroup : Equiv ((py +ᶜ err) +ᶜ nn*ᶜ(p2 +ᶜ err))
      ((py +ᶜ nn*ᶜp2) +ᶜ ((nn +ᶜ one)*ᶜerr)) :=
    polynomialIdentity 4 [py,err,nn,p2]
      (pv[0]+ₚpv[1]+ₚpv[2]*ₚ(pv[3]+ₚpv[1]))
      (pv[0]+ₚpv[2]*ₚpv[3]+ₚ(pv[2]+ₚrc[1,1])*ₚpv[1]) (by decide +kernel)
  have natural : Equiv (nn +ᶜ one) (readMass (QProb.ofNat (k+1))) :=
    equiv_trans (equiv_symm (readMass_add (QProb.ofNat k) (QProb.ofNat 1)))
      (readMass_equiv (QProb.ofNat_add k 1))
  have errEq : Equiv ((nn +ᶜ one)*ᶜerr) (readMass (QProb.scale (k+1) (logDyadicError m))) := by
    refine equiv_trans (mul_congr natural (equiv_refl err)) (equiv_trans
      (equiv_symm (readMass_mul (QProb.ofNat (k+1)) (logDyadicError m))) (readMass_equiv ?_))
    simp [QProb.Equiv,QProb.scale,QProb.mul,QProb.ofNat]
  exact (le_congr (equiv_refl _) (equiv_trans regroup (add_congr (equiv_refl _) errEq))).mp bound

theorem logMagnitude_enclosure (a b : Bits) (precision : Nat)
    (ap : 0 < decode a) (bp : 0 < decode b) (ordered : decode b ≤ decode a) :
    let estimate := readMass ((logMagnitude a b precision).value.mass (logMagnitude_valid a b precision ap))
    let truth := logNats ⟨decode a,decode b,ap,bp⟩
    estimate ≤ᶜ truth ∧ truth ≤ᶜ (estimate +ᶜ readMass (logDyadicError precision)) := by
  intro estimate truth
  let range := (logRange a b).value
  let k := range.exponent
  let m := logTerms precision k
  obtain ⟨shifted,lower,upper⟩ := logRange_value a b bp ordered
  have pos : 0 < decode range.denominator := by
    rw [show decode range.denominator = 2^k*decode b from shifted]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) bp
  let x : PositiveRatio := ⟨decode a,decode b,ap,bp⟩
  let y : PositiveRatio := ⟨decode a,decode range.denominator,ap,pos⟩
  have bridge := logNats_split x y k (range_identity x y k rfl shifted)
  let py := logPolynomial (readMass (logComplement y.num y.den y.num_pos)) m
  let p2 := logPolynomial (readMass (halfWord.mass halfWord_valid)) m
  let nn := readMass (QProb.ofNat k)
  have ⟨yl,yu⟩ := reduced_log_enclosure y lower (Nat.le_of_lt upper) m
  have ⟨tl,tu⟩ := reduced_log_enclosure two (by decide +kernel) (by decide +kernel) m
  change p2 ≤ᶜ logNats two at tl
  change logNats two ≤ᶜ (p2 +ᶜ readMass (logDyadicError m)) at tu
  have calcEq : Equiv estimate (py +ᶜ nn*ᶜp2) := logMagnitude_formula a b precision ap
  have total := weighted_tail k m (logNats y) (logNats two) py p2 yl yu tl tu
  refine ⟨(le_congr (equiv_symm calcEq) (equiv_symm bridge)).mp total.1,?_⟩
  have saved := (le_congr (equiv_symm bridge) (add_congr (equiv_symm calcEq)
    (equiv_refl (readMass (QProb.scale (k+1) (logDyadicError m)))))).mp total.2
  exact le_trans saved (add_le_add (le_refl estimate) (readMass_le (accumulated_error precision k)))

/-- The sign is determined by one binary comparison. The magnitude is
nonnegative, so there is no subtraction between approximate logs. -/
structure SignedLogWord where
  negative : Bool
  magnitude : LogFraction

def fastLog (a b : Bits) (precision : Nat) : Counted SignedLogWord :=
  let cmp := order a b
  let negative := cmp.value == .lt
  let result := if negative then logMagnitude b a precision else logMagnitude a b precision
  ⟨⟨negative,result.value⟩,cmp.visits+result.visits+3⟩

theorem fastLog_valid (a b : Bits) (precision : Nat) (ap : 0 < decode a) (bp : 0 < decode b) :
    (fastLog a b precision).value.magnitude.Valid := by
  simp only [fastLog]
  split
  · exact logMagnitude_valid b a precision bp
  · exact logMagnitude_valid a b precision ap

/-- The published rational estimate is certified within the requested
dyadic radius for every positive rational argument. -/
theorem fastLog_correct (a b : Bits) (precision : Nat) (ap : 0 < decode a) (bp : 0 < decode b) :
    let out := (fastLog a b precision).value
    let mag := readMass (out.magnitude.mass (fastLog_valid a b precision ap bp))
    let result := if out.negative then neg mag else mag
    Within (logDyadicError precision) (logNats ⟨decode a,decode b,ap,bp⟩) result := by
  intro out mag result
  let e := logDyadicError precision
  let x : PositiveRatio := ⟨decode a,decode b,ap,bp⟩
  have enonneg := readMass_nonnegative e
  have make (z u : ConstructiveReal) (l : u ≤ᶜ z) (r : z ≤ᶜ (u +ᶜ readMass e)) :
      Within e z u :=
    ⟨r,(le_congr (add_zero u) (equiv_refl _)).mp (add_le_add l enonneg)⟩
  by_cases sign : ((order a b).value == .lt) = true
  · have cmp := eq_of_beq sign
    rw [order_value] at cmp
    have h := Nat.le_of_lt (Nat.compare_eq_lt.mp cmp)
    obtain ⟨lower,upper⟩ := logMagnitude_enclosure b a precision bp ap h
    have v := make (logNats x.inv)
      (readMass ((logMagnitude b a precision).value.mass (logMagnitude_valid b a precision bp))) lower upper
    have turned := within_neg v
    have original : Equiv (neg (logNats x.inv)) (logNats x) :=
      equiv_trans (neg_congr (logNats_inv x)) (neg_neg _)
    simpa only [result,mag,out,fastLog,sign,if_true] using
      (within_congr original (equiv_refl _)).mp turned
  · have h : decode b ≤ decode a := by
      apply Nat.le_of_not_gt
      intro contra
      apply sign
      rw [order_value,Nat.compare_eq_lt.mpr contra]
      rfl
    obtain ⟨lower,upper⟩ := logMagnitude_enclosure a b precision ap bp h
    simpa only [result,mag,out,fastLog,sign,if_false] using
      make (logNats x) (readMass ((logMagnitude a b precision).value.mass
        (logMagnitude_valid a b precision ap))) lower upper

private def maximumTerms (B P : Nat) : Nat := logTerms P B

private def joinWidth (B P : Nat) : Nat := polynomialWidth (B+2) (maximumTerms B P) + 2*(B+2)

/-- The input budget is the sum of the two argument bit widths. The
precision budget is the number of requested bits. The largest output
field has quadratic width in these budgets. -/
def fastLogWidth (B P : Nat) : Nat := 3*joinWidth B P+1

/-- An explicit polynomial bound in the bit-visit model. This covers
the measured comparison and range scan, both actual Horner passes,
and every binary operation used to assemble the returned fraction. -/
def fastLogWork (B P : Nat) : Nat :=
  let L := maximumTerms B P
  let W := joinWidth B P
  B*(16*B+14)+40*B+P+40+2*polynomialWork (W+L) L+
    5*LogFraction.mulWork W+96*W

theorem logMagnitude_bounds (a b : Bits) (p B P : Nat)
    (size : a.length+b.length ≤ B) (bits : p ≤ P) :
    (logMagnitude a b p).value.Fits (fastLogWidth B P) ∧
      (logMagnitude a b p).visits+5*B+4 ≤ fastLogWork B P := by
  let range := (logRange a b).value
  let k := range.exponent
  let m := logTerms p k
  let A := B+2
  let L := maximumTerms B P
  let W := joinWidth B P
  let t := reducedWord a range.denominator
  let y := binaryLogPolynomial t.value m
  let z := binaryLogPolynomial halfWord m
  let index := BinaryNatural.encodeCounted k
  let exponent : LogFraction := ⟨index.value,[true]⟩
  let scaled := LogFraction.product exponent z.value
  have ⟨expCap,denCap⟩ := logRange_width a b
  change k ≤ a.length at expCap
  change range.denominator.length ≤ a.length+b.length at denCap
  have termsCap : m ≤ L := by
    change p+k+1 ≤ P+B+1
    omega
  have tCap : t.value.Fits A := by
    have d := subtract_length a range.denominator
    have n : (subtract a range.denominator).value.length ≤ A := Nat.le_trans d
      (Nat.max_le.mpr ⟨by omega,by omega⟩)
    exact ⟨n,by change a.length ≤ A; omega⟩
  have halfCap : halfWord.Fits A := ⟨by change 1 ≤ A; omega,by change 2 ≤ A; omega⟩
  have ecap : exponent.Fits A := by
    have iw := BinaryNatural.encode_length_le k
    change index.value.length ≤ A ∧ 1 ≤ A
    refine ⟨?_,by omega⟩
    change (BinaryNatural.encodeCounted k).value.length ≤ A
    rw [BinaryNatural.encodeCounted_value]
    omega
  have yf := binaryLogPolynomial_fits t.value m A L tCap termsCap
  have zf := binaryLogPolynomial_fits halfWord m A L halfCap termsCap
  have sf := LogFraction.product_fits exponent z.value ecap zf
  have arith : polynomialWidth A L ≤ W := by change polynomialWidth A L ≤ polynomialWidth A L + 2*A; omega
  have ea : A ≤ W := by change A ≤ polynomialWidth A L+2*A; omega
  have ywide : y.value.Fits W := ⟨Nat.le_trans yf.1 arith,Nat.le_trans yf.2 arith⟩
  have zwide : z.value.Fits W := ⟨Nat.le_trans zf.1 arith,Nat.le_trans zf.2 arith⟩
  have swide : scaled.value.Fits W := by
    change scaled.value.Fits (polynomialWidth A L+2*A)
    rw [Nat.add_comm (polynomialWidth A L)]
    exact sf
  have ewide : exponent.Fits W := ⟨Nat.le_trans ecap.1 ea,Nat.le_trans ecap.2 ea⟩
  have width := LogFraction.sum_fits y.value scaled.value W ywide swide
  have hRange := logRange_visits a b B size
  have hSub := subtract_visits a range.denominator
  have hY := binaryLogPolynomial_work t.value m A L W tCap termsCap arith
  have hZ := binaryLogPolynomial_work halfWord m A L W halfCap termsCap arith
  change y.visits ≤ _ at hY
  change z.visits ≤ _ at hZ
  have iwidth := BinaryNatural.encode_length_le k
  have hIndex : index.visits ≤ 6*B+1 := by
    rw [BinaryNatural.encodeCounted_visits]
    omega
  have hScaled := LogFraction.product_work exponent z.value W ewide zwide
  change scaled.visits ≤ _ at hScaled
  have hSum := LogFraction.sum_work y.value scaled.value W ywide swide
  refine ⟨width,?_⟩
  change (logRange a b).visits + ((subtract a range.denominator).visits+2) + y.visits +
    z.visits + index.visits + scaled.visits + (LogFraction.sum y.value scaled.value).visits +
    p+k+9+(5*B+4) ≤ _
  change B*(16*B+14)+40*B+P+40+2*polynomialWork (W+L) L+
    5*LogFraction.mulWork W+96*W ≥ _
  omega

theorem fastLog_bounds (a b : Bits) (p B P : Nat) (size : a.length+b.length ≤ B)
    (bits : p ≤ P) :
    (fastLog a b p).value.magnitude.Fits (fastLogWidth B P) ∧
      (fastLog a b p).visits ≤ fastLogWork B P := by
  have cmp := order_visits a b
  have first := logMagnitude_bounds a b p B P size bits
  have second := logMagnitude_bounds b a p B P (by omega) bits
  simp only [fastLog]
  split
  · exact ⟨second.1,by have cost := second.2; omega⟩
  · exact ⟨first.1,by have cost := first.2; omega⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
