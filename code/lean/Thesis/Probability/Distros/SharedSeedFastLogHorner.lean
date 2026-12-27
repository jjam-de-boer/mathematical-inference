import Thesis.Probability.Distros.SharedSeedFastLogTail
import Thesis.Probability.FrontierWordArithmetic

/-!
# Exact binary Horner evaluation for logarithm prefixes

The tail accumulator is a nonnegative rational stored as two binary
words. To prepend (1/j), multiply the tail by (t), add the reciprocal
using a common denominator and keep the result without cancelling any
factors. The only growing operands are the two accumulator fields.
Placing the original fields and the reciprocal index on the left of
each multiplication makes the intermediate widths grow additively.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal BitStream
open BitStream.BinaryWord hiding add
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:70 " *ᶜ " => ConstructiveReal.mul

/-- An unsigned fraction with literal binary fields. Certificates of a
positive denominator are erased from the execution path. -/
structure LogFraction where
  num : Bits
  den : Bits

namespace LogFraction

abbrev value (word : Bits) : Nat := BinaryNatural.decode word
def Valid (q : LogFraction) : Prop := 0 < value q.den
def mass (q : LogFraction) (valid : q.Valid) : QProb := ⟨value q.num,value q.den,valid⟩
def Fits (q : LogFraction) (width : Nat) : Prop := q.num.length ≤ width ∧ q.den.length ≤ width

def zero : LogFraction := ⟨[],[true]⟩

/-- The order of operands is significant for the bit-width estimate. -/
def product (a b : LogFraction) : Counted LogFraction :=
  let n := multiplyStack a.num b.num
  let d := multiplyStack a.den b.den
  ⟨⟨n.value,d.value⟩,n.visits+d.visits+2⟩

theorem product_valid (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    (product a b).value.Valid := by
  change 0 < BinaryNatural.decode (multiplyStack a.den b.den).value
  rw [multiplyStack_value]
  exact Nat.mul_pos ha hb

theorem product_mass (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    (product a b).value.mass (product_valid a b ha hb) = QProb.mul (a.mass ha) (b.mass hb) := by
  simp only [product,mass,QProb.mul,value,multiplyStack_value]

theorem product_fits (a b : LogFraction) {A B : Nat} (ha : a.Fits A) (hb : b.Fits B) :
    (product a b).value.Fits (2*A+B) :=
  ⟨Nat.le_trans (multiplyStack_length _ _) (Nat.add_le_add (Nat.mul_le_mul_left _ ha.1) hb.1),
    Nat.le_trans (multiplyStack_length _ _) (Nat.add_le_add (Nat.mul_le_mul_left _ ha.2) hb.2)⟩

/-- Clock upper bound for multiplying two binary words. -/
def mulWork (W : Nat) : Nat := 3+W*(32*(2*W+1)+12)

theorem one_mul_work (a b : Bits) (W : Nat) (ha : a.length ≤ W) (hb : b.length ≤ W) :
    (multiplyStack a b).visits ≤ mulWork W := by
  apply Nat.le_trans (multiplyStack_visits a b)
  unfold mulWork
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul ha (by omega)

theorem product_work (a b : LogFraction) (W : Nat) (ha : a.Fits W) (hb : b.Fits W) :
    (product a b).visits ≤ 2*mulWork W+2 := by
  have n := one_mul_work a.num b.num W ha.1 hb.1
  have d := one_mul_work a.den b.den W ha.2 hb.2
  simp only [product]
  omega

end LogFraction

open LogFraction (Fits Valid)

private def prepend (index : Bits) (q : LogFraction) : Counted LogFraction :=
  let top := multiplyStack index q.num
  let sum := BinaryWord.addStack false top.value q.den
  let bot := multiplyStack index q.den
  ⟨⟨sum.value,bot.value⟩,top.visits+sum.visits+bot.visits+3⟩

private theorem prepend_valid (q : LogFraction) (index : Bits)
    (hi : 0 < BinaryNatural.decode index) (hq : q.Valid) :
    (prepend index q).value.Valid := by
  change 0 < BinaryNatural.decode (multiplyStack index q.den).value
  rw [multiplyStack_value]
  exact Nat.mul_pos hi hq

private theorem prepend_fits (q : LogFraction) (index : Bits) {A B : Nat}
    (hi : index.length ≤ A) (hq : q.Fits B) :
    (prepend index q).value.Fits (2*A+B+1) := by
  have n := multiplyStack_length index q.num
  have d := multiplyStack_length index q.den
  have hnum := hq.1
  have hden := hq.2
  refine ⟨?_,by change (multiplyStack index q.den).value.length ≤ _; omega⟩
  change (BinaryWord.addStack false (multiplyStack index q.num).value q.den).value.length ≤ _
  rw [addStack_length]
  exact Nat.succ_le_succ (Nat.max_le.mpr ⟨by omega,by omega⟩)

private theorem prepend_work (q : LogFraction) (index : Bits) (W : Nat)
    (hi : index.length ≤ W) (hq : q.Fits W) :
    (prepend index q).visits ≤ 2*LogFraction.mulWork W+64*W+6 := by
  have n := LogFraction.one_mul_work index q.num W hi hq.1
  have d := LogFraction.one_mul_work index q.den W hi hq.2
  have hlen := multiplyStack_length index q.num
  have hnum := hq.1
  have hden := hq.2
  have joined := addStack_visits false (multiplyStack index q.num).value q.den
  simp only [prepend]
  omega

private theorem prepend_mass (q : LogFraction) (index : Bits)
    (hi : 0 < BinaryNatural.decode index) (hq : q.Valid) :
    QProb.Equiv ((prepend index q).value.mass (prepend_valid q index hi hq))
      (QProb.add ⟨1,BinaryNatural.decode index,hi⟩ (q.mass hq)) := by
  simp only [QProb.Equiv,QProb.add,LogFraction.mass,prepend,LogFraction.value,
    BinaryWord.addStack_value,multiplyStack_value,Bool.toNat_false,Nat.zero_add,Nat.one_mul]
  ac_rfl

/-- Evaluate the remaining reciprocal coefficients, starting with
(1/(s+1)), and attach a clock to the same arithmetic operations. -/
def logHorner (t : LogFraction) (s : Nat) : Nat → Counted LogFraction
  | 0 => ⟨LogFraction.zero,1⟩
  | terms+1 =>
    let tail := logHorner t (s+1) terms
    let scaled := LogFraction.product t tail.value
    let index := BinaryNatural.encodeCounted (s+1)
    let result := prepend index.value scaled.value
    ⟨result.value,tail.visits+scaled.visits+index.visits+result.visits+s+6⟩

private theorem index_pos (s : Nat) : 0 < BinaryNatural.decode (BinaryNatural.encodeCounted (s+1)).value := by
  rw [BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode]
  exact Nat.succ_pos _

theorem logHorner_valid (t : LogFraction) (valid : t.Valid) (s terms : Nat) :
    (logHorner t s terms).value.Valid := by
  induction terms generalizing s with
  | zero => exact Nat.zero_lt_one
  | succ terms ih =>
    exact prepend_valid _ _ (index_pos s) (LogFraction.product_valid _ _ valid (ih (s+1)))

private def seriesHor (t : ConstructiveReal) (s : Nat) : Nat → ConstructiveReal
  | 0 => zero
  | n+1 => readMass (logCoefficient s) +ᶜ t *ᶜ seriesHor t (s+1) n

private theorem logHorner_value (t : LogFraction) (valid : t.Valid) (s terms : Nat) :
    Equiv (readMass ((logHorner t s terms).value.mass (logHorner_valid t valid s terms)))
      (seriesHor (readMass (t.mass valid)) s terms) := by
  induction terms generalizing s with
  | zero => exact equiv_refl _
  | succ terms ih =>
    let tail := (logHorner t (s+1) terms).value
    let scaled := (LogFraction.product t tail).value
    let index := (BinaryNatural.encodeCounted (s+1)).value
    let tailValid : tail.Valid := logHorner_valid t valid (s+1) terms
    let scaledValid : scaled.Valid := LogFraction.product_valid t tail valid tailValid
    have clipped : QProb.Equiv ⟨1,BinaryNatural.decode index,index_pos s⟩ (logCoefficient s) := by
      change 1*(s+1) = 1*BinaryNatural.decode index
      simp only [index,BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode]
    have factor : Equiv (readMass (scaled.mass scaledValid))
        (readMass (t.mass valid) *ᶜ seriesHor (readMass (t.mass valid)) (s+1) terms) :=
      equiv_trans (readMass_equiv (by rw [LogFraction.product_mass t tail valid tailValid]; exact QProb.equiv_refl _))
        (equiv_trans (readMass_mul _ _) (mul_congr (equiv_refl _) (ih (s+1))))
    exact equiv_trans (readMass_equiv (prepend_mass scaled index (index_pos s) scaledValid))
      (equiv_trans (readMass_add _ _) (add_congr (readMass_equiv clipped) factor))

private theorem seriesHor_extend (t : ConstructiveReal) (s terms : Nat) :
    Equiv (seriesHor t s (terms+1))
      (seriesHor t s terms +ᶜ pow t terms *ᶜ readMass (logCoefficient (s+terms))) := by
  induction terms generalizing s with
  | zero =>
    exact equiv_trans (add_congr (equiv_refl _) (mul_zero _))
      (equiv_trans (add_zero _) (equiv_symm (equiv_trans (add_congr (equiv_refl _) (one_mul _)) (zero_add _))))
  | succ terms ih =>
    let c := readMass (logCoefficient s)
    let d := readMass (logCoefficient (s+(terms+1)))
    let h := seriesHor t (s+1) terms
    let p := pow t terms
    have same : s+1+terms = s+(terms+1) := by omega
    change Equiv (c +ᶜ t *ᶜ seriesHor t (s+1) (terms+1))
      ((c +ᶜ t *ᶜ h) +ᶜ (p*ᶜt)*ᶜd)
    have step := ih (s+1)
    rw [same] at step
    exact equiv_trans (add_congr (equiv_refl c) (mul_congr (equiv_refl t) step))
      (polynomialIdentity 5 [c,t,h,p,d]
        (pv[0]+ₚpv[1]*ₚ(pv[2]+ₚpv[3]*ₚpv[4]))
        (pv[0]+ₚpv[1]*ₚpv[2]+ₚ(pv[3]*ₚpv[1])*ₚpv[4]) (by decide +kernel))

private theorem seriesHor_polynomial (t : ConstructiveReal) (n : Nat) :
    Equiv (t *ᶜ seriesHor t 0 n) (logPolynomial t n) := by
  induction n with
  | zero => exact mul_zero t
  | succ n ih =>
    have step := seriesHor_extend t 0 n
    rw [Nat.zero_add] at step
    refine equiv_trans (mul_congr (equiv_refl t) step) (equiv_trans ?_
      (add_congr ih (equiv_refl _)))
    exact polynomialIdentity 4 [t,seriesHor t 0 n,pow t n,readMass (logCoefficient n)]
      (pv[0]*ₚ(pv[1]+ₚpv[2]*ₚpv[3])) (pv[0]*ₚpv[1]+ₚ(pv[2]*ₚpv[0])*ₚpv[3]) (by decide +kernel)

/-- Exact rational polynomial, with the final factor of (t) restored. -/
def binaryLogPolynomial (t : LogFraction) (terms : Nat) : Counted LogFraction :=
  let body := logHorner t 0 terms
  let result := LogFraction.product t body.value
  ⟨result.value,body.visits+result.visits+2⟩

theorem binaryLogPolynomial_valid (t : LogFraction) (ok : t.Valid) (n : Nat) :
    (binaryLogPolynomial t n).value.Valid :=
  LogFraction.product_valid _ _ ok (logHorner_valid t ok 0 n)

theorem binaryLogPolynomial_value (t : LogFraction) (ok : t.Valid) (n : Nat) :
    Equiv (readMass ((binaryLogPolynomial t n).value.mass (binaryLogPolynomial_valid t ok n)))
      (logPolynomial (readMass (t.mass ok)) n) :=
  equiv_trans (readMass_equiv (by
    change QProb.Equiv ((LogFraction.product t (logHorner t 0 n).value).value.mass _) _
    rw [LogFraction.product_mass t (logHorner t 0 n).value ok (logHorner_valid t ok 0 n)]
    exact QProb.equiv_refl _))
    (equiv_trans (readMass_mul _ _)
      (equiv_trans (mul_congr (equiv_refl _) (logHorner_value t ok 0 n)) (seriesHor_polynomial _ n)))

private theorem binary_index_width (s : Nat) :
    (BinaryNatural.encodeCounted s).value.length ≤ s := by
  rw [BinaryNatural.encodeCounted_value]
  exact BinaryNatural.encode_length_le _

private def hornerGrowth (A L : Nat) : Nat := 2*A+2*L+1

private theorem logHorner_fits (t : LogFraction) (A L : Nat) (bounded : t.Fits A)
    (s n : Nat) (indices : s+n ≤ L) :
    (logHorner t s n).value.Fits (1+n*hornerGrowth A L) := by
  induction n generalizing s with
  | zero => exact ⟨by change 0 ≤ 1 + 0*hornerGrowth A L; omega,
      by change 1 ≤ 1 + 0*hornerGrowth A L; omega⟩
  | succ n ih =>
    have tail := ih (s+1) (by omega)
    have scaled := LogFraction.product_fits t (logHorner t (s+1) n).value bounded tail
    have cap : (BinaryNatural.encodeCounted (s+1)).value.length ≤ L :=
      Nat.le_trans (binary_index_width _) (by omega)
    have out := prepend_fits _ _ cap scaled
    have eq : 2*L+(2*A+(1+n*hornerGrowth A L))+1 = 1+(n+1)*hornerGrowth A L := by
      rw [Nat.succ_mul n (hornerGrowth A L)]
      unfold hornerGrowth
      omega
    rw [← eq]
    exact out

private theorem fits_mono {q : LogFraction} {u v : Nat} (h : q.Fits u) (cap : u ≤ v) :
    q.Fits v := ⟨Nat.le_trans h.1 cap,Nat.le_trans h.2 cap⟩

private def hornerStepWork (W : Nat) : Nat := 4*LogFraction.mulWork W+71*W+15

private theorem logHorner_work (t : LogFraction) (A L W : Nat) (bounded : t.Fits A)
    (base : A ≤ W) (limit : L ≤ W) (s n : Nat) (indices : s+n ≤ L)
    (cap : 2*A+1+n*hornerGrowth A L ≤ W) :
    (logHorner t s n).visits ≤ 1+n*hornerStepWork W := by
  induction n generalizing s with
  | zero => simp [logHorner]
  | succ n ih =>
    have fitIndices : s+1+n ≤ L := by omega
    have grown : 2*A+1+n*hornerGrowth A L ≤ W := by rw [Nat.succ_mul n (hornerGrowth A L)] at cap; omega
    have saved := ih (s+1) fitIndices grown
    let tail := (logHorner t (s+1) n).value
    let scaled := (LogFraction.product t tail).value
    let j := BinaryNatural.encodeCounted (s+1)
    have fitsTail := logHorner_fits t A L bounded (s+1) n fitIndices
    have fitsScaled : scaled.Fits W := fits_mono (LogFraction.product_fits t tail bounded fitsTail) (by omega)
    have indexCap : j.value.length ≤ W := Nat.le_trans (binary_index_width _) (by omega)
    have idx := BinaryNatural.encode_length_le (s+1)
    have idxWork : j.visits ≤ 6*W+1 := by
      rw [BinaryNatural.encodeCounted_visits]
      omega
    have scaleWork := LogFraction.product_work t tail W (fits_mono bounded base) (fits_mono fitsTail (by omega))
    have prependWork := prepend_work scaled j.value W indexCap fitsScaled
    change (logHorner t (s+1) n).visits + (LogFraction.product t tail).visits + j.visits +
      (prepend j.value scaled).visits+s+6 ≤ _
    rw [Nat.succ_mul n (hornerStepWork W)]
    simp only [hornerStepWork] at saved ⊢
    omega

/-- Linear growth per coefficient, including the final multiplication.
This also bounds the largest operand at any Horner step. -/
def polynomialWidth (A L : Nat) : Nat := 2*A+1+L*hornerGrowth A L

theorem binaryLogPolynomial_fits (t : LogFraction) (n A L : Nat) (tBound : t.Fits A) (limit : n ≤ L) :
    (binaryLogPolynomial t n).value.Fits (polynomialWidth A L) := by
  have bound := logHorner_fits t A L tBound 0 n (by omega)
  have out := LogFraction.product_fits t (logHorner t 0 n).value tBound bound
  have factor := Nat.mul_le_mul_right (hornerGrowth A L) limit
  exact fits_mono out (by unfold polynomialWidth; omega)

def polynomialWork (W L : Nat) : Nat := 5+L*hornerStepWork W+2*LogFraction.mulWork W

/-- Work and size for all intermediate arithmetic are polynomial in the
original bit widths and in the number of terms requested. The caller
may choose one common width for two different series evaluations. -/
theorem binaryLogPolynomial_work (t : LogFraction) (n A L W : Nat)
    (tBound : t.Fits A) (limit : n ≤ L) (width : polynomialWidth A L ≤ W) :
    (binaryLogPolynomial t n).visits ≤ polynomialWork (W+L) L := by
  have factor := Nat.mul_le_mul_right (hornerGrowth A L) limit
  have saved := logHorner_work t A L (W+L) tBound (by unfold polynomialWidth at width; omega)
    (by omega) 0 n (by omega) (by unfold polynomialWidth at width; omega)
  have tail := logHorner_fits t A L tBound 0 n (by omega)
  have scale := LogFraction.product_work t (logHorner t 0 n).value (W+L)
    (fits_mono tBound (by unfold polynomialWidth at width; omega))
    (fits_mono tail (by unfold polynomialWidth at width; omega))
  have clock := Nat.mul_le_mul_right (hornerStepWork (W+L)) limit
  simp only [binaryLogPolynomial,polynomialWork]
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
