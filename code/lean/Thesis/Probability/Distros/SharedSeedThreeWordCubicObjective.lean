import Thesis.Probability.Distros.SharedSeedThreeWordTie
import Thesis.Probability.RationalAMGMMean

/-!
# Sharp maximum of the two three-word cubic objectives

A direction uses a single finite rational ticket vector. The first
heavy word can transfer to the second heavy word using coordinates
0 and 1, and to the light word using coordinates 2, 3 and 4. The
second heavy word loses the latter cubic term because that distance
is five. At the objective level, the two disjoint supports cannot
improve on equal weights at 0 and 1: the products of the two blocks
are separately bounded by the powers of their own arithmetic means.

The entropy remainders for actual protocols are separate from this
finite optimization.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal

/-- Two selected coordinates can contribute at most one quarter of
the square of their combined mass. This is the integer form before
dividing by the common ticket denominator. -/
theorem double_tickets_le (a b : Nat) : 4*(a*b) ≤ (a+b)^2 := by
  by_cases az : a = 0
  · simp [az]
  by_cases bz : b = 0
  · simp [bz]
  let mean : PositiveRatio := ⟨a+b,2,Nat.add_pos_left (Nat.pos_of_ne_zero az) _,by decide⟩
  let items := [(PositiveRatio.ofNat a (Nat.pos_of_ne_zero az),1),(PositiveRatio.ofNat b (Nat.pos_of_ne_zero bz),1)]
  have sum : QProb.LE (RationalAMGM.weightedSum items) (QProb.scale (RationalAMGM.totalWeight items) mean.toQProb) := by
    simp only [items,mean,RationalAMGM.weightedSum,RationalAMGM.totalWeight,PositiveRatio.toQProb,
      PositiveRatio.ofNat,QProb.scale,QProb.LE,QProb.add,QProb.zero,Nat.mul_one,Nat.one_mul,Nat.add_zero]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  have bound := RationalAMGM.weightedProduct_le_mean items mean sum
  simp only [items,mean,RationalAMGM.weightedProduct,RationalAMGM.totalWeight,PositiveRatio.LE,
    PositiveRatio.mul,PositiveRatio.ofNat,PositiveRatio.one,PositiveRatio.pow,PositiveRatio.toQProb,
    QProb.LE,Nat.pow_one,Nat.mul_one] at bound
  simpa only [Nat.mul_comm] using bound

/-- Three selected coordinates contribute at most one twenty-seventh
of the cube of their combined mass. Zero coordinates give zero
product and need no positive-ratio logarithm. -/
theorem triple_tickets_le (a b c : Nat) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  by_cases az : a = 0
  · simp [az]
  by_cases bz : b = 0
  · simp [bz]
  by_cases cz : c = 0
  · simp [cz]
  let mean : PositiveRatio := ⟨a+b+c,3,Nat.add_pos_left (Nat.add_pos_left (Nat.pos_of_ne_zero az) _) _,by decide⟩
  let items := [(PositiveRatio.ofNat a (Nat.pos_of_ne_zero az),1),(PositiveRatio.ofNat b (Nat.pos_of_ne_zero bz),1),
    (PositiveRatio.ofNat c (Nat.pos_of_ne_zero cz),1)]
  have sum : QProb.LE (RationalAMGM.weightedSum items) (QProb.scale (RationalAMGM.totalWeight items) mean.toQProb) := by
    simp only [items,mean,RationalAMGM.weightedSum,RationalAMGM.totalWeight,PositiveRatio.toQProb,
      PositiveRatio.ofNat,QProb.scale,QProb.LE,QProb.add,QProb.zero,Nat.mul_one,Nat.one_mul,
      Nat.add_assoc,Nat.add_zero]
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  have bound := RationalAMGM.weightedProduct_le_mean items mean sum
  simp only [items,mean,RationalAMGM.weightedProduct,RationalAMGM.totalWeight,PositiveRatio.LE,
    PositiveRatio.mul,PositiveRatio.ofNat,PositiveRatio.one,PositiveRatio.pow,PositiveRatio.toQProb,
    QProb.LE,Nat.pow_one,Nat.mul_one,Nat.add_assoc] at bound
  calc
    _ = (a*(b*c))*27 := by ac_rfl
    _ ≤ (a+(b+c))^3 := bound
    _ = _ := by rw [Nat.add_assoc]

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} (order : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) : Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) : Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (a b : QProb) : Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- Product of both weights on the heavy-to-heavy flip support. -/
def doubleTerm (w : Distance.Weights 5) : QProb :=
  ⟨w.num 0*w.num 1,w.den*w.den,Nat.mul_pos w.positive w.positive⟩

/-- Product of the three weights from the first heavy word to the light word. -/
def tripleTerm (w : Distance.Weights 5) : QProb :=
  ⟨w.num 2*w.num 3*w.num 4,w.den*w.den*w.den,Nat.mul_pos (Nat.mul_pos w.positive w.positive) w.positive⟩

private def quarter : QProb := ⟨1,4,by decide⟩
private def inverseHeavySq : QProb := ⟨25,4,by decide⟩

/-- Candidate cubic correction for the first heavy word, in nats. -/
def firstObjective (w : Distance.Weights 5) : ConstructiveReal :=
  mul (qreal inverseHeavySq) (add (qreal (doubleTerm w)) (mul lnTwo (qreal (tripleTerm w))))

/-- Candidate cubic correction for the second heavy word, in nats.
Its transfer to the light word has degree five and drops out. -/
def secondObjective (w : Distance.Weights 5) : ConstructiveReal :=
  mul (qreal inverseHeavySq) (qreal (doubleTerm w))

/-- The single mixed objective already bounds the two directions.
We majorize the two squared and cubed mass shares by their first
powers after applying the sharp separate AM–GM inequalities. -/
theorem double_add_triple_le_quarter (w : Distance.Weights 5) :
    QProb.LE (QProb.add (doubleTerm w) (tripleTerm w)) quarter := by
  let a := w.num 0
  let b := w.num 1
  let c := w.num 2
  let d := w.num 3
  let e := w.num 4
  let N := w.den
  let t := a+b
  let s := c+d+e
  have total : t+s = N := by
    have read := w.total
    change a+(b+(c+(d+(e+0)))) = N at read
    simpa only [t,s,N,Nat.add_zero,Nat.add_assoc] using read
  have tBound : t ≤ N := total ▸ Nat.le_add_right t s
  have sBound : s ≤ N := total ▸ Nat.le_add_left s t
  have termTwo : 4*(a*b*N) ≤ t*(N*N) := calc
    _ = (4*(a*b))*N := by ac_rfl
    _ ≤ t^2*N := Nat.mul_le_mul_right _ (double_tickets_le a b)
    _ = (t*t)*N := by rw [Nat.pow_succ,Nat.pow_one]
    _ ≤ (t*N)*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tBound)
    _ = _ := by ac_rfl
  have termThree : 4*(c*d*e) ≤ s*(N*N) := calc
    _ ≤ 27*(c*d*e) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ s^3 := triple_tickets_le c d e
    _ = s*(s*s) := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul sBound sBound)
  have all : 4*(a*b*N+c*d*e) ≤ N*N*N := by
    rw [Nat.mul_add]
    refine Nat.le_trans (Nat.add_le_add termTwo termThree) ?_
    rw [← Nat.add_mul,total]
    exact Nat.le_of_eq (by ac_rfl)
  change ((a*b)*(N*N*N)+(c*d*e)*(N*N))*4 ≤ 1*((N*N)*(N*N*N))
  calc
    _ = (4*(a*b*N+c*d*e))*(N*N) := by
      simp only [Nat.mul_add,Nat.add_mul]
      congr 1 <;> ac_rfl
    _ ≤ (N*N*N)*(N*N) := Nat.mul_le_mul_right _ all
    _ = _ := by rw [Nat.one_mul]; ac_rfl

private theorem nat_log_two_unit : LE lnTwo one :=
  (le_congr (one_mul lnTwo) coefficient_mul_lnTwo).mp
    (mul_le_mul_nonnegative_right
      (le_trans (qreal_le (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower)
      RationalLogSecant.one_le_limit)

/-- Both candidate objectives are bounded by the same coefficient. -/
theorem cubic_objective_upper (w : Distance.Weights 5) :
    LE (firstObjective w) (qreal ⟨25,16,by decide⟩) ∧
      LE (secondObjective w) (qreal ⟨25,16,by decide⟩) := by
  have thirdUp := (le_congr (equiv_refl _) (one_mul _)).mp
    (mul_le_mul_nonnegative_right (qreal_le (QProb.zero_le (tripleTerm w))) nat_log_two_unit)
  have secondUp : QProb.LE (doubleTerm w) quarter :=
    QProb.le_trans (QProb.le_add_left _ _) (double_add_triple_le_quarter w)
  have upper := (le_congr (equiv_refl _) (qreal_add _ _)).mp
    (add_le_add (le_refl (qreal (doubleTerm w))) thirdUp)
  have scaled := qreal_le (QProb.zero_le inverseHeavySq)
  have exactValue : Equiv (mul (qreal inverseHeavySq) (qreal quarter)) (qreal ⟨25,16,by decide⟩) :=
    equiv_trans (qreal_mul _ _) (qreal_eq
      (show QProb.Equiv (QProb.mul inverseHeavySq quarter) ⟨25,16,by decide⟩ by decide +kernel))
  exact ⟨(le_congr (equiv_refl _) exactValue).mp
      (mul_le_mul_nonnegative scaled (le_trans upper (qreal_le (double_add_triple_le_quarter w)))),
    (le_congr (equiv_refl _) exactValue).mp (mul_le_mul_nonnegative scaled (qreal_le secondUp))⟩

/-- The exact rational maximizing direction puts half the weight on
each coordinate of the two-flip move between the two heavy words. -/
def pairDirection : Distance.Weights 5 :=
  ⟨fun i => if i.val < 2 then 1 else 0,2,by decide,by decide +kernel⟩

theorem cubic_objective_attained :
    Equiv (firstObjective pairDirection) (qreal ⟨25,16,by decide⟩) ∧
      Equiv (secondObjective pairDirection) (qreal ⟨25,16,by decide⟩) := by
  have double : Equiv (qreal (doubleTerm pairDirection)) (qreal quarter) := qreal_eq (show QProb.Equiv (doubleTerm pairDirection) quarter by decide +kernel)
  have triple : Equiv (qreal (tripleTerm pairDirection)) zero :=
    qreal_eq (show QProb.Equiv (tripleTerm pairDirection) QProb.zero by decide +kernel)
  have combine := equiv_trans (add_congr double (equiv_trans (mul_congr (equiv_refl lnTwo) triple) (mul_zero _)))
    (add_zero _)
  have out := equiv_trans (qreal_mul inverseHeavySq quarter)
    (qreal_eq (show QProb.Equiv (QProb.mul inverseHeavySq quarter) ⟨25,16,by decide⟩ by decide +kernel))
  exact ⟨equiv_trans (mul_congr (equiv_refl _) combine) out,equiv_trans (mul_congr (equiv_refl _) double) out⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
