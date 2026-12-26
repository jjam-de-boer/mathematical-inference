import Thesis.Examples.OppositeBowPointIdentification.RationalConstraints
import Thesis.Probability.RationalSquareRoot

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Exact constraints along the opposite-bow family

Use the factual probability q of A ⊕ B being true as the parameter.
The range 31/60 ≤ q ≤ 7/12 corresponds to 1/32 ≤ s ≤ 1/8 for
s = (2q − 1)/(4q − 1). The three factual sign means are
−1/8, 1 − 2q, and (4q − 1)/8. All computations use finite integer
arithmetic and exact rational presentations.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

structure FamilyParameter where
  joint : QProb
  lower : 31 * joint.den ≤ 60 * joint.num
  upper : 12 * joint.num ≤ 7 * joint.den

/-- The sign mean determines the underlying Boolean success probability. -/
theorem signed_injective {p q : QProb} (same : signed p ≈ₛ signed q) : QProb.Equiv p q := by
  change ((p.den : Int) - 2 * p.num) * q.den = ((q.den : Int) - 2 * q.num) * p.den at same
  simp only [Int.sub_mul, Int.mul_assoc] at same
  rw [Int.mul_comm (q.den : Int) (p.den : Int)] at same
  have crossed : (p.num : Int) * q.den = (q.num : Int) * p.den := by omega
  exact Int.ofNat_inj.mp (by simpa only [Int.natCast_mul] using crossed)

private theorem add_cancel {base x y : SignedRatio} (same : base +ₛ x ≈ₛ base +ₛ y) : x ≈ₛ y := by
  simp only [SignedRatio.Equiv, SignedRatio.add, Int.natCast_mul, Int.add_mul] at same
  have eqBase : (base.num * (x.den : Int)) * ((base.den : Int) * y.den) =
      (base.num * (y.den : Int)) * ((base.den : Int) * x.den) := by ac_rfl
  rw [eqBase, Int.add_right_inj] at same
  have cancelled : ((base.den : Int) * base.den) * (x.num * (y.den : Int)) =
      ((base.den : Int) * base.den) * (y.num * (x.den : Int)) := by
    calc
      _ = (x.num * (base.den : Int)) * ((base.den : Int) * y.den) := by ac_rfl
      _ = (y.num * (base.den : Int)) * ((base.den : Int) * x.den) := same
      _ = _ := by ac_rfl
  have positive : 0 < (base.den : Int) := by have := base.den_pos; omega
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos positive positive)) cancelled

private theorem scale_cancel {factor x y : SignedRatio} (nonzero : factor.num ≠ 0)
    (same : factor *ₛ x ≈ₛ factor *ₛ y) : x ≈ₛ y := by
  simp only [SignedRatio.Equiv, SignedRatio.mul, Int.natCast_mul] at same
  have crossed : (factor.num * (factor.den : Int)) * (x.num * (y.den : Int)) =
      (factor.num * (factor.den : Int)) * (y.num * (x.den : Int)) := by
    calc
      _ = (factor.num * x.num) * ((factor.den : Int) * y.den) := by ac_rfl
      _ = (factor.num * y.num) * ((factor.den : Int) * x.den) := same
      _ = _ := by ac_rfl
  have h : (factor.den : Int) ≠ 0 := by have := factor.den_pos; omega
  exact Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero nonzero h) crossed

private theorem cancel_corner {shift target : SignedRatio} {joint : QProb} (pos : 0 < joint.num)
    (same : meanA +ₛ (twice *ₛ shift) *ₛ asSigned joint ≈ₛ
      meanA +ₛ (twice *ₛ target) *ₛ asSigned joint) : shift ≈ₛ target := by
  have cancelled := add_cancel same
  have rearranged := SignedRatio.equiv_trans (SignedRatio.mul_comm ..)
    (SignedRatio.equiv_trans cancelled (SignedRatio.mul_comm ..))
  apply scale_cancel (factor := twice) (by decide)
  apply scale_cancel (factor := asSigned joint) (by change (joint.num : Int) ≠ 0; omega)
  exact rearranged

private theorem neg_neg (x : SignedRatio) : SignedRatio.neg (SignedRatio.neg x) ≈ₛ x := by
  simp only [SignedRatio.Equiv, SignedRatio.neg, Int.neg_neg]

private def quarter : SignedRatio := ⟨1, 4, by decide⟩

namespace FamilyParameter

variable (p : FamilyParameter)

theorem half_lt : p.joint.den < 2 * p.joint.num := by
  have := p.lower
  have := p.joint.den_pos
  omega

theorem num_lt_den : p.joint.num < p.joint.den := by
  have := p.upper
  have := p.joint.den_pos
  omega

abbrev gap := 2 * p.joint.num - p.joint.den
abbrev squareDen := 4 * p.joint.num - p.joint.den

theorem gap_pos : 0 < p.gap := by
  have := p.half_lt
  change 0 < 2 * p.joint.num - p.joint.den
  omega

theorem squareDen_pos : 0 < p.squareDen := by
  have := p.half_lt
  change 0 < 4 * p.joint.num - p.joint.den
  omega

/-- This is the parameter whose rational square root decides ambiguity. -/
def squareParameter : QProb := ⟨p.gap, p.squareDen, p.squareDen_pos⟩

def childMean : SignedRatio := ⟨4 * (p.joint.num : Int) - p.joint.den, 8 * p.joint.den, by
  have := p.joint.den_pos
  omega⟩

/-- Risk attained by the true-corner interaction. -/
def andRisk : QProb := ⟨p.joint.num, 2 * p.joint.den, by have := p.joint.den_pos; omega⟩

/-- Risk attained by the XOR interaction, equal to the factual B risk. -/
def xorRisk : QProb :=
  ⟨9 * p.joint.den - 4 * p.joint.num, 16 * p.joint.den, by have := p.joint.den_pos; omega⟩

def complement : QProb := ⟨p.joint.den - p.joint.num, p.joint.den, p.joint.den_pos⟩

theorem risk_distinct : ¬ QProb.Equiv p.andRisk p.xorRisk := by
  intro same
  have bound := p.upper
  have den := p.joint.den_pos
  have clear : 8 * p.joint.num = 9 * p.joint.den - 4 * p.joint.num := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide : 0 < 2) den)
    change p.joint.num * (16 * p.joint.den) =
      (9 * p.joint.den - 4 * p.joint.num) * (2 * p.joint.den) at same
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using same
  omega

theorem noIncomingIndependent : ¬ (meanA *ₛ signed p.joint ≈ₛ p.childMean) := by
  intro same
  have cross := Int.eq_of_mul_eq_mul_right (a := (8 * p.joint.den : Nat))
    (by have := p.joint.den_pos; omega) (by
      change ((-1 : Int) * ((p.joint.den : Int) - 2 * p.joint.num)) * ↑(8 * p.joint.den) =
        (4 * (p.joint.num : Int) - p.joint.den) * ↑(8 * p.joint.den) at same
      exact same)
  have := p.half_lt
  omega

theorem noOutgoingIndependent : ¬ (p.childMean *ₛ signed p.joint ≈ₛ meanA) := by
  intro same
  let d := p.joint.den
  let n := p.joint.num
  have dpos : 0 < d := p.joint.den_pos
  have upper : 12 * n ≤ 7 * d := p.upper
  have lower : d < 2 * n := p.half_lt
  have exactProduct : p.squareDen * p.gap = d * d := by
    have raw : (4 * (n : Int) - d) * (2 * (n : Int) - d) = (d : Int) * d := by
      change ((4 * (n : Int) - d) * ((d : Int) - 2 * n)) * 8 =
        (-1 : Int) * ↑((8 * d) * d) at same
      simp only [Int.natCast_mul, Int.neg_one_mul] at same
      have flipped : (4 * (n : Int) - d) * (2 * (n : Int) - d) =
          -((4 * (n : Int) - d) * ((d : Int) - 2 * n)) := by
        rw [← Int.mul_neg]
        congr 1
        omega
      rw [flipped]
      change ((4 * (n : Int) - d) * ((d : Int) - 2 * n)) * 8 = -(8 * (d : Int) * d) at same
      rw [Int.mul_assoc (8 : Int)] at same
      omega
    exact Int.ofNat_inj.mp (by
      simp only [Int.natCast_mul, FamilyParameter.squareDen, FamilyParameter.gap,
        Int.natCast_sub (show p.joint.den ≤ 4 * p.joint.num by change d ≤ 4 * n; omega),
        Int.natCast_sub (show p.joint.den ≤ 2 * p.joint.num by exact Nat.le_of_lt lower)]
      exact raw)
  have small : p.squareDen ≤ 2 * d := by change 4 * n - d ≤ 2 * d; omega
  have smaller : 2 * p.gap < d := by change 2 * (2 * n - d) < d; omega
  have impossible : p.squareDen * p.gap < d * d := calc
    _ ≤ (2 * d) * p.gap := Nat.mul_le_mul_right p.gap small
    _ = (2 * p.gap) * d := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right smaller dpos
  exact Nat.ne_of_lt impossible exactProduct

/-- The expected XOR moment identity gives an actual nonnegative
rational square root, even if the original incoming sign was negative. -/
theorem square_of_xor (r : SignedRatio)
    (constraint : meanA *ₛ signed p.joint ≈ₛ p.childMean *ₛ (r *ₛ r)) :
    QProb.Equiv (QProb.mul ⟨r.num.natAbs, r.den, r.den_pos⟩ ⟨r.num.natAbs, r.den, r.den_pos⟩)
      p.squareParameter := by
  let d := p.joint.den
  let n := p.joint.num
  have lo : d < 2 * n := p.half_lt
  have den := p.joint.den_pos
  have same : (2 * (n : Int) - d) * ((r.den : Int) * r.den) =
      (4 * (n : Int) - d) * (r.num * r.num) := by
    apply Int.eq_of_mul_eq_mul_left (a := (8 : Int) * d) (by omega)
    change ((-1 : Int) * ((d : Int) - 2 * n)) * ↑((8 * d) * (r.den * r.den)) =
      ((4 * (n : Int) - d) * (r.num * r.num)) * ↑(8 * d) at constraint
    simp only [Int.natCast_mul, Int.neg_one_mul] at constraint
    rw [show (2 * (n : Int) - d) = -((d : Int) - 2 * n) by omega]
    calc
      _ = (-((d : Int) - 2 * n)) * ((8 * (d : Int)) * ((r.den : Int) * r.den)) := by ac_rfl
      _ = ((4 * (n : Int) - d) * (r.num * r.num)) * (8 * (d : Int)) := constraint
      _ = _ := Int.mul_comm ..
  have cleared : (p.gap : Int) * ((r.den : Int) * r.den) =
      (p.squareDen : Int) * (r.num * r.num) := by
    simp only [FamilyParameter.gap, FamilyParameter.squareDen,
      Int.natCast_sub (show p.joint.den ≤ 2 * p.joint.num by exact Nat.le_of_lt lo),
      Int.natCast_sub (show p.joint.den ≤ 4 * p.joint.num by change d ≤ 4 * n; omega),
      Int.natCast_mul]
    exact same
  have absolute := congrArg Int.natAbs cleared
  change (r.num.natAbs * r.num.natAbs) * p.squareDen = p.gap * (r.den * r.den)
  rw [Nat.mul_comm (r.num.natAbs * r.num.natAbs)]
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using absolute.symm

theorem xor_probability (risk : QProb) (known : signed risk ≈ₛ p.childMean) :
    QProb.Equiv risk p.xorRisk := by
  apply signed_injective
  refine SignedRatio.equiv_trans known ?_
  have bounded := p.upper
  have den := p.joint.den_pos
  have subtract : 4 * p.joint.num ≤ 9 * p.joint.den := by omega
  have numerator : ((16 * p.joint.den : Nat) : Int) -
      2 * ((9 * p.joint.den - 4 * p.joint.num : Nat) : Int) =
      2 * (4 * (p.joint.num : Int) - p.joint.den) := by
    simp only [Int.natCast_sub subtract, Int.natCast_mul]
    omega
  change (4 * (p.joint.num : Int) - p.joint.den) * ↑(16 * p.joint.den) =
    ((↑(16 * p.joint.den : Nat) : Int) - 2 * ↑(9 * p.joint.den - 4 * p.joint.num : Nat)) * ↑(8 * p.joint.den)
  rw [numerator]
  simp only [Int.natCast_mul]
  change (4 * (p.joint.num : Int) - p.joint.den) * (16 * p.joint.den) =
    (2 * (4 * (p.joint.num : Int) - p.joint.den)) * (8 * p.joint.den)
  rw [show (16 : Int) = 2 * 8 from rfl]
  ac_rfl

theorem cornerMean : meanA +ₛ (twice *ₛ quarter) *ₛ asSigned p.joint ≈ₛ p.childMean := by
  let halfJoint : SignedRatio := ⟨p.joint.num, 2 * p.joint.den, by have := p.joint.den_pos; omega⟩
  have reduced : (twice *ₛ quarter) *ₛ asSigned p.joint ≈ₛ halfJoint := by
    change (2 * (p.joint.num : Int)) * ↑(2 * p.joint.den) = p.joint.num * ↑(4 * p.joint.den)
    simp only [Int.natCast_mul]
    change (2 * (p.joint.num : Int)) * (2 * p.joint.den) = p.joint.num * (4 * p.joint.den)
    rw [show (4 : Int) = 2 * 2 from rfl]
    ac_rfl
  refine SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) reduced) ?_
  have numerator : (-1 : Int) * ↑(2 * p.joint.den) + (p.joint.num : Int) * 8 =
      2 * (4 * (p.joint.num : Int) - p.joint.den) := by
    simp only [Int.natCast_mul]
    omega
  change ((-1 : Int) * ↑(2 * p.joint.den) + (p.joint.num : Int) * 8) * ↑(8 * p.joint.den) =
    (4 * (p.joint.num : Int) - p.joint.den) * ↑(8 * (2 * p.joint.den))
  rw [numerator]
  simp only [Int.natCast_mul]
  change (2 * (4 * (p.joint.num : Int) - p.joint.den)) * (8 * p.joint.den) =
    (4 * (p.joint.num : Int) - p.joint.den) * (8 * (2 * p.joint.den))
  ac_rfl

private def complementShift : SignedRatio :=
  ⟨(p.joint.den : Int) - 2 * p.joint.num, 8 * p.complement.num, by
    have := p.num_lt_den
    change 0 < 8 * (p.joint.den - p.joint.num)
    omega⟩

private theorem complementMean :
    SignedRatio.neg (meanA +ₛ (twice *ₛ p.complementShift) *ₛ asSigned p.complement) ≈ₛ p.childMean := by
  let correction : SignedRatio := ⟨(p.joint.den : Int) - 2 * p.joint.num, 4 * p.joint.den, by
    have := p.joint.den_pos
    omega⟩
  have simplified : (twice *ₛ p.complementShift) *ₛ asSigned p.complement ≈ₛ correction := by
    change (2 * ((p.joint.den : Int) - 2 * p.joint.num) * p.complement.num) * ↑(4 * p.joint.den) =
      ((p.joint.den : Int) - 2 * p.joint.num) * ↑((1 * (8 * p.complement.num)) * p.joint.den)
    simp only [Nat.one_mul, Int.natCast_mul]
    change (2 * ((p.joint.den : Int) - 2 * p.joint.num) * p.complement.num) * (4 * p.joint.den) =
      ((p.joint.den : Int) - 2 * p.joint.num) * ((8 * p.complement.num) * p.joint.den)
    rw [show (8 : Int) = 2 * 4 from rfl]
    ac_rfl
  refine SignedRatio.equiv_trans (SignedRatio.neg_congr (SignedRatio.add_congr (SignedRatio.equiv_refl _) simplified)) ?_
  have numerator : -((-1 : Int) * ↑(4 * p.joint.den) +
      ((p.joint.den : Int) - 2 * p.joint.num) * 8) =
      4 * (4 * (p.joint.num : Int) - p.joint.den) := by
    simp only [Int.natCast_mul]
    omega
  change (-((-1 : Int) * ↑(4 * p.joint.den) +
      ((p.joint.den : Int) - 2 * p.joint.num) * 8)) * ↑(8 * p.joint.den) =
    (4 * (p.joint.num : Int) - p.joint.den) * ↑(8 * (4 * p.joint.den))
  rw [numerator]
  simp only [Int.natCast_mul]
  change (4 * (4 * (p.joint.num : Int) - p.joint.den)) * (8 * p.joint.den) =
    (4 * (p.joint.num : Int) - p.joint.den) * (8 * (4 * p.joint.den))
  ac_rfl

/-- For a true corner the shift has probability 3/8 and its incoming
trigger has probability 3/4. The causal risk is then q/2. -/
theorem cornerRisk (shift input output : QProb)
    (a : signed shift *ₛ signed input ≈ₛ meanA)
    (j : signed (QProb.mul input output) ≈ₛ signed p.joint)
    (b : (signed shift *ₛ signed input) +ₛ
      (twice *ₛ signed shift) *ₛ asSigned (QProb.mul input output) ≈ₛ p.childMean) :
    QProb.Equiv (QProb.mul shift output) p.andRisk := by
  have joint := signed_injective j
  have target := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.add_congr a
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (asSigned_congr joint))))
    (SignedRatio.equiv_trans b (SignedRatio.equiv_symm p.cornerMean))
  have shiftMean := cancel_corner (joint := p.joint) (by have := p.half_lt; omega) target
  have shiftVal : QProb.Equiv shift ⟨3, 8, by decide⟩ :=
    signed_injective (SignedRatio.equiv_trans shiftMean (by decide +kernel))
  have forced := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_congr shiftMean (SignedRatio.equiv_refl _))) a
  have inputVal : QProb.Equiv input ⟨3, 4, by decide⟩ := by
    simp only [SignedRatio.Equiv, SignedRatio.mul, signed, quarter, meanA, QProb.Equiv,
      Int.natCast_mul, Int.one_mul] at forced ⊢
    omega
  have pushed := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_congr inputVal (QProb.equiv_refl _))) joint
  refine QProb.equiv_trans (QProb.mul_congr shiftVal (QProb.equiv_refl _)) ?_
  change (3 * output.num) * (2 * p.joint.den) = p.joint.num * (8 * output.den)
  change (3 * output.num) * p.joint.den = p.joint.num * (4 * output.den) at pushed
  calc
    _ = 2 * ((3 * output.num) * p.joint.den) := by ac_rfl
    _ = 2 * (p.joint.num * (4 * output.den)) := by rw [pushed]
    _ = _ := by rw [show (8 : Nat) = 2 * 4 from rfl]; ac_rfl

theorem noComplementCorner (shift input output : QProb)
    (a : signed shift *ₛ signed input ≈ₛ meanA)
    (j : SignedRatio.neg (signed (QProb.mul input output)) ≈ₛ signed p.joint)
    (b : SignedRatio.neg ((signed shift *ₛ signed input) +ₛ
      (twice *ₛ signed shift) *ₛ asSigned (QProb.mul input output)) ≈ₛ p.childMean) : False := by
  let d := p.joint.den
  let n := p.joint.num
  have lo : d < 2 * n := p.half_lt
  have hi : 12 * n ≤ 7 * d := p.upper
  have nLe : n ≤ d := Nat.le_of_lt p.num_lt_den
  have complementSign : SignedRatio.neg (signed p.joint) ≈ₛ signed p.complement := by
    change (-((d : Int) - 2 * n)) * d = ((d : Int) - 2 * ((d - n : Nat) : Int)) * d
    rw [Int.natCast_sub nLe]
    congr 1
    omega
  have joint := signed_injective (SignedRatio.equiv_trans (SignedRatio.equiv_symm (neg_neg _))
    (SignedRatio.equiv_trans (SignedRatio.neg_congr j) complementSign))
  have target := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.neg_congr (SignedRatio.add_congr a
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (asSigned_congr joint)))))
    (SignedRatio.equiv_trans b (SignedRatio.equiv_symm p.complementMean))
  have shiftMean := cancel_corner (joint := p.complement) (by
    change 0 < d - n
    exact Nat.sub_pos_of_lt p.num_lt_den)
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (neg_neg _))
      (SignedRatio.equiv_trans (SignedRatio.neg_congr target) (neg_neg _)))
  have forced := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_congr shiftMean (SignedRatio.equiv_refl _))) a
  have equation : (p.gap : Int) * ((input.den : Int) - 2 * input.num) = (p.complement.num : Int) * input.den := by
    change (((d : Int) - 2 * n) * ((input.den : Int) - 2 * input.num)) * 8 =
      (-1 : Int) * ↑((8 * p.complement.num) * input.den) at forced
    simp only [Int.natCast_mul, Int.neg_one_mul] at forced
    change (((d : Int) - 2 * n) * ((input.den : Int) - 2 * input.num)) * 8 =
      -(8 * (p.complement.num : Int) * input.den) at forced
    have same : (p.gap : Int) = -((d : Int) - 2 * n) := by
      change ((2 * n - d : Nat) : Int) = _
      rw [Int.natCast_sub (Nat.le_of_lt lo), Int.natCast_mul]
      omega
    rw [same, Int.neg_mul]
    have rearranged : ((8 : Int) * p.complement.num) * input.den =
        (p.complement.num : Int) * input.den * 8 := by ac_rfl
    rw [rearranged] at forced
    omega
  have incoming : (0 : Int) < input.den := by have := input.den_pos; omega
  have strict : (p.gap : Int) < p.complement.num := by
    change ((2 * n - d : Nat) : Int) < ((d - n : Nat) : Int)
    rw [Int.natCast_sub (Nat.le_of_lt lo), Int.natCast_sub nLe, Int.natCast_mul]
    omega
  have impossible : (p.gap : Int) * ((input.den : Int) - 2 * input.num) <
      (p.complement.num : Int) * input.den :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
      (Int.mul_lt_mul_of_pos_right strict incoming)
  exact Int.ne_of_lt impossible equation

end FamilyParameter
end Thesis.Causality.Examples.OppositeBowPointIdentification
