import Thesis.Examples.OppositeBowPointIdentification.FamilyConstraints

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Constructing the local rates of the two fitting tables

The AND table uses the incoming rate 3/4 and the private shift 3/8.
With a supplied square root h, the XOR table uses incoming, private
and outgoing sign means h, −1/(8h), and (1−2q)/h. The parameter
bounds ensure all three are valid Bernoulli signs.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:70 " *ₛ " => SignedRatio.mul

structure ArmRates where
  shift : QProb
  outgoing : QProb
  incoming : QProb
  shiftBound : shift.num ≤ shift.den
  outgoingBound : outgoing.num ≤ outgoing.den
  incomingBound : incoming.num ≤ incoming.den

namespace FamilyParameter

variable (p : FamilyParameter)

def andRates : ArmRates where
  shift := ⟨3, 8, by decide⟩
  incoming := ⟨3, 4, by decide⟩
  outgoing := ⟨4 * p.joint.num, 3 * p.joint.den, by have := p.joint.den_pos; omega⟩
  shiftBound := by decide
  incomingBound := by decide
  outgoingBound := by
    have := p.upper
    change 4 * p.joint.num ≤ 3 * p.joint.den
    omega

theorem andRates_joint : QProb.Equiv (QProb.mul p.andRates.incoming p.andRates.outgoing) p.joint := by
  change (3 * (4 * p.joint.num)) * p.joint.den = p.joint.num * (4 * (3 * p.joint.den))
  ac_rfl

theorem andRates_parent : signed p.andRates.shift *ₛ signed p.andRates.incoming ≈ₛ meanA := by
  change signed ⟨3, 8, by decide⟩ *ₛ signed ⟨3, 4, by decide⟩ ≈ₛ meanA
  decide +kernel

theorem andRates_forced : QProb.Equiv (QProb.mul p.andRates.shift p.andRates.outgoing) p.andRisk := by
  change (3 * (4 * p.joint.num)) * (2 * p.joint.den) = p.joint.num * (8 * (3 * p.joint.den))
  rw [show (8 : Nat) = 4 * 2 from rfl]
  ac_rfl

theorem root_pos (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) : 0 < root.num := by
  have positive : 0 < (QProb.mul root root).num := (QProb.equiv_num_pos_iff square).mpr p.gap_pos
  exact Nat.pos_of_ne_zero (fun zero => by simp [QProb.mul, zero] at positive)

theorem root_small (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    root.num < root.den := by
  change root.num * root.num * p.squareDen = p.gap * (root.den * root.den) at square
  apply Nat.lt_of_not_ge
  intro large
  have param : p.gap < p.squareDen := by
    have := p.half_lt
    change 2 * p.joint.num - p.joint.den < 4 * p.joint.num - p.joint.den
    omega
  have impossible : root.num * root.num * p.squareDen < root.num * root.num * p.squareDen := calc
    _ = p.gap * (root.den * root.den) := square
    _ < p.squareDen * (root.den * root.den) := Nat.mul_lt_mul_of_pos_right param (Nat.mul_pos root.den_pos root.den_pos)
    _ ≤ _ := by
      rw [Nat.mul_comm (root.num * root.num)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul large large)
  exact Nat.lt_irrefl _ impossible

theorem root_large (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    root.den < 6 * root.num := by
  change root.num * root.num * p.squareDen = p.gap * (root.den * root.den) at square
  apply Nat.lt_of_not_ge
  intro small
  have param : p.squareDen < 36 * p.gap := by
    have := p.lower
    have := p.half_lt
    have := p.joint.den_pos
    change 4 * p.joint.num - p.joint.den < 36 * (2 * p.joint.num - p.joint.den)
    omega
  have positive := p.root_pos root square
  have impossible : (root.num * root.num) * p.squareDen < (root.num * root.num) * p.squareDen := calc
    _ < (root.num * root.num) * (36 * p.gap) := Nat.mul_lt_mul_of_pos_left param (Nat.mul_pos positive positive)
    _ = p.gap * ((6 * root.num) * (6 * root.num)) := by
      rw [show (36 : Nat) = 6 * 6 from rfl]
      ac_rfl
    _ ≤ p.gap * (root.den * root.den) := Nat.mul_le_mul_left _ (Nat.mul_le_mul small small)
    _ = _ := square.symm
  exact Nat.lt_irrefl _ impossible

def xorRates (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) : ArmRates where
  shift := ⟨8 * root.num + root.den, 16 * root.num, by have := p.root_pos root square; omega⟩
  incoming := ⟨root.den - root.num, 2 * root.den, by have := root.den_pos; omega⟩
  outgoing := ⟨root.num * p.joint.den + p.gap * root.den, 2 * (root.num * p.joint.den),
    Nat.mul_pos (by decide) (Nat.mul_pos (p.root_pos root square) p.joint.den_pos)⟩
  shiftBound := by
    have := p.root_large root square
    change 8 * root.num + root.den ≤ 16 * root.num
    omega
  incomingBound := by change root.den - root.num ≤ 2 * root.den; omega
  outgoingBound := by
    have scaled : 6 * p.gap ≤ p.joint.den := by
      have := p.upper
      change 6 * (2 * p.joint.num - p.joint.den) ≤ p.joint.den
      omega
    have product : p.gap * root.den ≤ root.num * p.joint.den := calc
      _ ≤ p.gap * (6 * root.num) := Nat.mul_le_mul_left _ (Nat.le_of_lt (p.root_large root square))
      _ = root.num * (6 * p.gap) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ scaled
    change root.num * p.joint.den + p.gap * root.den ≤ 2 * (root.num * p.joint.den)
    omega

private theorem incomingSign (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    signed (p.xorRates root square).incoming ≈ₛ asSigned root := by
  have le := Nat.le_of_lt (p.root_small root square)
  have numerator : ((2 * root.den : Nat) : Int) - 2 * ((root.den - root.num : Nat) : Int) =
      2 * (root.num : Int) := by
    rw [Int.natCast_sub le, Int.natCast_mul]
    omega
  change (↑(2 * root.den : Nat) - 2 * ↑(root.den - root.num : Nat)) * (root.den : Int) =
    (root.num : Int) * ↑(2 * root.den : Nat)
  rw [numerator, Int.natCast_mul]
  change (2 * (root.num : Int)) * root.den = (root.num : Int) * (2 * root.den)
  ac_rfl

private theorem shiftNumerator (root : QProb) :
    ((16 * root.num : Nat) : Int) - 2 * ↑(8 * root.num + root.den : Nat) = -2 * (root.den : Int) := by
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

private theorem outputNumerator (root : QProb) :
    ((2 * (root.num * p.joint.den) : Nat) : Int) - 2 * ↑(root.num * p.joint.den + p.gap * root.den : Nat) =
      -2 * ((p.gap : Int) * root.den) := by
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

theorem xorRates_parent (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    signed (p.xorRates root square).shift *ₛ signed (p.xorRates root square).incoming ≈ₛ meanA := by
  refine SignedRatio.equiv_trans
    (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (p.incomingSign root square)) ?_
  change ((↑(16 * root.num : Nat) - 2 * ↑(8 * root.num + root.den : Nat)) * (root.num : Int)) * 8 =
    (-1 : Int) * ↑((16 * root.num) * root.den : Nat)
  rw [shiftNumerator, Int.natCast_mul, Int.natCast_mul]
  change ((-2 * (root.den : Int)) * root.num) * 8 = (-1 : Int) * ((16 * (root.num : Int)) * root.den)
  rw [show (-2 : Int) = (-1) * 2 from rfl, show (16 : Int) = 2 * 8 from rfl]
  ac_rfl

theorem xorRates_gate (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    signed (p.xorRates root square).incoming *ₛ signed (p.xorRates root square).outgoing ≈ₛ signed p.joint := by
  refine SignedRatio.equiv_trans
    (SignedRatio.mul_congr (p.incomingSign root square) (SignedRatio.equiv_refl _)) ?_
  change ((root.num : Int) * (↑(2 * (root.num * p.joint.den) : Nat) -
    2 * ↑(root.num * p.joint.den + p.gap * root.den : Nat))) * (p.joint.den : Int) =
    ((p.joint.den : Int) - 2 * p.joint.num) * ↑(root.den * (2 * (root.num * p.joint.den)) : Nat)
  have g : (p.gap : Int) = 2 * (p.joint.num : Int) - p.joint.den := by
    change ((2 * p.joint.num - p.joint.den : Nat) : Int) = _
    rw [Int.natCast_sub (Nat.le_of_lt p.half_lt), Int.natCast_mul]
    rfl
  rw [p.outputNumerator, show ((p.joint.den : Int) - 2 * p.joint.num) = -(p.gap : Int) by omega]
  simp only [Int.natCast_mul]
  change ((root.num : Int) * (-2 * ((p.gap : Int) * root.den))) * p.joint.den =
    -(p.gap : Int) * (root.den * (2 * (root.num * (p.joint.den : Int))))
  rw [show (-2 : Int) = (-1) * 2 from rfl, ← Int.neg_one_mul (p.gap : Int)]
  ac_rfl

theorem xorRates_child (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    signed (p.xorRates root square).outgoing *ₛ signed (p.xorRates root square).shift ≈ₛ p.childMean := by
  change root.num * root.num * p.squareDen = p.gap * (root.den * root.den) at square
  have h : (root.num : Int) * root.num * p.squareDen = (p.gap : Int) * (root.den * (root.den : Int)) := by
    simpa only [Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) square
  have squareDen : (p.squareDen : Int) = 4 * (p.joint.num : Int) - p.joint.den := by
    change ((4 * p.joint.num - p.joint.den : Nat) : Int) = _
    rw [Int.natCast_sub (by have := p.half_lt; omega), Int.natCast_mul]
    rfl
  change ((↑(2 * (root.num * p.joint.den) : Nat) - 2 * ↑(root.num * p.joint.den + p.gap * root.den : Nat)) *
    (↑(16 * root.num : Nat) - 2 * ↑(8 * root.num + root.den : Nat))) * ↑(8 * p.joint.den : Nat) =
    (4 * (p.joint.num : Int) - p.joint.den) * ↑((2 * (root.num * p.joint.den)) * (16 * root.num) : Nat)
  rw [p.outputNumerator, shiftNumerator, ← squareDen]
  simp only [Int.natCast_mul]
  change ((-2 * ((p.gap : Int) * root.den)) * (-2 * (root.den : Int))) * (8 * (p.joint.den : Int)) =
    (p.squareDen : Int) * ((2 * ((root.num : Int) * p.joint.den)) * (16 * (root.num : Int)))
  calc
    _ = (2 * (16 * (p.joint.den : Int))) * ((p.gap : Int) * (root.den * (root.den : Int))) := by
      calc
        _ = ((-2 : Int) * (-2)) * ((p.gap : Int) * (root.den * (root.den : Int))) * (8 * p.joint.den) := by
          ac_rfl
        _ = _ := by
          rw [show (-2 : Int) * (-2) = 2 * 2 from rfl, show (16 : Int) = 2 * 8 from rfl]
          ac_rfl
    _ = (2 * (16 * (p.joint.den : Int))) * ((root.num : Int) * root.num * p.squareDen) := by rw [← h]
    _ = _ := by ac_rfl

end FamilyParameter
end Thesis.Causality.Examples.OppositeBowPointIdentification
