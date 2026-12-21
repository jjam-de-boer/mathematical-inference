import Thesis.Probability.Distros.SharedSeedWeightedLagrangian
import Thesis.Probability.Distros.SharedSeedNonuniformLedger
import Thesis.Probability.Distros.SharedSeedLocalTransfer

/-!
# Log mass ratios for nonuniform accepted targets

Moving accepted mass from a centre to a destination changes the
seed ledger in the opposite direction. At the target law its
first entropy variation is the transferred mass times the log
of the centre's mass divided by the destination's mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProduct

local instance targetFlipWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The entropy score of an outgoing transfer in bits. The separate
positivity conditions for its log interpretation concern the target
cells, and do not require positive coordinate odds. -/
def flipScore (target : Distro (Word n)) (center word : Word n) : ExactLog :=
  ExactLog.sub (Code.targetScore target word) (Code.targetScore target center)

/-- The score is exactly the log mass ratio of the two supported target
words. -/
theorem flipScore_log_ratio (target : Distro (Word n)) (center word : Word n)
    (centerLive : 0 < (target.pmf center).num) (wordLive : 0 < (target.pmf word).num) :
    let high : PositiveRatio := ⟨(target.pmf center).num,(target.pmf center).den,
      centerLive,(target.pmf center).den_pos⟩
    let low : PositiveRatio := ⟨(target.pmf word).num,(target.pmf word).den,
      wordLive,(target.pmf word).den_pos⟩
    ExactLog.Equiv (flipScore target center word) (ExactLog.log (high.mul low.inv)) := by
  intro high low
  unfold flipScore
  rw [Code.targetScore_value target word wordLive,Code.targetScore_value target center centerLive]
  change ExactLog.Equiv (ExactLog.sub (ExactLog.log low.inv) (ExactLog.log high.inv)) _
  rw [ExactLog.sub,ExactLog.log_inv high,ExactLog.neg_neg,ExactLog.log_mul]
  rw [PositiveRatio.mul_comm]
  exact ExactLog.equiv_refl _

private theorem targetScoreCap_le_nat (target : Distro (Word n)) :
    ExactLog.LE (Code.targetScoreCap target)
      (ExactLog.ofSignedRatio (QProb.ofNat target.record.den).toSignedRatio) := by
  let D := target.record.den
  have within : D ≤ 2^D := Nat.le_of_lt Nat.lt_two_pow_self
  simpa only [Code.targetScoreCap,ExactLog.LE,ExactLog.log,ExactLog.ofSignedRatio,PositiveRatio.LE,
    PositiveRatio.ofNat,PositiveRatio.pow,PositiveRatio.toQProb,QProb.LE,QProb.ofNat,QProb.toSignedRatio,
    Int.toNat_natCast,Int.toNat_neg_natCast,Nat.pow_zero,Nat.pow_one,Nat.one_pow,Nat.mul_one,Nat.one_mul] using within

private theorem flipScore_bounded (target : Distro (Word n)) (center word : Word n)
    (centerLive : 0 < (target.pmf center).num) (wordLive : 0 < (target.pmf word).num) :
    ExactLog.LE (flipScore target center word)
      (ExactLog.ofSignedRatio (QProb.ofNat target.record.den).toSignedRatio) := by
  have cost := Code.targetScore_nonneg target center centerLive
  have sign : ExactLog.LE (ExactLog.neg (Code.targetScore target center)) ExactLog.zero :=
    (ExactLog.neg_le_neg_iff (Code.targetScore target center) ExactLog.zero).mpr cost
  have bound := ExactLog.add_le_add (Code.targetScore_le_cap target word wordLive) sign
  rw [ExactLog.add_zero] at bound
  exact ExactLog.le_trans bound (targetScoreCap_le_nat target)

/-- The actual degree-d destinations in the accepted code. Each
destination contributes its own log mass ratio and is counted once. -/
def targetFlipObjective (code : Code n) (target : Distro (Word n))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center)) (degree : Nat) :
    WeightedObjective n where
  rows := (code.grid.cells.filter (fun word => decide (distance center word = degree))).map
    (fun word => (differences center word,flipScore target center word))
  degree := degree
  cap := target.record.den
  length_le := by
    intro row included
    obtain ⟨word,kept,rfl⟩ := List.mem_map.mp included
    exact Nat.le_of_eq (of_decide_eq_true (List.mem_filter.mp kept).2)
  nonnegative := by
    intro row included
    obtain ⟨word,kept,rfl⟩ := List.mem_map.mp included
    have inside := (List.mem_filter.mp kept).1
    exact (ExactLog.zero_le_sub_iff _ _).mpr
      (Code.targetScore_antitone target word center (positive word inside) (positive center listed) (heaviest word inside))
  bounded := by
    intro row included
    obtain ⟨word,kept,rfl⟩ := List.mem_map.mp included
    exact flipScore_bounded target center word (positive center listed) (positive word (List.mem_filter.mp kept).1)

/-- Evaluate the objective on its actual destination words. Each
monomial uses that word's Hamming support and target log ratio. -/
theorem targetFlipObjective_score (code : Code n) (target : Distro (Word n))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center))
    (d : Nat) (weights : Weights n) :
    (targetFlipObjective code target positive center listed heaviest d).score weights =
      ExactLog.listSum ((code.grid.cells.filter (fun w => decide (distance center w = d))).map
        (fun w => ExactLog.scaleRatio (monomial weights (differences center w)) (flipScore target center w))) := by
  simp only [WeightedObjective.score,targetFlipObjective,List.map_map,Function.comp_def]

/-- The candidate coefficient in natural units. The modal mass supplies
one factor of the target centre mass, and converting the rejection
budget to total odds supplies its inverse for each flipped coordinate. -/
def targetFlipCoefficient (code : Code n) (target : Distro (Word n))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center)) (degree : Nat)
    (pivot : Fin n) : ConstructiveReal :=
  let centerMass : PositiveRatio := ⟨(target.pmf center).num,(target.pmf center).den,
    positive center listed,(target.pmf center).den_pos⟩
  let scale := oddsPower centerMass.inv.toQProb (degree-1)
  mul (ofSignedRatio scale.toSignedRatio)
    (mul ((targetFlipObjective code target positive center listed heaviest degree).value pivot) lnTwo)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
