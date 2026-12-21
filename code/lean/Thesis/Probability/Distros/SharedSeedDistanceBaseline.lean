import Thesis.Probability.Distros.SharedSeedEntropyLedgerError
import Thesis.Probability.Distros.SharedSeedBinaryAverage
import Thesis.Probability.Distros.SharedSeedCodeOneFlip
import Thesis.Probability.Distros.SharedSeedDominantTransfer

/-!
# Comparing one-flip reference costs at nearby acceptance rates

The seed law has one heavier coordinate and equal light coordinates.
Changing the acceptance changes each coordinate by at most that rate
difference. The finite entropy continuity bound then supplies a
computed calibration precision for the exact reference cost.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance baselineDistanceWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Complementation reverses the direction of a rational one-sided
difference bound, including at the endpoints. -/
theorem otherMass_le_add_of_reverse {p q error : QProb}
    (pUnit : QProb.LE p QProb.one) (qUnit : QProb.LE q QProb.one)
    (close : QProb.LE q (QProb.add p error)) :
    QProb.LE (otherMass p) (QProb.add (otherMass q) error) := by
  apply le_cancel_common (c := q)
  have grouped (a b c : QProb) : QProb.Equiv (QProb.add (QProb.add a b) c) (QProb.add (QProb.add a c) b) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))
      (QProb.equiv_symm (QProb.add_assoc _ _ _)))
  have normalized (a : QProb) (unit : QProb.LE a QProb.one) : QProb.Equiv (QProb.add (otherMass a) a) QProb.one :=
    QProb.equiv_trans (QProb.add_comm _ _) (otherMass_add a unit)
  have lifted := QProb.add_le_add (QProb.le_refl (otherMass p)) close
  have reduced : QProb.Equiv (QProb.add (otherMass p) (QProb.add p error)) (QProb.add QProb.one error) :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _))
      (QProb.add_congr (normalized p pUnit) (QProb.equiv_refl _))
  have target : QProb.Equiv (QProb.add (QProb.add (otherMass q) error) q) (QProb.add QProb.one error) :=
    QProb.equiv_trans (grouped _ _ _) (QProb.add_congr (normalized q qUnit) (QProb.equiv_refl _))
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans reduced (QProb.equiv_symm target)) lifted

/-- Multiplication by a probability can only shrink a certified
one-sided displacement. -/
theorem scale_subunit {p q k e : QProb} (unit : QProb.LE k QProb.one)
    (close : QProb.LE p (QProb.add q e)) :
    QProb.LE (QProb.mul p k) (QProb.add (QProb.mul q k) e) := by
  have first := QProb.mul_le_mul close (QProb.le_refl k)
  have factor := QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) first
  exact QProb.le_trans factor (QProb.add_le_add (QProb.le_refl _)
    (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) unit)))

private theorem rate_cell_light {n : Nat} (code : Code n) (favoured : Word n) (a : QProb)
    (word : Word n) (apart : word ≠ favoured) :
    QProb.Equiv (code.oneFlipSeedMass favoured a word)
      (QProb.mul a ⟨1,code.grid.cells.length,code.positive⟩) := by
  rw [code.oneFlipSeedMass_other favoured a word apart]
  let N := code.grid.cells.length
  change a.num*(a.den*N) = (a.num*1)*(N*a.den)
  rw [Nat.mul_one,Nat.mul_comm a.den N]

private theorem rate_cell_heavy {n : Nat} (code : Code n) (favoured : Word n) (a : QProb)
    (bounded : QProb.LE a QProb.one) :
    QProb.Equiv (code.oneFlipSeedMass favoured a favoured)
      (otherMass (QProb.mul a ⟨code.grid.cells.length-1,code.grid.cells.length,code.positive⟩)) := by
  rw [code.oneFlipSeedMass_favoured]
  let N := code.grid.cells.length
  have size : N-1+1 = N := by have positive := code.positive; change 0 < N at positive; omega
  have left : a.num*(N-1)+a.num = a.num*N := by
    calc
      _ = a.num*((N-1)+1) := by simp only [Nat.mul_add,Nat.mul_one]
      _ = _ := congrArg (a.num*·) size
  have split := Nat.sub_add_cancel (num_le_den bounded)
  have tallied : (N*(a.den-a.num)+a.num)+a.num*(N-1) = a.den*N := by
    calc
      _ = N*(a.den-a.num)+(a.num*(N-1)+a.num) := by ac_rfl
      _ = a.den*N := by
        rw [left,Nat.mul_comm a.num N,← Nat.mul_add,split,Nat.mul_comm]
  have complement : a.den*N-a.num*(N-1) = N*(a.den-a.num)+a.num := by omega
  change (N*(a.den-a.num)+a.num)*(a.den*N) = (a.den*N-a.num*(N-1))*(N*a.den)
  rw [complement,Nat.mul_comm a.den N]

/-- Every seed mass of the one-flip law is a contraction of the
acceptance change. The two directions are needed for continuity. -/
theorem oneFlipSeedMass_close {n : Nat} (code : Code n) (favoured : Word n) (a b e : QProb)
    (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (first : QProb.LE a (QProb.add b e)) (second : QProb.LE b (QProb.add a e)) (word : Word n) :
    QProb.LE (code.oneFlipSeedMass favoured a word) (QProb.add (code.oneFlipSeedMass favoured b word) e) ∧
      QProb.LE (code.oneFlipSeedMass favoured b word) (QProb.add (code.oneFlipSeedMass favoured a word) e) := by
  let N := code.grid.cells.length
  by_cases same : word = favoured
  · subst word
    let k : QProb := ⟨N-1,N,code.positive⟩
    have unit : QProb.LE k QProb.one := by
      change (N-1)*1 ≤ 1*N
      simpa only [Nat.mul_one,Nat.one_mul] using Nat.sub_le N 1
    have productUnit (x : QProb) (unitX : QProb.LE x QProb.one) : QProb.LE (QProb.mul x k) QProb.one :=
      QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul unitX unit)
    have aMass := code.rate_cell_heavy favoured a aUnit
    have bMass := code.rate_cell_heavy favoured b bUnit
    exact ⟨QProb.le_congr (QProb.equiv_symm aMass) (QProb.add_congr (QProb.equiv_symm bMass) (QProb.equiv_refl _))
        (otherMass_le_add_of_reverse (productUnit a aUnit) (productUnit b bUnit) (scale_subunit unit second)),
      QProb.le_congr (QProb.equiv_symm bMass) (QProb.add_congr (QProb.equiv_symm aMass) (QProb.equiv_refl _))
        (otherMass_le_add_of_reverse (productUnit b bUnit) (productUnit a aUnit) (scale_subunit unit first))⟩
  · let k : QProb := ⟨1,N,code.positive⟩
    have unit : QProb.LE k QProb.one := by
      change 1*1 ≤ 1*N
      simpa only [Nat.one_mul] using code.positive
    have aMass := code.rate_cell_light favoured a word same
    have bMass := code.rate_cell_light favoured b word same
    exact ⟨QProb.le_congr (QProb.equiv_symm aMass) (QProb.add_congr (QProb.equiv_symm bMass) (QProb.equiv_refl _))
        (scale_subunit unit first),
      QProb.le_congr (QProb.equiv_symm bMass) (QProb.add_congr (QProb.equiv_symm aMass) (QProb.equiv_refl _))
        (scale_subunit unit second)⟩

/-- Acceptance rates within the declared coordinate precision have
one-flip costs within the prescribed entropy tolerance in bits.
This controls the exact reference cost when moving a witness to the
feasible side of an at-least constraint. -/
theorem oneFlip_cost_continuity {n : Nat} (code : Code n) (favoured : Word n)
    (listed : favoured ∈ code.grid.cells) (pivot : Fin n) (a b tolerance : QProb)
    (aLive : 0 < a.num) (bLive : 0 < b.num) (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (positive : 0 < tolerance.num)
    (first : QProb.LE a (QProb.add b (code.grid.continuityThreshold tolerance)))
    (second : QProb.LE b (QProb.add a (code.grid.continuityThreshold tolerance))) :
    let A := code.oneFlipWitness favoured a aLive aUnit listed pivot
    let B := code.oneFlipWitness favoured b bLive bUnit listed pivot
    let err := ExactLog.ofSignedRatio tolerance.toSignedRatio
    ExactLog.LE A.cost (ExactLog.add B.cost err) ∧ ExactLog.LE B.cost (ExactLog.add A.cost err) := by
  intro A B err
  apply A.seed.entropy_uniform_continuity B.seed code.grid A.support B.support tolerance positive
  · intro w inside
    rw [code.oneFlipWitness_seed_pmf favoured a aLive aUnit listed pivot w inside,
      code.oneFlipWitness_seed_pmf favoured b bLive bUnit listed pivot w inside]
    exact (code.oneFlipSeedMass_close favoured a b _ aUnit bUnit first second w).1
  · intro w inside
    rw [code.oneFlipWitness_seed_pmf favoured a aLive aUnit listed pivot w inside,
      code.oneFlipWitness_seed_pmf favoured b bLive bUnit listed pivot w inside]
    exact (code.oneFlipSeedMass_close favoured a b _ aUnit bUnit first second w).2

open ConstructiveReal

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} (below : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem flat_ok (code : Code n) (favoured : Word n) (b : QProb)
    (w : Word n) :
    QProb.LE (QProb.mul b ⟨1,code.grid.cells.length,code.positive⟩) (code.oneFlipSeedMass favoured b w) := by
  by_cases same : w = favoured
  · rw [same,code.oneFlipSeedMass_favoured]
    change (b.num*1)*(code.grid.cells.length*b.den) ≤
      (code.grid.cells.length*(b.den-b.num)+b.num)*(b.den*code.grid.cells.length)
    rw [Nat.mul_one,Nat.mul_comm code.grid.cells.length b.den]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (rate_cell_light code favoured b w same))
      (QProb.le_refl _)

set_option maxHeartbeats 1300000 in
/-- Increasing actual acceptance toward certainty increases the entropy
of the one-flip reference. In the exact entropy-difference identity
only the heavy cell carries a nonzero log score. The more concentrated
law assigns that cell at least as much mass, so the first variation
and the KL residual have the same sign. -/
theorem oneFlip_cost_nats_mono {n : Nat} (code : Code n) (favoured : Word n)
    (listed : favoured ∈ code.grid.cells) (pivot : Fin n) (a b : QProb)
    (aLive : 0 < a.num) (bLive : 0 < b.num) (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (order : QProb.LE a b) :
    LE (mul (code.oneFlipWitness favoured a aLive aUnit listed pivot).cost.interpret lnTwo)
      (mul (code.oneFlipWitness favoured b bLive bUnit listed pivot).cost.interpret lnTwo) := by
  let P := code.oneFlipWitness favoured a aLive aUnit listed pivot
  let Q := code.oneFlipWitness favoured b bLive bUnit listed pivot
  let N := code.grid.cells.length
  let u : QProb := ⟨1,N,code.positive⟩
  let f := QProb.mul b u
  let fLive : 0 < f.num := Nat.mul_pos bLive Nat.zero_lt_one
  let lower : PositiveRatio := ⟨f.num,f.den,fLive,f.den_pos⟩
  have pmfP (w : Word n) (inside : w ∈ code.grid.cells) := code.oneFlipWitness_seed_pmf favoured a aLive aUnit listed pivot w inside
  have pmfQ (w : Word n) (inside : w ∈ code.grid.cells) := code.oneFlipWitness_seed_pmf favoured b bLive bUnit listed pivot w inside
  have floor (w : Word n) (inside : w ∈ code.grid.cells) : QProb.LE f (Q.seed.pmf w) := by
    rw [pmfQ w inside]
    exact flat_ok code favoured b w
  have positive : Q.seed.GridPositive code.grid := by
    intro w inside
    have order := floor w inside
    change f.num*(Q.seed.pmf w).den ≤ (Q.seed.pmf w).num*f.den at order
    by_cases zero : (Q.seed.pmf w).num = 0
    · rw [zero,Nat.zero_mul] at order
      exact False.elim (Nat.not_lt_of_ge order (Nat.mul_pos fLive (Q.seed.pmf w).den_pos))
    · exact Nat.pos_of_ne_zero zero
  let R := fun (w : Word n) (live : 0 < (Q.seed.pmf w).num) =>
    (⟨(Q.seed.pmf w).den,(Q.seed.pmf w).num,(Q.seed.pmf w).den_pos,live⟩ : PositiveRatio)
  let offset := ExactLog.log lower.inv
  let score := fun w => if live : 0 < (Q.seed.pmf w).num then
    ExactLog.sub offset (ExactLog.log (R w live)) else ExactLog.zero
  have repr (w : Word n) (inside : w ∈ code.grid.cells) :
      ExactLog.Equiv (ExactLog.log (R w (positive w inside))) (ExactLog.sub offset (score w)) := by
    rw [show score w = ExactLog.sub offset (ExactLog.log (R w (positive w inside))) from dif_pos (positive w inside)]
    exact ExactLog.equiv_symm (ExactLog.sub_eq_of_add (ExactLog.equiv_symm (ExactLog.equiv_trans
      (ExactLog.add_comm _ _) (ExactLog.add_sub_cancel _ _))))
  have lnSign : LE zero lnTwo :=
    le_trans (qreal_le (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower
  have readZero : Equiv ExactLog.zero.interpret zero := ExactLog.interpret_ofSignedRatio SignedRatio.zero
  have scorePos (w : Word n) (inside : w ∈ code.grid.cells) : LE zero (mul (score w).interpret lnTwo) := by
    have invLow : PositiveRatio.LE (R w (positive w inside)) lower.inv := by
      change (Q.seed.pmf w).den*f.num ≤ f.den*(Q.seed.pmf w).num
      simpa only [QProb.LE,Nat.mul_comm] using floor w inside
    have h : ExactLog.LE ExactLog.zero (score w) := by
      rw [show score w = ExactLog.sub offset (ExactLog.log (R w (positive w inside))) from dif_pos (positive w inside)]
      exact (ExactLog.zero_le_sub_iff _ _).mpr ((ExactLog.log_le_log_iff _ _).mpr invLow)
    exact mul_nonnegative ((le_congr readZero (equiv_refl _)).mp (ExactLog.interpret_mono h)) lnSign
  have gain := P.seed.entropy_gain_eq_KL_add_shift Q.seed code.grid P.support Q.support positive offset score repr
  have KL := P.seed.relativeEntropy_nonnegative Q.seed code.grid P.support Q.support positive
  let term := fun w => mul (sub (qreal (P.seed.pmf w)) (qreal (Q.seed.pmf w))) (mul (score w).interpret lnTwo)
  have each (w : Word n) (inside : w ∈ code.grid.cells) : LE zero (term w) := by
    by_cases same : w = favoured
    · subst w
      let part : QProb := ⟨N-1,N,code.positive⟩
      have partUnit : QProb.LE part QProb.one := by
        change (N-1)*1 ≤ 1*N
        simpa only [Nat.one_mul,Nat.mul_one] using Nat.sub_le N 1
      have flipLow : QProb.LE (QProb.mul a part) (QProb.mul b part) := QProb.mul_le_mul order (QProb.le_refl _)
      have heavy : QProb.LE (Q.seed.pmf favoured) (P.seed.pmf favoured) := by
        rw [pmfP favoured listed,pmfQ favoured listed]
        have down := otherMass_antitone flipLow
          (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul aUnit partUnit))
          (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul bUnit partUnit))
        exact QProb.le_congr (QProb.equiv_symm (rate_cell_heavy code favoured b bUnit))
          (QProb.equiv_symm (rate_cell_heavy code favoured a aUnit)) down
      exact mul_nonnegative ((zero_le_sub_iff _ _).mpr (qreal_le heavy)) (scorePos favoured listed)
    · have eq : QProb.Equiv (Q.seed.pmf w) f := by
        rw [pmfQ w inside]
        exact rate_cell_light code favoured b w same
      have logs : ExactLog.Equiv offset (ExactLog.log (R w (positive w inside))) := by
        apply (ExactLog.log_equiv_log_iff _ _).mpr
        change f.den*(Q.seed.pmf w).num = (Q.seed.pmf w).den*f.num
        simpa only [QProb.Equiv,Nat.mul_comm] using eq
      have scoreZero : ExactLog.Equiv (score w) ExactLog.zero := by
        rw [show score w = ExactLog.sub offset (ExactLog.log (R w (positive w inside))) from dif_pos (positive w inside)]
        exact (ExactLog.sub_equiv_zero_iff _ _).mpr logs
      have shape : Equiv (term w) zero :=
        equiv_trans (mul_congr (equiv_refl _) (equiv_trans
          (mul_congr (equiv_trans (ExactLog.interpret_congr scoreZero) readZero) (equiv_refl _)) (zero_mul _))) (mul_zero _)
      exact (le_congr (equiv_refl _) (equiv_symm shape)).mp (le_refl _)
  have zeroSum (cells : List (Word n)) : Equiv (listSum (cells.map (fun _ => zero))) zero := by
    induction cells with
    | nil => exact equiv_refl _
    | cons x xs ih => exact equiv_trans (add_congr (equiv_refl _) ih) (zero_add _)
  have sumPos := (le_congr (zeroSum code.grid.cells) (equiv_refl _)).mp
    (listSum_map_mono code.grid.cells (fun _ => zero) term each)
  have gap := (le_congr (zero_add _) (equiv_symm gain)).mp
    (add_le_add (mul_nonnegative ((le_congr readZero (equiv_refl _)).mp (ExactLog.interpret_mono KL)) lnSign) sumPos)
  exact (zero_le_sub_iff _ _).mp gap

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
