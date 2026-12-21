import Thesis.Probability.Distros.SharedSeedTargetScoreBound
import Thesis.Probability.ConstructiveRealEntropyTaylor

/-!
# First bounds on the retained transfer score

Each source pays for its transfers using the rejection in that
source fibre. Summing that allowance collects exactly the total
physical rejection. The same row estimates can later use a
smaller allocation for a noncentral source.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance coarseScoreWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem leReal {p q : QProb} (below : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem scaleRead (c : Nat) (p : QProb) :
    Equiv (mul (qreal (QProb.ofNat c)) (qreal p)) (qreal (QProb.scale c p)) :=
  equiv_trans (mulReal _ _) (eqReal (by simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]))

private theorem nat_log_two_unit : LE lnTwo one :=
  (le_congr (one_mul _) coefficient_mul_lnTwo).mp
    (mul_le_mul_nonnegative_right
      (le_trans (leReal (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower)
      RationalLogSecant.one_le_limit)

/-- A nonnegative integer cap in bits is also a cap in nats. -/
theorem target_nats_bit_cap {score : ExactLog} (c : Nat)
    (bound : ExactLog.LE score (ExactLog.ofSignedRatio (QProb.ofNat c).toSignedRatio)) :
    LE (nats score) (qreal (QProb.ofNat c)) := by
  have twoNonneg := le_trans (leReal (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower
  have scaled := mul_le_mul_nonnegative_right twoNonneg (ExactLog.interpret_mono bound)
  have read := mul_congr (ExactLog.interpret_ofSignedRatio (QProb.ofNat c).toSignedRatio) (equiv_refl lnTwo)
  exact le_trans ((le_congr (equiv_refl _) read).mp scaled)
    ((le_congr (equiv_refl _) (mul_one _)).mp (mul_le_mul_nonnegative (leReal (QProb.zero_le _)) nat_log_two_unit))

private theorem scale_power (S : Nat) (r : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.scale S r) k) (QProb.scale (S^k) (oddsPower r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

/-- At the common radius every ordered cell is paid for by local
rejection and the required number of additional flips. -/
theorem target_transfer_le_fibre {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (x y : Word n) (xIn : x ∈ code.grid.cells) (yIn : y ∈ code.grid.cells) (apart : y ≠ x)
    (k : Nat) (separated : k+1 ≤ distance x y) :
    QProb.LE (code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid)) x y)
      (QProb.mul (code.rejectionAt model x) (oddsPower (QProb.scale (8*target.record.den) (code.rejection model)) k)) := by
  let r := code.rejection model
  let S := 8*target.record.den
  let near := (targetGeometryRadius_checks code target r small).1
  have tight : ((n+2)*r.num)*S ≤ r.den := by
    have read := near.2
    simpa only [QProb.LE,QProb.scale,Nat.one_mul,S] using read
  have rfirst : r.num ≤ (n+2)*r.num := Nat.le_mul_of_pos_left _ (by omega)
  have capUnit : QProb.LE (QProb.scale S r) QProb.one := by
    change (S*r.num)*1 ≤ 1*r.den
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm S] using Nat.le_trans (Nat.mul_le_mul_right S rfirst) tight
  have outsideSmall := (targetOutsideTolerance_checks code target (code.outsideMass model) outer).1
  obtain ⟨z,zIn,mode,selected,odds,paid,_,_⟩ :=
    fit.dominant_local_bounds code model r near (QProb.le_refl r) positive outsideSmall x xIn
  exact dominant_transfer_le_paid code model x y xIn yIn apart z zIn mode selected _ capUnit odds paid k separated

/-- At separation k+1, the full retained score has an explicit
order-(k+1) upper bound. Summing over destinations costs the code
size, while the source weights are physical rejection masses and
sum to actual rejection. -/
theorem target_coarse_dominant_score {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (k : Nat) (separated : SeparatedAt code (k+1)) :
    LE (targetDominantScore code model)
      (qreal (QProb.scale (code.grid.cells.length*(target.record.den+1)*(8*target.record.den)^k)
        (oddsPower (code.rejection model) (k+1)))) := by
  let cells := code.grid.cells
  let r := code.rejection model
  let D := target.record.den
  let N := cells.length
  let S := 8*D
  let U := oddsPower (QProb.scale S r) k
  let P := QProb.mul U (QProb.ofNat (D+1))
  let row := fun x => mul (qreal (code.rejectionAt model x)) (qreal P)
  have H := targetGeometryRadius_checks code target r small
  have part (x : Word n) : LE zero (row x) :=
    mul_nonnegative (leReal (QProb.zero_le _)) (leReal (QProb.zero_le _))
  have raw := target_dominant_score_mono code model (fun x _ => row x) (fun x _ => part x) (fun x xIn y yIn apart => by
    have probability := target_transfer_le_fibre code model target fit positive outer small x y xIn yIn apart k
      (separated x xIn y yIn apart.symm)
    have logCap := target_nats_bit_cap (D+1) (target_rejection_log_cap code model target fit positive x y xIn yIn H.2.2.1)
    have estimate := transfer_score_le_product _ _ _ _ probability logCap (leReal (QProb.zero_le _))
    exact (le_congr (equiv_refl _) (equiv_trans
      (mul_congr (equiv_symm (mulReal (code.rejectionAt model x) U)) (equiv_refl _))
      (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl _) (mulReal U (QProb.ofNat (D+1))))))).mp estimate)
  have rows : Equiv (listSum (cells.map (fun x => listSum (cells.map (fun _ => row x)))))
      (listSum (cells.map (fun x => mul (qreal (QProb.ofNat N)) (row x)))) :=
    listSum_map_congr cells _ _ (fun x _ => EntropyTaylor.listSum_const cells (row x))
  let factor := QProb.scale N P
  have collect : Equiv (listSum (cells.map (fun x => mul (qreal (QProb.ofNat N)) (row x))))
      (mul (listSum (cells.map (fun x => qreal (code.rejectionAt model x)))) (qreal factor)) := by
    refine equiv_trans (listSum_map_congr cells _
      (fun x => mul (qreal (code.rejectionAt model x)) (qreal factor)) (fun x _ => ?_)) ?_
    · unfold row
      exact equiv_trans (equiv_symm (mul_assoc _ _ _))
        (equiv_trans (mul_congr (mul_comm _ _) (equiv_refl _))
          (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl _) (scaleRead N P))))
    · simpa only [List.map_map,Function.comp_def] using
        equiv_symm (listSum_mul (cells.map (fun x => qreal (code.rejectionAt model x))) (qreal factor))
  have totals : Equiv (listSum (cells.map (fun x => qreal (code.rejectionAt model x)))) (qreal r) := by
    refine equiv_trans ?_ (eqReal (code.rejectionAt_sum model))
    simpa only [List.map_map,Function.comp_def] using EntropyTaylor.listSum_of_qprob (cells.map (code.rejectionAt model))
  have power : QProb.Equiv (QProb.mul r factor)
      (QProb.scale (N*(D+1)*S^k) (oddsPower r (k+1))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.scale_congr N
      (QProb.mul_congr (scale_power S r k) (QProb.equiv_refl _)))) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one,oddsPower]
    ac_rfl
  exact (le_congr (equiv_refl _) (equiv_trans rows (equiv_trans collect
    (equiv_trans (mul_congr totals (equiv_refl _)) (equiv_trans (mulReal r factor) (eqReal power)))))).mp raw

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
