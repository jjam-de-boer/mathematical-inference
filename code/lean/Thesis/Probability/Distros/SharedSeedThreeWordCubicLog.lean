import Thesis.Probability.Distros.SharedSeedThreeWordConcentration
import Thesis.Probability.Distros.SharedSeedTargetConverseRadius
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError

/-!
# Sharp linear score between tied heavy words

The target masses agree. In the actual rejection ledger the two
cells differ only by their rejection allocations. Dividing this
difference by the smaller ledger cell gives an upper bound on
the natural log ratio. The smaller cell contains at least its
accepted mass, so the leading reciprocal is exactly 5/2.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance cubicLogWordDecEq : DecidableEq (Word 5) :=
  assignmentDecidableEq 5 (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

/-- At the larger heavy fibre, the log score towards the other
heavy word is at most `(5/2)r+5r²`. The two terms are in nats. -/
theorem tied_peak_log_upper {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    let r := code.rejection model
    LE (nats (flipScore (code.rejectionLedger model) (heavyWord b) (otherHeavyWord b)))
      (add (qreal (QProb.mul ⟨5,2,by decide⟩ r)) (qreal (QProb.scale 5 (oddsPower r 2)))) := by
  intro r
  let B := code.rejectionLedger model
  let h := heavyWord b
  let w := otherHeavyWord b
  let a := model.proposal.probVal code.accept
  let q : PositiveRatio := ⟨2,5,by decide,by decide⟩
  let A : PositiveRatio := ⟨a.num,a.den,fit.supported,a.den_pos⟩
  let H := code.rejectionAt model h
  let W := code.rejectionAt model w
  have hIn : h ∈ code.grid.cells := by cases b <;> decide +kernel
  have wIn : w ∈ code.grid.cells := by cases b <;> decide +kernel
  let live := targetRejectionLedger_positive code model target fit positive
  let hi : PositiveRatio := ⟨(B.pmf h).num,(B.pmf h).den,live h hIn,(B.pmf h).den_pos⟩
  let lo : PositiveRatio := ⟨(B.pmf w).num,(B.pmf w).den,live w wIn,(B.pmf w).den_pos⟩
  have eqH : QProb.Equiv (target.pmf h) q.toQProb := by cases b <;> decide +kernel
  have eqW : QProb.Equiv (target.pmf w) q.toQProb := by cases b <;> decide +kernel
  have massH : QProb.Equiv hi.toQProb (QProb.add (QProb.mul a q.toQProb) H) :=
    QProb.equiv_trans (targetRejectionLedger_pmf code model target fit h hIn)
      (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl a) eqH) (QProb.equiv_refl H))
  have massW : QProb.Equiv lo.toQProb (QProb.add (QProb.mul a q.toQProb) W) :=
    QProb.equiv_trans (targetRejectionLedger_pmf code model target fit w wIn)
      (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl a) eqW) (QProb.equiv_refl W))
  have below : PositiveRatio.LE lo hi := QProb.le_congr (QProb.equiv_symm massW) (QProb.equiv_symm massH)
    (QProb.add_le_add (QProb.le_refl _) peak)
  have payH : QProb.LE H r :=
    QProb.le_congr (QProb.equiv_refl _) (model.tagged_output (complement code.accept))
      (model.tagged.probVal_mono _ _ (fun _ found => (Bool.and_eq_true_iff.mp found).2))
  have close : QProb.LE hi.toQProb (QProb.add lo.toQProb r) := by
    refine QProb.le_congr (QProb.equiv_symm massH) (QProb.add_congr (QProb.equiv_symm massW) (QProb.equiv_refl r)) ?_
    exact QProb.le_trans (QProb.add_le_add (QProb.le_refl _) payH) (QProb.le_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (QProb.add_assoc _ _ _)) (QProb.add_le_add (QProb.le_refl _) (QProb.le_add_right _ _)))
  have width : QProb.LE r lo.toQProb :=
    QProb.le_trans (QProb.le_trans near (show QProb.LE (targetConcentrationRadius target).toQProb
      ⟨1,2*target.record.den,by decide⟩ by decide +kernel))
      (targetRejectionLedger_floor code model target fit positive w wIn near)
  have logUpper := (natural_log_ratio_le_relative_width lo hi r below close width).2
  have floor : PositiveRatio.LE (A.mul q) lo :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm massW) (QProb.le_add_left _ _)
  have inverseLo : QProb.LE lo.inv.toQProb (QProb.mul A.inv.toQProb q.inv.toQProb) :=
    (PositiveRatio.inv_le_inv_iff lo (A.mul q)).mpr floor
  have total : a.num+r.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have rSmall : r.num*20 ≤ r.den := by
    change r.num*20 ≤ 1*r.den at near
    simpa only [Nat.one_mul] using near
  have twice : QProb.LE A.inv.toQProb (QProb.ofNat 2) := by
    have rHalf := Nat.le_trans (Nat.mul_le_mul_left r.num (by decide : 2 ≤ 20)) rSmall
    have same : r.den = a.den := rfl
    change a.den*1 ≤ 2*a.num
    omega
  have norm : QProb.Equiv (QProb.add a r) QProb.one := by
    refine QProb.equiv_trans (QProb.add_mk_same_den a.den a.den_pos _ _) ?_
    change (a.num+r.num)*1 = 1*a.den
    rw [total,Nat.mul_one,Nat.one_mul]
  have inverseProduct : QProb.Equiv (QProb.mul A.inv.toQProb a) QProb.one := by
    simp only [A,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv,QProb.mul,QProb.one,Nat.mul_one,Nat.one_mul]
    exact Nat.mul_comm _ _
  have inverseA : QProb.LE A.inv.toQProb (QProb.add QProb.one (QProb.scale 2 r)) := by
    have same := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_one A.inv.toQProb))
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm norm))
        (QProb.equiv_trans (QProb.mul_add_distrib _ _ _) (QProb.add_congr inverseProduct (QProb.equiv_refl _))))
    refine QProb.le_congr (QProb.equiv_symm same) (QProb.equiv_refl _) (QProb.add_le_add (QProb.le_refl _) ?_)
    exact QProb.le_congr (QProb.equiv_refl _) (by
      simp only [QProb.Equiv,QProb.mul,QProb.ofNat,QProb.scale,Nat.one_mul])
      (QProb.mul_le_mul twice (QProb.le_refl r))
  have product := QProb.mul_le_mul (QProb.le_refl r)
    (QProb.le_trans inverseLo (QProb.mul_le_mul inverseA (QProb.le_refl q.inv.toQProb)))
  have read : QProb.Equiv (QProb.mul r lo.inv.toQProb) (QProb.div r lo.toQProb lo.num_pos) := QProb.equiv_refl _
  have shape : QProb.Equiv (QProb.mul r (QProb.mul (QProb.add QProb.one (QProb.scale 2 r)) q.inv.toQProb))
      (QProb.add (QProb.mul q.inv.toQProb r) (QProb.scale 5 (oddsPower r 2))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _)) ?_
    refine QProb.equiv_trans (QProb.mul_add_distrib _ _ _) (QProb.add_congr ?_ ?_)
    · exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.one_mul _)) (QProb.mul_comm _ _)
    · simp only [q,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,Nat.mul_one,oddsPower]
      change (r.num*(2*r.num*5))*(r.den*r.den) = (5*(r.num*r.num))*(r.den*(r.den*2))
      ac_rfl
  have upper := leReal (QProb.le_congr read shape product)
  have score := flipScore_log_ratio B h w (live h hIn) (live w wIn)
  have shifted : Equiv (nats (flipScore B h w)) (nats (ExactLog.log (hi.mul lo.inv))) :=
    mul_congr (ExactLog.interpret_congr score) (equiv_refl _)
  exact (le_congr (equiv_symm shifted) (equiv_symm (addReal _ _))).mp (le_trans logUpper upper)

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
