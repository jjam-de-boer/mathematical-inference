import Thesis.Probability.Distros.SharedSeedCubicProfile
import Thesis.Probability.Distros.SharedSeedTransferEstimates
import Thesis.Probability.ConstructiveRealEntropyCubicPerturbation
import Thesis.Probability.ConstructiveRealLinearRows

/-!
The modal mass profile differs from a single rejection spike by at
most the off-peak rejection error plus the total accepted transfer.
The normalized displacements themselves are linear in rejection.
Multiplying the profile error by two powers of the displacement gives
a fourth-order error in the cubic moment. The same estimate is used
for a converse and for protocols with exactly one rejecting fibre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

set_option maxHeartbeats 850000

open ConstructiveReal FiniteProduct FiniteProbRecord

local instance cubicMomentDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio
private def sixth : ConstructiveReal := ofSignedRatio ⟨1,6,by decide⟩

private theorem qreal_le {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (p q : QProb) : Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_scale (N : Nat) (p : QProb) :
    Equiv (mul (qreal (QProb.ofNat N)) (qreal p)) (qreal (QProb.scale N p)) := by
  have bridge := ofSignedRatio_mul (QProb.ofNat N).toSignedRatio p.toSignedRatio
  rw [← QProb.toSignedRatio_mul] at bridge
  refine equiv_trans bridge (qreal_equiv ?_)
  simp only [QProb.Equiv, QProb.ofNat, QProb.mul, QProb.scale, Nat.one_mul, Nat.mul_one]

private def spike (peak : Word n) (cell : Word n) : QProb :=
  if cell = peak then code.rejection model else QProb.zero

private def spikeRatio (peak cell : Word n) : SignedRatio :=
  SignedRatio.sub (QProb.scale code.grid.cells.length (code.spike model peak cell)).toSignedRatio
    (code.rejection model).toSignedRatio

private theorem spikeRatio_value (peak cell : Word n) :
    Equiv (ofSignedRatio (code.spikeRatio model peak cell))
      (sub (mul (qreal (QProb.ofNat code.grid.cells.length)) (qreal (code.spike model peak cell)))
        (qreal (code.rejection model))) :=
  equiv_trans (equiv_symm (ofSignedRatio_sub _ _)) (add_congr (equiv_symm (qreal_scale _ _)) (equiv_refl _))

private theorem rejection_spike_near (peak : Word n) (outside : QProb)
    (peakGap : QProb.LE (code.rejection model) (QProb.add (code.rejectionAt model peak) outside))
    (others : ∀ cell ∈ code.grid.cells, cell ≠ peak → QProb.LE (code.rejectionAt model cell) outside)
    (cell : Word n) (listed : cell ∈ code.grid.cells) :
    QProb.LE (code.rejectionAt model cell) (QProb.add (code.spike model peak cell) outside) ∧
      QProb.LE (code.spike model peak cell) (QProb.add (code.rejectionAt model cell) outside) := by
  by_cases same : cell = peak
  · subst cell
    rw [spike, if_pos rfl]
    have cap : QProb.LE (code.rejectionAt model peak) (code.rejection model) :=
      QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
        (QProb.le_listSum_of_mem _ (List.mem_map_of_mem listed))
    exact ⟨QProb.le_trans cap (QProb.le_add_left _ _),peakGap⟩
  · rw [spike, if_neg same]
    exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
      (others cell listed same), QProb.zero_le _⟩

private theorem difference_le (a b e : ConstructiveReal) (near : LE a (add b e)) : LE (sub a b) e :=
  (add_le_iff_le_sub a (neg b) e).mpr ((le_congr (equiv_refl _)
    (equiv_trans (add_comm _ _) (add_congr (equiv_refl _) (equiv_symm (neg_neg _))))).mp near)

private theorem le_shift (a b e : ConstructiveReal) (near : LE (sub a b) e) : LE a (add b e) :=
  (le_congr (equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_comm _ _))
    (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _)))) (add_comm _ _)).mp
    (add_le_add near (le_refl b))

private theorem shift_two_sided (N d a b u e t : ConstructiveReal) (size : LE zero N)
    (ab : LE a (add b e)) (ba : LE b (add a e)) (ut : LE u t) (nu : LE (neg u) t) :
    let x := add (sub (mul N a) d) (mul N u)
    let y := sub (mul N b) d
    let E := mul N (add e t)
    LE x (add y E) ∧ LE y (add x E) := by
  let x := add (sub (mul N a) d) (mul N u)
  let y := sub (mul N b) d
  let f : RationalPolynomial.Expression 5 := .coordinate 0
  let r : RationalPolynomial.Expression 5 := .coordinate 1
  let p : RationalPolynomial.Expression 5 := .coordinate 2
  let z : RationalPolynomial.Expression 5 := .coordinate 3
  let c : RationalPolynomial.Expression 5 := .coordinate 4
  let xExpr := RationalPolynomial.Expression.add (.sub (.mul f r) z) (.mul f c)
  let yExpr := RationalPolynomial.Expression.sub (.mul f p) z
  let vals := fun (i : Fin 5) => if i.val = 0 then N else if i.val = 1 then a else if i.val = 2 then b
    else if i.val = 3 then d else u
  have forward : Equiv (sub x y) (mul N (add (sub a b) u)) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub xExpr yExpr)
      (.mul f (.add (.sub r p) c)) (by decide +kernel) vals
  have backward : Equiv (sub y x) (mul N (add (sub b a) (sub zero u))) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub yExpr xExpr)
      (.mul f (.add (.sub p r) (.sub (.constant SignedRatio.zero) c))) (by decide +kernel) vals
  exact ⟨le_shift _ _ _ ((le_congr (equiv_symm forward) (equiv_refl _)).mp
      (mul_le_mul_nonnegative size (add_le_add (difference_le _ _ _ ab) ut))),
    le_shift _ _ _ ((le_congr (equiv_symm backward) (equiv_refl _)).mp
      (mul_le_mul_nonnegative size (add_le_add (difference_le _ _ _ ba)
        ((le_congr (equiv_symm (zero_add _)) (equiv_refl _)).mp nu))))⟩

private theorem modalRatio_close {threshold : QProb} (fit : code.Feasible model threshold)
    (peak : Word n) (outside : QProb)
    (peakGap : QProb.LE (code.rejection model) (QProb.add (code.rejectionAt model peak) outside))
    (others : ∀ cell ∈ code.grid.cells, cell ≠ peak → QProb.LE (code.rejectionAt model cell) outside)
    (cell : Word n) (listed : cell ∈ code.grid.cells) :
    QProb.LE (SignedRatio.sub (normalizedRatio code.grid.cells.length (code.modalMass model cell))
      (code.spikeRatio model peak cell)).magnitude
      (QProb.scale code.grid.cells.length (QProb.add outside (code.transfer model))) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let A := normalizedRatio N (code.modalMass model cell)
  let B := code.spikeRatio model peak cell
  let E := QProb.scale N (QProb.add outside (code.transfer model))
  have realA := equiv_trans (normalizedRatio_real N (code.modalMass model cell)) (code.modal_deviation model fit cell listed)
  have realB := code.spikeRatio_value model peak cell
  have realE := equiv_trans (mul_congr (equiv_refl (qreal (QProb.ofNat N))) (qreal_add outside (code.transfer model)))
    (qreal_scale N (QProb.add outside (code.transfer model)))
  have near := code.rejection_spike_near model peak outside peakGap others cell listed
  have both := shift_two_sided (qreal (QProb.ofNat N)) (qreal d)
    (qreal (code.rejectionAt model cell)) (qreal (code.spike model peak cell))
    (code.netTransfer model cell) (qreal outside) (qreal (code.transfer model))
    (qreal_le (QProb.zero_le _))
    ((le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le near.1))
    ((le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le near.2))
    (code.netTransfer_bounded model cell).1 (code.netTransfer_bounded model cell).2
  exact (SignedRatio.magnitude_sub_le_iff A B E).mpr
    ⟨(ofSignedRatio_le_iff _ _).mp ((le_congr (equiv_symm realA)
      (equiv_trans (add_congr (equiv_symm realB) realE) (ofSignedRatio_add _ _))).mp both.1),
    (ofSignedRatio_le_iff _ _).mp ((le_congr (equiv_symm realB)
      (equiv_trans (add_congr (equiv_symm realA) realE) (ofSignedRatio_add _ _))).mp both.2)⟩

private theorem spikeRatio_bound (peak cell : Word n) :
    QProb.LE (code.spikeRatio model peak cell).magnitude (QProb.scale code.grid.cells.length (code.rejection model)) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let v := QProb.scale N (code.spike model peak cell)
  let E := QProb.scale N d
  have below : QProb.LE v E := by
    apply QProb.scale_le_scale
    by_cases hit : cell = peak
    · rw [spike, if_pos hit]; exact QProb.le_refl _
    · rw [spike, if_neg hit]; exact QProb.zero_le _
  have dsmall : QProb.LE d E := by
    apply QProb.le_of_same_den (p := d) (q := E) rfl
    change d.num ≤ N*d.num
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right d.num (show 1 ≤ N from code.positive)
  apply (SignedRatio.magnitude_sub_le_iff v.toSignedRatio d.toSignedRatio E).mpr
  rw [← QProb.toSignedRatio_add, ← QProb.toSignedRatio_add]
  exact ⟨(SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.le_trans below (QProb.le_add_right _ _)),
    (SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.le_trans dsmall (QProb.le_add_right _ _))⟩

private theorem spike_cubic (peak : Word n) (listed : peak ∈ code.grid.cells) :
    let d := qreal (code.rejection model)
    Equiv (EntropyTaylor.average code.grid.cells code.positive (fun cell =>
      let x := ofSignedRatio (code.spikeRatio model peak cell)
      mul (mul x (mul x x)) sixth)) (mul code.oneFlipThird (mul d (mul d d))) := by
  let N := code.grid.cells.length
  let J := qreal (QProb.ofNat (N-1))
  let d := qreal (code.rejection model)
  refine EntropyTaylor.average_single_cubic code.grid.cells code.positive code.grid.distinct peak listed
    (fun cell => ofSignedRatio (code.spikeRatio model peak cell)) d ?_ ?_
  · refine equiv_trans (code.spikeRatio_value model peak peak) ?_
    rw [spike, if_pos rfl]
    have shift : Equiv (qreal (QProb.ofNat N)) (add J one) := by
      refine equiv_symm (equiv_trans (qreal_add (QProb.ofNat (N-1)) QProb.one) (qreal_equiv ?_))
      change ((N-1)*1 + 1*1)*1 = N*(1*1)
      simpa only [Nat.mul_one] using Nat.sub_add_cancel code.positive
    refine equiv_trans (add_congr (mul_congr shift (equiv_refl _)) (equiv_refl _)) ?_
    exact equiv_trans (add_congr (add_mul _ _ _) (equiv_refl _)) (equiv_trans (add_assoc _ _ _)
      (equiv_trans (add_congr (equiv_refl _) (equiv_trans (add_congr (one_mul _) (equiv_refl _)) (add_neg _)))
        (add_zero _)))
  · intro cell member apart
    refine equiv_trans (code.spikeRatio_value model peak cell) ?_
    rw [spike, if_neg apart]
    exact equiv_trans (add_congr (mul_zero _) (equiv_refl _)) (zero_add _)

/-- The averaged cubic part of the actual modal law is within an
explicit error of the one-spike cubic. The bound is two-sided, and
requires neither a lower bound on seed atoms nor a choice of labels. -/
theorem modal_cubic_close {threshold : QProb} (fit : code.Feasible model threshold)
    (peak : Word n) (listed : peak ∈ code.grid.cells) (outside : QProb)
    (peakGap : QProb.LE (code.rejection model) (QProb.add (code.rejectionAt model peak) outside))
    (others : ∀ cell ∈ code.grid.cells, cell ≠ peak → QProb.LE (code.rejectionAt model cell) outside) :
    let N := code.grid.cells.length
    let delta := code.rejection model
    let maxActual := QProb.scale (N*(n+2)) delta
    let maxSpike := QProb.scale N delta
    let width := QProb.scale N (QProb.add outside (code.transfer model))
    let multiple := QProb.add (QProb.mul maxActual maxActual) (QProb.mul maxSpike (QProb.add maxActual maxSpike))
    let E := mul (qreal (QProb.mul width multiple)) sixth
    let nominal := mul code.oneFlipThird (mul (qreal delta) (mul (qreal delta) (qreal delta)))
    let actual := EntropyTaylor.uniformCubic code.grid code.positive (model.seed.map (code.modal model))
    LE actual (add nominal E) ∧ LE nominal (add actual E) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let actual := fun cell => normalizedRatio N (code.modalMass model cell)
  let reference := code.spikeRatio model peak
  let a := QProb.scale (N*(n+2)) d
  let b := QProb.scale N d
  let error := QProb.scale N (QProb.add outside (code.transfer model))
  have bound (cell : Word n) (member : cell ∈ code.grid.cells) : QProb.LE (actual cell).magnitude a := by
    have close := code.modal_pmf_error model fit cell member
    have approx := normalizedRatio_from_uniform N code.positive close.1 close.2
    exact QProb.le_congr (QProb.equiv_refl _) (by
      change QProb.Equiv (QProb.mul (QProb.ofNat N) (QProb.scale (n+2) d)) a
      simp only [a,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]) approx
  have compare := EntropyTaylor.average_cubic_stable code.grid.cells code.positive actual reference a b error
    bound (fun cell _ => code.spikeRatio_bound model peak cell)
    (code.modalRatio_close model fit peak outside peakGap others)
  have matchActual : Equiv (EntropyTaylor.average code.grid.cells code.positive (fun cell =>
    let x := ofSignedRatio (actual cell)
    mul (mul x (mul x x)) sixth))
      (EntropyTaylor.uniformCubic code.grid code.positive (model.seed.map (code.modal model))) := by
    apply mul_congr (equiv_refl _)
    apply listSum_map_congr
    intro cell _
    have same := normalizedRatio_real N (code.modalMass model cell)
    exact mul_congr (mul_congr same (mul_congr same same)) (equiv_refl _)
  have matchSpike := code.spike_cubic model peak listed
  exact ⟨(le_congr matchActual (add_congr matchSpike (equiv_refl _))).mp compare.1,
    (le_congr matchSpike (add_congr matchActual (equiv_refl _))).mp compare.2⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
