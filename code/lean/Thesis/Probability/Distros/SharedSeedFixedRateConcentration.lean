import Thesis.Probability.Distros.SharedSeedFixedRatePacking
import Thesis.Probability.Distros.SharedSeedFixedRateLedger

/-!
# Entropy forces a large seed label

The argument uses a common finite ticket denominator for the uniform
cell cap and every seed mass. We maximize the positive excess score
using convex packing. Entropy is compared on the same denominator, so
the proof can use exact logarithm comparisons and never approximate a
seed cost numerically.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open ExactLog

/-- The signed score `w log(w/base)` in integer ticket units. Null
labels contribute zero and need no logarithm of zero. -/
def massScore (base w : Nat) (basePos : 0 < base) : ExactLog :=
  if live : 0 < w then scaleNat w (log ⟨w,base,live,basePos⟩) else zero

/-- At or above the cap both formulas are the same mass score. -/
theorem massScore_eq_excess (base w : Nat) (basePos : 0 < base) (above : base ≤ w) :
    Equiv (massScore base w basePos) (excessScore base basePos (w-base)) := by
  have identified : massScore base (base+(w-base)) basePos = excessScore base basePos (w-base) := by
    exact dif_pos (Nat.lt_of_lt_of_le basePos (Nat.le_add_right _ _))
  rw [show base+(w-base) = w by omega] at identified
  rw [identified]
  exact equiv_refl _

/-- Drop negative scores at or below the reference cap, leaving an
excess score on nonnegative tickets. -/
theorem massScore_le_excess (base w : Nat) (basePos : 0 < base) :
    LE (massScore base w basePos) (excessScore base basePos (w-base)) := by
  by_cases order : base ≤ w
  · exact (equiv_iff_le _ _).mp (massScore_eq_excess base w basePos order) |>.1
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge order)]
    apply (le_congr (equiv_refl _) (equiv_symm (excessScore_zero base basePos))).mp
    unfold massScore
    split
    next live =>
      have nonpos : LE (log ⟨w,base,live,basePos⟩) zero :=
        (log_le_log_iff _ PositiveRatio.one).mpr (by
          change w*1 ≤ 1*base
          simpa only [Nat.mul_one,Nat.one_mul] using Nat.le_of_not_ge order)
      have bound := scaleRatio_mono (QProb.ofNat w) nonpos
      rw [scaleRatio_ofNat] at bound
      exact (le_congr (equiv_refl _) (scaleRatio_zero_value _)).mp bound
    next => exact le_refl _

private theorem score_sum_mono (claims : List A) (f g : A → ExactLog)
    (bound : ∀ a ∈ claims, LE (f a) (g a)) :
    LE (listSum (claims.map f)) (listSum (claims.map g)) := by
  induction claims with
  | nil => exact le_refl _
  | cons a rest ih =>
    exact add_le_add (bound a List.mem_cons_self)
      (ih (fun x seen => bound x (List.mem_cons_of_mem _ seen)))

/-- The normalized entropy of a list of masses on a common denominator.
This definition includes zeros and keeps duplicate numerical masses as
separate terms. -/
def ticketEntropy (total : Nat) (positive : 0 < total) (weights : List Nat) : ExactLog :=
  listSum (weights.map (fun w => entropyTerm ⟨w,total,positive⟩))

private theorem scaleEntropy (w total : Nat) (totalPos : 0 < total) (live : 0 < w) :
    Equiv (scaleNat total (entropyTerm ⟨w,total,totalPos⟩))
      (scaleNat w (log ⟨total,w,totalPos,live⟩)) := by
  have cancel : QProb.Equiv (QProb.mul (QProb.ofNat total) ⟨w,total,totalPos⟩)
      (QProb.ofNat w) := by
    simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one,Nat.mul_comm]
  rw [← scaleRatio_ofNat total,← scaleRatio_ofNat w]
  simp only [entropyTerm,live,dif_pos,PositiveRatio.inv,scaleRatio_mul]
  exact scaleRatio_weight_congr cancel _

private theorem entropy_score_cell (w total base : Nat) (totalPos : 0 < total) (basePos : 0 < base) :
    Equiv (add (scaleNat total (entropyTerm ⟨w,total,totalPos⟩)) (massScore base w basePos))
      (scaleNat w (log ⟨total,base,totalPos,basePos⟩)) := by
  by_cases live : 0 < w
  · have ratio : Equiv (add (log ⟨total,w,totalPos,live⟩) (log ⟨w,base,live,basePos⟩))
        (log ⟨total,base,totalPos,basePos⟩) := by
      rw [log_mul]
      apply (log_equiv_log_iff _ _).mpr
      simp only [PositiveRatio.Equiv,QProb.Equiv,PositiveRatio.toQProb,PositiveRatio.mul]
      ac_rfl
    unfold massScore
    rw [dif_pos live]
    refine equiv_trans (add_congr (scaleEntropy w total totalPos live) (equiv_refl _)) ?_
    rw [← scaleNat_add]
    rw [← scaleRatio_ofNat w,← scaleRatio_ofNat w]
    exact scaleRatio_value_congr _ ratio
  · have isZero := Nat.eq_zero_of_not_pos live
    subst w
    rw [entropyTerm_zero_num _ rfl, massScore, dif_neg live,add_zero]
    exact equiv_trans (scaleRatio_zero_value (QProb.ofNat total)) (equiv_symm (scaleNat_zero _))

private theorem scale_by_total (x : ExactLog) (weights : List Nat) :
    Equiv (listSum (weights.map (fun w => scaleNat w x))) (scaleNat weights.sum x) := by
  have eqSum : QProb.Equiv (QProb.listSum (weights.map QProb.ofNat)) (QProb.ofNat weights.sum) := by
    induction weights with
    | nil => exact QProb.equiv_refl _
    | cons h t ih =>
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
        (by simp only [QProb.add,QProb.Equiv,QProb.ofNat,Nat.mul_one,List.sum_cons])
  have pulled := listSum_scaleRatio_weights (weights.map QProb.ofNat) x
  simp only [List.map_map,Function.comp_def] at pulled
  rw [← scaleRatio_ofNat]
  refine equiv_trans ?_ (scaleRatio_weight_congr eqSum _)
  exact equiv_trans (listSum_map_congr _ _ _ (fun w _ => by rw [scaleRatio_ofNat]; exact equiv_refl _)) pulled

/-- The scores sum to a constant minus entropy. Zero masses and
repeated numerical weights obey the same exact equality. -/
theorem entropy_add_scores (total base : Nat) (totalPos : 0 < total) (basePos : 0 < base)
    (weights : List Nat) :
    Equiv (add (scaleNat total (ticketEntropy total totalPos weights))
      (listSum (weights.map (fun w => massScore base w basePos))))
      (scaleNat weights.sum (log ⟨total,base,totalPos,basePos⟩)) := by
  let h := fun w => entropyTerm (⟨w,total,totalPos⟩ : QProb)
  let f := fun w => massScore base w basePos
  change Equiv (add (scaleNat total (listSum (weights.map h))) (listSum (weights.map f))) _
  have split := listSum_scaleRatio (weights.map h) (QProb.ofNat total)
  simp only [List.map_map,Function.comp_def,scaleRatio_ofNat] at split
  refine equiv_trans (add_congr (equiv_symm split) (equiv_refl _)) ?_
  refine equiv_trans (equiv_symm (listSum_map_add _ _ _)) ?_
  exact equiv_trans (listSum_map_congr weights _ _ (fun w _ =>
    entropy_score_cell w total base totalPos basePos)) (scale_by_total _ _)

/-- The anchor receives all parity cells while the other labels each
supply a single uniform cell. The dimensionless expression is in exact
binary logarithms. Multiplication by the usual conversion factor yields
the same ordering in nats. -/
def baselineEntropy (D w base : Nat) (dPos : 0 < D) (bPos : 0 < base) : ExactLog :=
  add (entropyTerm ⟨w,D,dPos⟩) (scaleRatio ⟨D-w,D,dPos⟩ (log ⟨D,base,dPos,bPos⟩))

private theorem baseline_score_sum (D w base : Nat) (dPos : 0 < D) (bPos : 0 < base) (fits : w ≤ D) :
    Equiv (add (scaleNat D (baselineEntropy D w base dPos bPos)) (massScore base w bPos))
      (scaleNat D (log ⟨D,base,dPos,bPos⟩)) := by
  let x := log (⟨D,base,dPos,bPos⟩ : PositiveRatio)
  unfold baselineEntropy
  rw [scaleNat_add]
  have factor : QProb.Equiv (QProb.mul (QProb.ofNat D) ⟨D-w,D,dPos⟩)
      (QProb.ofNat (D-w)) := by
    simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one,Nat.mul_comm]
  have scale : Equiv (scaleNat D (scaleRatio ⟨D-w,D,dPos⟩ x)) (scaleNat (D-w) x) := by
    rw [← scaleRatio_ofNat D,scaleRatio_mul,← scaleRatio_ofNat (D-w)]
    exact scaleRatio_weight_congr factor x
  let e := scaleNat D (entropyTerm (⟨w,D,dPos⟩ : QProb))
  let s := massScore base w bPos
  change Equiv (add (add e _) s) _
  refine equiv_trans (add_congr (add_congr (equiv_refl e) scale) (equiv_refl s)) ?_
  have swap : Equiv (add (add e (scaleNat (D-w) x)) s) (add (add e s) (scaleNat (D-w) x)) := by
    rw [add_assoc,add_assoc]
    exact add_congr (equiv_refl _) (add_comm _ _)
  refine equiv_trans swap (equiv_trans
    (add_congr (entropy_score_cell w D base dPos bPos) (equiv_refl _)) ?_)
  have merged := scaleNat_add_weights w (D-w) x
  rw [show w+(D-w) = D by omega] at merged
  exact merged

/-- The packed excesses would still cost strictly more than the baseline.
Here `d` is the denominator of the seed tickets and the common denominator
is `3*N*d`. The two potential concentrated weights in the packed list are
`(N-4)*2*d` and `6*2*d`. Elementary logarithm order is enough to separate
their total score from that of the baseline weight `(2*N-1)*d`. -/
theorem packing_strict_gap (N d : Nat) (large : 68 ≤ N) (dPos : 0 < d) :
    let base := 2*d
    let positive := Nat.mul_pos (by decide : 0 < 2) dPos
    let first := (N-4)*base
    let baseline := (2*N-1)*d
    ¬ LE (massScore base baseline positive)
      (add (massScore base first positive) (massScore base (6*base) positive)) := by
  intro base positive first baseline reverse
  let next := 6*base
  let bRatio : PositiveRatio := ⟨first,base,by dsimp only [first]; exact Nat.mul_pos (by omega) positive,positive⟩
  let wRatio : PositiveRatio := ⟨baseline,base,by dsimp only [baseline]; exact Nat.mul_pos (by omega) dPos,positive⟩
  let rRatio : PositiveRatio := ⟨next,base,Nat.mul_pos (by decide) positive,positive⟩
  let z64 := log (PositiveRatio.ofNat 64 (by decide))
  let z8 := log (PositiveRatio.ofNat 8 (by decide))
  have gap : baseline = first+7*d := by
    dsimp only [first,baseline,base]
    have balance : 2*N-1 = 2*(N-4)+7 := by omega
    rw [balance,Nat.add_mul]
    ac_rfl
  have above : LE (log bRatio) (log wRatio) := (log_le_log_iff _ _).mpr
    (Nat.mul_le_mul_right _ (by omega : first ≤ baseline))
  have atLeast : LE z64 (log bRatio) := (log_le_log_iff _ _).mpr (by
    change 64*base ≤ first*1
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ (by omega))
  have atMost : LE (log rRatio) z8 := (log_le_log_iff _ _).mpr (by
    change (6*base)*1 ≤ 8*base
    rw [Nat.mul_one]
    exact Nat.mul_le_mul_right _ (by decide))
  have weightedBelow := scaleRatio_mono (QProb.ofNat baseline) above
  have weightedTail := scaleRatio_mono (QProb.ofNat next) atMost
  have weightedGap := scaleRatio_mono (QProb.ofNat (7*d)) atLeast
  simp only [scaleRatio_ofNat] at weightedBelow weightedTail weightedGap
  have firstScore : massScore base first positive = scaleNat first (log bRatio) :=
    dif_pos bRatio.num_pos
  have topScore : massScore base baseline positive = scaleNat baseline (log wRatio) :=
    dif_pos wRatio.num_pos
  have tailScore : massScore base next positive = scaleNat next (log rRatio) :=
    dif_pos rRatio.num_pos
  rw [← topScore] at weightedBelow
  have decomposed : Equiv (scaleNat baseline (log bRatio))
      (add (massScore base first positive) (scaleNat (7*d) (log bRatio))) := by
    rw [firstScore,show baseline = first+7*d from gap]
    exact equiv_symm (scaleNat_add_weights ..)
  rw [← tailScore] at weightedTail
  have cut := le_trans ((le_congr decomposed (equiv_refl _)).mp (le_trans weightedBelow reverse))
    (add_le_add (le_refl _) weightedTail)
  have impossible := le_trans weightedGap ((add_le_add_left_iff _ _ _).mp cut)
  have big : scaleNat (7*d) z64 = scaleNat d (scaleNat 7 z64) := (scaleNat_mul d 7 z64).symm
  have small : scaleNat next z8 = scaleNat d (scaleNat 12 z8) := by
    rw [scaleNat_mul]
    congr 1
    exact (Nat.mul_assoc 6 2 d).symm
  rw [big,small] at impossible
  exact (by decide +kernel : ¬ LE (scaleNat 7 (log (PositiveRatio.ofNat 64 (by decide))))
    (scaleNat 12 (log (PositiveRatio.ofNat 8 (by decide)))))
    ((scaleNat_le_scaleNat_iff d dPos _ _).mp impossible)

/-- Concentration from the per-label rejection accounts. If the total
positive excess over one accepted cell is at most `N*base`, an entropy
at most the baseline forces at least one seed weight past the strict
cut. The input list consists of masses aggregated by label. The proof
does not bound the number of labels or require positive mass on each. -/
theorem exists_large_weight (N d : Nat) (large : 68 ≤ N) (dPos : 0 < d)
    (weights : List Nat) (normalized : weights.sum = (3*N)*d)
    (budget : (weights.map (fun w => w-2*d)).sum ≤ N*(2*d))
    (cost : LE (ticketEntropy ((3*N)*d) (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) dPos) weights)
      (baselineEntropy ((3*N)*d) ((2*N-1)*d) (2*d)
        (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) dPos) (Nat.mul_pos (by decide) dPos))) :
    ∃ w ∈ weights, (N-4)*(2*d) < w := by
  let base := 2*d
  let B := N*base
  let first := (N-4)*base
  let cap := (N-5)*base
  let w0 := (2*N-1)*d
  let D := (3*N)*d
  have d0 : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) dPos
  have b0 : 0 < base := Nat.mul_pos (by decide) dPos
  cases any : weights.any (fun w => decide (first < w))
  · have all : ∀ w ∈ weights, w ≤ first := by
      intro w seen
      by_cases over : first < w
      · have yes : weights.any (fun w => decide (first < w)) = true :=
          List.any_eq_true.mpr ⟨w,seen,decide_eq_true over⟩
        rw [any] at yes
        cases yes
      · exact Nat.le_of_not_gt over
    have firstFits : base ≤ first :=
      by simpa only [Nat.one_mul] using Nat.mul_le_mul_right base (show 1 ≤ N-4 by omega)
    have capEq : first-base = cap := by
      have same : N-4 = (N-5)+1 := by omega
      dsimp only [first,cap]
      rw [same,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel]
    have otherEq : 6*base-base = B-cap := by
      dsimp only [B,cap]
      calc
        _ = 5*base := by rw [show 6*base = 5*base+base by rw [← Nat.succ_mul]]; omega
        _ = N*base-(N-5)*base := by rw [← Nat.sub_mul]; congr 1; omega
    let xs := weights.map (fun w => w-base)
    have packed := (excessScore_chord base b0).pack_two
      (excessScore_zero base b0) (excessScore_mono base b0) cap B xs
      (fun x seen => by
        obtain ⟨w,here,rfl⟩ := List.mem_map.mp seen
        rw [← capEq]
        exact Nat.sub_le_sub_right (all w here) _)
      budget
    rw [← otherEq,← capEq] at packed
    have aboveSix : base ≤ 6*base :=
      by simpa only [Nat.one_mul] using Nat.mul_le_mul_right base (show 1 ≤ 6 by decide)
    have compare := score_sum_mono weights (fun w => massScore base w b0)
      (fun w => excessScore base b0 (w-base)) (fun w _ => massScore_le_excess base w b0)
    have upper := (le_congr (equiv_refl _)
      (equiv_symm (add_congr (massScore_eq_excess base first b0 firstFits)
        (massScore_eq_excess base (6*base) b0 aboveSix)))).mp packed
    have totalUpper := le_trans compare (by
      simpa only [xs,List.map_map,Function.comp_def] using upper)
    have expanded := entropy_add_scores D base d0 b0 weights
    rw [normalized] at expanded
    have baseExpanded := baseline_score_sum D w0 base d0 b0
      (Nat.mul_le_mul_right d (show 2*N-1 ≤ 3*N by omega))
    have combined := equiv_trans baseExpanded (equiv_symm expanded)
    have costOrder := (scaleNat_le_scaleNat_iff D d0 _ _).mpr cost
    have anchor := (le_congr (equiv_symm combined) (equiv_refl _)).mp
      (add_le_add costOrder (le_refl (listSum (weights.map (fun w => massScore base w b0)))))
    have dominant := (add_le_add_left_iff _ _ _).mp anchor
    exact False.elim (packing_strict_gap N d large dPos (le_trans dominant totalUpper))
  · obtain ⟨w,seen,large⟩ := List.any_eq_true.mp any
    exact ⟨w,seen,of_decide_eq_true large⟩

section Protocol

open FiniteProbRecord MotzkinStraus

variable {Z : Type u} [DecidableEq Z] {n : Nat} (graph : Graph (Fin n))

/-- The common baseline with the graph code's exact size. -/
def anchorEntropy : ExactLog :=
  baselineEntropy (3*codeSize graph) (2*codeSize graph-1) 2
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) (by decide)

private theorem num_scale_sum (f : A → Nat) (k : Nat) (items : List A) :
    (items.map (fun x => k*f x)).sum = k*(items.map f).sum := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.mul_zero]
  | cons x tail ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem anchorEntropy_scaling (d : Nat) (pos : 0 < d) :
    Equiv (anchorEntropy graph)
      (baselineEntropy ((3*codeSize graph)*d) ((2*codeSize graph-1)*d) (2*d)
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) pos) (Nat.mul_pos (by decide) pos)) := by
  unfold anchorEntropy baselineEntropy
  have rescale (x y : Nat) (yPos : 0 < y) :
      QProb.Equiv ⟨x,y,yPos⟩ ⟨x*d,y*d,Nat.mul_pos yPos pos⟩ := by
    simp only [QProb.Equiv]
    ac_rfl
  refine add_congr (entropyTerm_congr (rescale _ _ _)) (scaleRatio_congr ?_ ?_)
  · rw [← Nat.sub_mul]
    exact rescale _ _ _
  · apply (log_equiv_log_iff _ _).mpr
    exact rescale _ _ _

/-- After normalization, rejection is exactly one third. This is the
actual complement probability, regardless of which rows reject and how
the rejected probabilities are split across labels. -/
theorem rejection_exact (model : Protocol Z (dimension graph))
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate) :
    QProb.Equiv ((code graph).rejection model) ⟨1,3,by decide⟩ := by
  let a := (code graph).accept
  let r := model.proposal
  have both := (eventMass_add_complement r.atoms a).trans r.total_mass
  change eventMass r.atoms a*3 = 2*r.den at exactRate
  change eventMass r.atoms (fun w => !a w)*3 = 1*r.den
  exact (by have p := congrArg (fun x : Nat => x*3) both
            simp only [Nat.add_mul,Nat.one_mul] at p ⊢
            omega)

private theorem excess_le_of_seed_bound (p r : QProb) (w base D : Nat) (positive : 0 < D)
    (pmf : QProb.Equiv p ⟨w,D,positive⟩)
    (bound : QProb.LE p (QProb.add ⟨base,D,positive⟩ (QProb.scale 2 r))) :
    QProb.LE ⟨w-base,D,positive⟩ (QProb.scale 2 r) := by
  have shared := QProb.le_congr pmf (QProb.equiv_refl _) bound
  change w * (D*r.den) ≤ (base*r.den+(2*r.num)*D)*D at shared
  have shared' : (w*r.den)*D ≤ (base*r.den+(2*r.num)*D)*D := by
    simpa only [Nat.mul_assoc,Nat.mul_comm D r.den] using shared
  have pivot := Nat.le_of_mul_le_mul_right shared' positive
  have excess : (w-base)*r.den ≤ (2*r.num)*D := by
    rw [Nat.sub_mul]
    omega
  exact excess

/-- All protocols of cost at most the anchor baseline must have a label
heavier than `2/3 - 4λ`. The bound is stated in ticket units to preserve
the strict margin without a separate real-to-rational rounding step. -/
theorem protocol_has_large_label (model : Protocol Z (dimension graph))
    (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (low : LE model.cost (anchorEntropy graph)) :
    ∃ z ∈ model.grid.cells, (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num := by
  let N := codeSize graph
  let d := model.seed.record.den
  let dPos := model.seed.record.den_pos
  let D := (3*N)*d
  let d0 : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) dPos
  let base := 2*d
  let w := fun z => (3*N)*(model.seed.pmf z).num
  let xs := model.grid.cells
  let R := (code graph).labelRejection model
  have nlarge : 68 ≤ N := by
    have required := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
    change 200*(edgeCount graph+5) ≤ 3*N at required
    omega
  have normalized : (xs.map w).sum = D := by
    dsimp only [w,xs,D]
    rw [num_scale_sum,model.seed.pmf_grid_numerator_sum model.grid model.support]
  have ticket (z : Z) : QProb.Equiv (model.seed.pmf z) ⟨w z,D,d0⟩ := by
    change (model.seed.pmf z).num*((3*N)*d) = ((3*N)*(model.seed.pmf z).num)*d
    ac_rfl
  have per z (listed : z ∈ xs) :
      QProb.LE ⟨w z-base,D,d0⟩ (QProb.scale 2 (R z)) := by
    have bound := (code graph).seed_pmf_le_baseline_add_twice_rejection model
      (words_even graph) fit z listed
    have cap : QProb.Equiv ((code graph).baseline model) ⟨base,D,d0⟩ := by
      let a := model.proposal.probVal (code graph).accept
      have actual : a.num*3 = 2*a.den := exactRate
      change a.num*((3*N)*d) = (2*d)*(a.den*(code graph).grid.cells.length)
      rw [code_size]
      change _ = (2*d)*(a.den*N)
      calc
        _ = (a.num*3)*(N*d) := by ac_rfl
        _ = _ := by rw [actual]; ac_rfl
    exact excess_le_of_seed_bound _ _ _ _ _ d0 (ticket z)
      (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr cap (QProb.equiv_refl _)) bound)
  let e := fun z => w z-base
  have compared := QProb.listSum_map_mono xs (fun z => ⟨e z,D,d0⟩)
    (fun z => QProb.scale 2 (R z)) per
  have totalExcess := QProb.listSum_mk_same_den D d0 (xs.map e)
  rw [List.map_map] at totalExcess
  have totalReject := QProb.listSum_scale (xs.map R) 2
  rw [List.map_map] at totalReject
  have actualReject := QProb.equiv_trans ((code graph).labelRejection_sum model)
    (rejection_exact graph model exactRate)
  have readBudget := QProb.le_congr totalExcess
    (QProb.equiv_trans totalReject (QProb.scale_congr 2 actualReject)) compared
  have budget : (((xs.map w).map (fun w => w-2*d)).sum) ≤ N*(2*d) := by
    rw [List.map_map]
    change (xs.map e).sum ≤ N*(2*d)
    change (xs.map e).sum*3 ≤ 2*((3*N)*d) at readBudget
    have eq : 2*((3*N)*d) = (N*(2*d))*3 := by ac_rfl
    rw [eq] at readBudget
    exact Nat.le_of_mul_le_mul_right readBudget (by decide)
  have readEntropy : Equiv model.cost (ticketEntropy D d0 (xs.map w)) := by
    change Equiv (listSum (xs.map (fun z => entropyTerm (model.seed.pmf z))))
      (listSum ((xs.map w).map (fun c => entropyTerm (⟨c,D,d0⟩ : QProb))))
    rw [List.map_map]
    exact listSum_map_congr xs _ _ (fun z _ => entropyTerm_congr (ticket z))
  have small := (le_congr readEntropy (anchorEntropy_scaling graph d dPos)).mp low
  obtain ⟨mass, seen, big⟩ := exists_large_weight N d nlarge dPos (xs.map w) normalized budget small
  obtain ⟨z,listed,rfl⟩ := List.mem_map.mp seen
  exact ⟨z,listed,big⟩

/-- The rejection paid by all labels other than the selected label.
Erasing a label from the distinct seed grid removes its whole aggregated
mass, even if its tickets appeared in many places. -/
def remainingRejection (model : Protocol Z (dimension graph)) (z : Z) : QProb :=
  QProb.listSum ((model.grid.cells.erase z).map ((code graph).labelRejection model))

theorem rejection_split (model : Protocol Z (dimension graph)) (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.Equiv (QProb.add ((code graph).labelRejection model z) (remainingRejection graph model z))
      ((code graph).rejection model) := by
  let f := (code graph).labelRejection model
  have split (values : List Z) (member : z ∈ values) :
      QProb.Equiv (QProb.add (f z) (QProb.listSum ((values.erase z).map f)))
        (QProb.listSum (values.map f)) := by
    induction values with
    | nil => cases member
    | cons h t ih =>
      by_cases same : h = z
      · subst h
        rw [List.erase_cons_head]
        exact QProb.equiv_refl _
      · have tail : z ∈ t := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        rw [List.erase_cons_tail (fun hit => same (LawfulBEq.eq_of_beq hit))]
        simp only [List.map_cons,QProb.listSum]
        exact QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _))
          (QProb.equiv_trans (QProb.add_congr (QProb.add_comm _ _) (QProb.equiv_refl _))
            (QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.add_congr (QProb.equiv_refl _) (ih tail))))
  exact QProb.equiv_trans (split _ listed) ((code graph).labelRejection_sum model)

/-- The chosen label must pay almost all the rejection budget. The
remaining labels together pay at most `5λ/2`. This form avoids a
truncated difference or division in the displayed inequality. -/
theorem remainingRejection_bound (model : Protocol Z (dimension graph))
    (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (z : Z) (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    QProb.LE (QProb.scale 2 (remainingRejection graph model z)) (QProb.scale 5 (cellMass graph)) := by
  let N := codeSize graph
  let d := model.seed.record.den
  let tail := remainingRejection graph model z
  let r := (code graph).labelRejection model z
  let B := cellMass graph
  let C : QProb := ⟨(N-4)*2,3*N,Nat.mul_pos (by decide) (Nat.succ_pos _)⟩
  have onset : QProb.LE C (model.seed.pmf z) := by
    change ((N-4)*2)*d ≤ (model.seed.pmf z).num*(3*N)
    rw [Nat.mul_assoc (N-4) 2 d,Nat.mul_comm (model.seed.pmf z).num]
    exact Nat.le_of_lt large
  have limit := (code graph).seed_pmf_le_baseline_add_twice_rejection model
    (words_even graph) fit z listed
  have sameCap : QProb.Equiv ((code graph).baseline model) B := by
    let a := model.proposal.probVal (code graph).accept
    have same : a.num*3 = 2*a.den := exactRate
    change a.num*(3*N) = 2*(a.den*(code graph).grid.cells.length)
    rw [code_size]
    change _ = 2*(a.den*N)
    rw [← Nat.mul_assoc,same,Nat.mul_assoc]
  have bounded := QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr sameCap (QProb.equiv_refl _))
    (QProb.le_trans onset limit)
  have pay := QProb.add_le_add bounded (QProb.le_refl (QProb.scale 2 tail))
  have spent := QProb.equiv_trans (rejection_split graph model z listed) (rejection_exact graph model exactRate)
  have combine : QProb.Equiv (QProb.add (QProb.add B (QProb.scale 2 r)) (QProb.scale 2 tail))
      (QProb.add B (QProb.scale 2 (⟨1,3,by decide⟩ : QProb))) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_trans
        (QProb.equiv_symm (QProb.scale_add _ _ _)) (QProb.scale_congr _ spent)))
  have right : QProb.Equiv (QProb.add B (QProb.scale 2 (⟨1,3,by decide⟩ : QProb)))
      (QProb.add C (QProb.scale 5 B)) := by
    have nLower : 4 ≤ N := by
      have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
      change 200*(edgeCount graph+5) ≤ 3*N at radius
      omega
    have linear : N+1 = (N-4)+5 := by omega
    have bEq : QProb.Equiv (QProb.scale 2 (⟨1,3,by decide⟩ : QProb)) (QProb.scale N B) := by
      change (2*1)*(3*N) = (N*2)*3
      ac_rfl
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) bEq) ?_
    have joined := QProb.add_mk_same_den (3*N) C.den_pos 2 (N*2)
    have joinedC := QProb.add_mk_same_den (3*N) C.den_pos ((N-4)*2) (5*2)
    exact QProb.equiv_trans joined (QProb.equiv_trans (by
      have eq : 2+N*2 = (N-4)*2+5*2 := by rw [← Nat.add_mul,← linear,Nat.add_mul]; omega
      change (2+N*2)*(3*N) = ((N-4)*2+5*2)*(3*N)
      rw [eq]) (QProb.equiv_symm joinedC))
  have comparison := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans combine right) pay
  apply (SignedRatio.toSignedRatio_le_iff _ _).mp
  apply (SignedRatio.add_le_add_right_iff _ _ C.toSignedRatio).mp
  have signed := (SignedRatio.toSignedRatio_le_iff _ _).mpr comparison
  rw [QProb.toSignedRatio_add,QProb.toSignedRatio_add] at signed
  exact (SignedRatio.le_congr (SignedRatio.add_comm _ _) (SignedRatio.add_comm _ _)).mp signed

end Protocol

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
