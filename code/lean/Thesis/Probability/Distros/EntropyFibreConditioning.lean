import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.FiniteRecordSlicing
import Thesis.Probability.FiniteRecordConsistencyBounds
import Thesis.Probability.Distros.EntropySelectedReadout

/-!
# Conditional entropy inside actual finite fibres

The grouping remainder for a deterministic readout is the average of
conditioned entropies. Each conditional is constructed from the actual
finite law. A null fibre contributes zero without choosing a conditional
law or testing any property of its zero-weight atoms.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

/-- The original observable grid restricted to one declared readout. -/
def fibreGrid [DecidableEq B] (grid : EntropyGrid A) (f : A → B) (b : B) : EntropyGrid A :=
  ⟨grid.fiber f b,List.Pairwise.filter _ grid.distinct⟩

/-- Pull a singleton readout back to the source sample space. -/
def fibreEvidence [DecidableEq B] (f : A → B) (b : B) : Event A := fun a => decide (f a = b)

/-- Take the conditional law of a readout with strictly positive mass. -/
def fibreConditional [DecidableEq B] (μ : Distro A) (f : A → B) (b : B)
    (live : μ.record.EventPositive (fibreEvidence f b)) : Distro A := ⟨μ.record.conditionOn (fibreEvidence f b) live⟩

/-- A supported conditional retains only listed cells in the selected fibre. -/
theorem fibreConditional_support [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B)
    (live : μ.record.EventPositive (fibreEvidence f b)) :
    (fibreConditional μ f b live).AlmostSurely (fun a => a ∈ (fibreGrid grid f b).cells) := by
  intro atom seen mass
  obtain ⟨listed,there⟩ := List.mem_filter.mp seen
  exact List.mem_filter.mpr ⟨support atom listed mass,there⟩

/-- The probability-weighted entropy of one fibre. Both the grouping
coefficient and the conditional are determined by the record. -/
def Distro.withinFibreEntropy [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) : ExactLog :=
  if live : μ.record.EventPositive (fibreEvidence f b) then
    ExactLog.scaleRatio (μ.record.probVal (fibreEvidence f b))
      ((fibreConditional μ f b live).entropy (fibreGrid grid f b) (fibreConditional_support μ f grid support b live))
  else ExactLog.zero

/-- Marginal mass of a fibre computed by summing its listed singleton masses. -/
theorem fibre_probability [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) :
    QProb.Equiv (QProb.listSum ((grid.fiber f b).map μ.pmf)) (μ.record.probVal (fibreEvidence f b)) :=
  QProb.equiv_trans (QProb.equiv_symm (μ.map_pmf_fiber_supported f grid support b))
    (by
      refine QProb.equiv_trans (μ.record.map_probVal f (singletonEvent b)) ?_
      exact QProb.equiv_refl _)

/-- Restricting a singleton to the fibre containing it leaves the event unchanged. -/
theorem fibre_event_eq [DecidableEq A] [DecidableEq B] (f : A → B) (b : B) (a : A)
    (equal : f a = b) : (fun x => fibreEvidence f b x && singletonEvent a x) = singletonEvent a := by
  funext x
  by_cases same : x = a
  · subst x
    simp [fibreEvidence,equal,singletonEvent]
  · simp [fibreEvidence,singletonEvent,same]

private theorem fibre_rest [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) :
    ExactLog.Equiv (ExactLog.sub (entropySum ((grid.fiber f b).map μ.pmf))
      (entropyTerm (QProb.listSum ((grid.fiber f b).map μ.pmf)))) (μ.withinFibreEntropy f grid support b) := by
  let source := grid.fiber f b
  let raw := source.map μ.pmf
  let p := μ.record.probVal (fibreEvidence f b)
  have mass := fibre_probability μ f grid support b
  by_cases live : μ.record.EventPositive (fibreEvidence f b)
  · let ν := fibreConditional μ f b live
    let norm := source.map ν.pmf
    have cond (a : A) (listed : a ∈ source) : QProb.Equiv (μ.pmf a) (QProb.mul p (ν.pmf a)) := by
      have equal : f a = b := of_decide_eq_true (List.mem_filter.mp listed).2
      change QProb.Equiv (μ.pmf a) (QProb.mul p (((μ.record.conditionOn (fibreEvidence f b) live).probVal (singletonEvent a))))
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.mul_congr (QProb.equiv_refl p)
        (μ.record.conditionOn_probVal (fibreEvidence f b) (singletonEvent a) live)))
      rw [fibre_event_eq f b a equal]
      simp only [QProb.Equiv,QProb.mul,QProb.div,p,Distro.pmf]
      ac_rfl
    have parallel := entropySum_map_congr source μ.pmf (fun a => QProb.mul p (ν.pmf a)) cond
    have unit : QProb.Equiv (QProb.listSum norm) QProb.one :=
      ν.pmf_grid_normalization (fibreGrid grid f b) (fibreConditional_support μ f grid support b live)
    have expanded := entropySum_scale_normalized p norm unit
    simp only [norm,List.map_map,Function.comp_def] at expanded
    have group := ExactLog.equiv_trans parallel (ExactLog.equiv_trans expanded
      (ExactLog.add_congr (entropyTerm_congr (QProb.equiv_symm mass)) (ExactLog.equiv_refl _)))
    have law := ExactLog.sub_eq_of_add group
    simp only [Distro.withinFibreEntropy,live,↓reduceDIte,Distro.entropy,entropySum,List.map_map,Function.comp_def]
    simpa only [entropySum,List.map_map,Function.comp_def,source,fibreGrid,ν,p] using law
  · have null : QProb.Equiv p QProb.zero := by
      change p.num * 1 = 0 * p.den
      have zero : p.num = 0 := Nat.eq_zero_of_not_pos live
      rw [zero,Nat.zero_mul,Nat.zero_mul]
    have all (a : A) (listed : a ∈ source) : QProb.Equiv (μ.pmf a) QProb.zero := by
      have equal : f a = b := of_decide_eq_true (List.mem_filter.mp listed).2
      have bounded := μ.record.probVal_mono (singletonEvent a) (fibreEvidence f b) (fun x h => by
        change decide (x=a) = true at h
        rw [of_decide_eq_true h]
        exact decide_eq_true equal)
      exact Nat.le_antisymm (QProb.le_congr (QProb.equiv_refl _) null bounded) (QProb.zero_le _)
    have h := entropySum_map_congr source μ.pmf (fun _ => QProb.zero) all
    have vanished (xs : List A) : entropySum (xs.map (fun _ => QProb.zero)) = ExactLog.zero := by
      induction xs with
      | nil => rfl
      | cons a rest ih => rw [List.map_cons,entropySum_cons_zero,ih]
    rw [vanished] at h
    have remainder := ExactLog.add_congr h (ExactLog.neg_congr (entropyTerm_congr (QProb.equiv_trans mass null)))
    simp only [Distro.withinFibreEntropy,live,↓reduceDIte]
    exact ExactLog.equiv_trans remainder (by rw [entropyTerm_zero_num _ rfl,ExactLog.zero_add]; decide)

/-- The conditional entropy term in the finite chain rule is exactly the
sum of the weighted conditional entropies of the supported fibres. -/
theorem Distro.conditionalEntropyMap_fibres [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (source : EntropyGrid A) (target : EntropyGrid B) (support : μ.AlmostSurely (fun a => a ∈ source.cells)) :
    ExactLog.Equiv (μ.conditionalEntropyMap f source target)
      (ExactLog.listSum (target.cells.map (μ.withinFibreEntropy f source support))) :=
  ExactLog.listSum_map_congr target.cells _ _ (fun b _ => fibre_rest μ f source support b)


/-- Enlarging a grid to a complete finite alphabet leaves the entropy
unchanged when all positive-weight outcomes already belong to it. -/
theorem Distro.entropy_complete_grid [DecidableEq A] (μ : Distro A) (small full : EntropyGrid A)
    (support : μ.AlmostSurely (fun a => a ∈ small.cells)) (complete : ∀ a, a ∈ full.cells) :
    ExactLog.Equiv (μ.entropy small support) (μ.entropy full (fun atom _ _ => complete atom.1)) := by
  let select := fun a => decide (a ∈ small.cells)
  let filtered := full.restrict select
  have permutation : small.cells.Perm filtered.cells :=
    ConstructivePermutation.perm_of_nodup_mem_iff _ _ small.distinct filtered.distinct (fun a => by
      change a ∈ small.cells ↔ a ∈ full.cells.filter select
      rw [List.mem_filter]
      simp only [select,decide_eq_true_eq,complete a,true_and])
  have retained : μ.AlmostSurely (fun a => a ∈ filtered.cells) := fun atom seen live =>
    List.mem_filter.mpr ⟨complete atom.1,decide_eq_true (support atom seen live)⟩
  refine ExactLog.equiv_trans (μ.entropy_grid_perm small filtered permutation support retained) ?_
  apply μ.entropy_restrict full select (fun atom _ _ => complete atom.1) retained
  intro a _ absent
  apply Nat.eq_zero_of_not_pos
  intro positive
  obtain ⟨atom,there,live,matchAtom⟩ := (eventMass_pos_iff_exists_atom μ.record.atoms (singletonEvent a)).mp positive
  have inSmall : a ∈ small.cells := (of_decide_eq_true matchAtom : atom.1 = a) ▸ support atom there live
  exact of_decide_eq_false absent inSmall

theorem fibreConditional_readout [DecidableEq B] (law : Distro A) (readout : A → B) (value : B)
    (live : law.record.EventPositive (fibreEvidence readout value)) :
    (fibreConditional law readout value live).AlmostSurely (fun a => readout a = value) :=
  fun _ seen _ => of_decide_eq_true (List.mem_filter.mp seen).2

/-- Entropy disintegrates into the readout entropy and the average
conditional entropy. Complete grids keep all finite outcomes available
when the conditional law is independently supplied. -/
theorem fibre_entropy_chain [DecidableEq A] [DecidableEq B] (law : Distro A) (readout : A → B)
    (source : EntropyGrid A) (sourceComplete : ∀ a, a ∈ source.cells)
    (target : EntropyGrid B) (targetComplete : ∀ b, b ∈ target.cells) :
    ExactLog.Equiv (law.entropy source (fun atom _ _ => sourceComplete atom.1))
      (ExactLog.add ((law.map readout).entropy target (fun atom _ _ => targetComplete atom.1))
        (ExactLog.listSum (target.cells.map (fun b =>
          if live : law.record.EventPositive (fibreEvidence readout b) then
            ExactLog.scaleRatio (law.record.probVal (fibreEvidence readout b))
              ((fibreConditional law readout b live).entropy source (fun atom _ _ => sourceComplete atom.1))
          else ExactLog.zero)))) := by
  let support := fun (atom : A × Nat) (_ : atom ∈ law.record.atoms) (_ : 0 < atom.2) => sourceComplete atom.1
  refine ExactLog.equiv_trans (law.entropy_map_chain readout source target support
    (fun atom _ _ => targetComplete atom.1) sourceComplete targetComplete) ?_
  refine ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans
    (law.conditionalEntropyMap_fibres readout source target support) ?_)
  apply ExactLog.listSum_map_congr
  intro b _
  by_cases live : law.record.EventPositive (fibreEvidence readout b)
  · unfold Distro.withinFibreEntropy
    rw [dif_pos live,dif_pos live]
    apply ExactLog.scaleRatio_value_congr
    apply Distro.entropy_complete_grid
  · unfold Distro.withinFibreEntropy
    rw [dif_neg live,dif_neg live]
    exact ExactLog.equiv_refl _


private theorem score_on_event [DecidableEq A] (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun a => a ∈ grid.cells)) (gate : Event A) (score : ExactLog) :
    ExactLog.Equiv (ExactLog.listSum (grid.cells.map (fun a =>
      if gate a then ExactLog.scaleRatio (law.pmf a) score else ExactLog.zero)))
      (ExactLog.scaleRatio (law.record.probVal gate) score) := by
  let selected := grid.cells.filter gate
  have eventLaw := law.probVal_congr_positive gate (membershipEvent selected) (by
    intro atom seen mass
    cases decision : gate atom.1 <;> simp only [selected,membershipEvent,List.mem_filter,support atom seen mass,
      decision,true_and,decide_true,decide_false,Bool.false_eq_true])
  have total := QProb.equiv_trans eventLaw (law.record.probVal_membership_equiv_listSum selected
    (List.Pairwise.filter gate grid.distinct))
  have filterSum (cells : List A) : ExactLog.Equiv
      (ExactLog.listSum (cells.map (fun a => if gate a then ExactLog.scaleRatio (law.pmf a) score else ExactLog.zero)))
      (ExactLog.listSum ((cells.filter gate).map (fun a => ExactLog.scaleRatio (law.pmf a) score))) := by
    induction cells with
    | nil => exact ExactLog.equiv_refl _
    | cons a rest ih =>
      cases selected : gate a
      · simp only [List.map_cons,List.filter_cons,selected,Bool.false_eq_true,if_false,ExactLog.listSum,ExactLog.zero_add]
        exact ih
      · simp only [List.map_cons,List.filter_cons,selected,if_true,ExactLog.listSum]
        exact ExactLog.add_congr (ExactLog.equiv_refl _) ih
  have distributed := ExactLog.listSum_scaleRatio_weights (selected.map law.pmf) score
  rw [List.map_map] at distributed
  exact ExactLog.equiv_trans (filterSum grid.cells)
    (ExactLog.equiv_trans distributed (ExactLog.scaleRatio_weight_congr (QProb.equiv_symm total) _))

/-- If every selected cell has mass at most the cap, its entropy
contribution pays at least the log inverse cap per selected unit.
Other cells contribute nonnegative entropy. -/
theorem Distro.entropy_ge_gate_score [DecidableEq A] (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun a => a ∈ grid.cells)) (gate : Event A) (cap : PositiveRatio)
    (small : ∀ a ∈ grid.cells, gate a = true → QProb.LE (law.pmf a) cap.toQProb) :
    ExactLog.LE (ExactLog.scaleRatio (law.record.probVal gate) (ExactLog.log cap.inv)) (law.entropy grid support) := by
  let score := ExactLog.log cap.inv
  apply (ExactLog.le_congr (score_on_event law grid support gate score) (ExactLog.equiv_refl _)).mp
  apply ExactLog.listSum_map_le
  intro a listed
  change ExactLog.LE (if gate a then ExactLog.scaleRatio (law.pmf a) score else ExactLog.zero) (entropyTerm (law.pmf a))
  cases active : gate a
  · simp only [Bool.false_eq_true,if_false]
    exact entropyTerm_nonnegative (law.pmf a) (law.record.probVal_le_one (singletonEvent a))
  · simp only [if_true]
    by_cases live : 0 < (law.pmf a).num
    · simp only [entropyTerm,dif_pos live]
      apply ExactLog.scaleRatio_mono
      apply (ExactLog.log_le_log_iff _ _).mpr
      exact (PositiveRatio.inv_le_inv_iff _ _).mpr (small a listed active)
    · have zero := Nat.eq_zero_of_not_pos live
      have mass : QProb.Equiv (law.pmf a) QProb.zero := by simp only [QProb.Equiv,QProb.zero,zero,Nat.zero_mul]
      rw [entropyTerm_zero_num _ zero]
      exact ((ExactLog.equiv_iff_le _ _).mp (ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr mass score)
        (ExactLog.scaleRatio_zero_weight score))).1

/-- A common relative cap on selected seed labels yields a conditional
entropy charge on the total selected mass. The premise compares an
unconditional singleton with its fibre mass times the relative cap.
This form avoids any division or chosen conditional for null fibres. -/
theorem Distro.conditionalEntropyMap_ge_gate_score [DecidableEq A] [DecidableEq B]
    (law : Distro A) (readout : A → B) (source : EntropyGrid A) (target : EntropyGrid B)
    (support : law.AlmostSurely (fun a => a ∈ source.cells)) (covers : ∀ a, readout a ∈ target.cells)
    (gate : Event A) (cap : PositiveRatio)
    (small : ∀ a ∈ source.cells, gate a = true →
      QProb.LE (law.pmf a) (QProb.mul cap.toQProb (law.record.probVal (fibreEvidence readout (readout a))))) :
    ExactLog.LE (ExactLog.scaleRatio (law.record.probVal gate) (ExactLog.log cap.inv))
      (law.conditionalEntropyMap readout source target) := by
  let score := ExactLog.log cap.inv
  let fibreWeight := fun b => law.record.probVal (fibreEvent readout gate b)
  have weightSum := law.record.probVal_equiv_listSum_covered_fibres readout gate target.cells target.distinct covers
  have linear := ExactLog.listSum_scaleRatio_weights (target.cells.map fibreWeight) score
  rw [List.map_map] at linear
  have left := ExactLog.equiv_trans linear (ExactLog.scaleRatio_weight_congr (QProb.equiv_symm weightSum) score)
  apply (ExactLog.le_congr left (ExactLog.equiv_symm (law.conditionalEntropyMap_fibres readout source target support))).mp
  apply ExactLog.listSum_map_le
  intro b _
  change ExactLog.LE (ExactLog.scaleRatio (fibreWeight b) score) (law.withinFibreEntropy readout source support b)
  by_cases live : law.record.EventPositive (fibreEvidence readout b)
  · let row := fibreConditional law readout b live
    let rowGrid := fibreGrid source readout b
    let m := law.record.probVal (fibreEvidence readout b)
    have bound (a : A) (listed : a ∈ rowGrid.cells) (selected : gate a = true) : QProb.LE (row.pmf a) cap.toQProb := by
      have parts := List.mem_filter.mp listed
      have equal : readout a = b := of_decide_eq_true parts.2
      have count := law.record.conditionOn_probVal (fibreEvidence readout b) (singletonEvent a) live
      rw [fibre_event_eq readout b a equal] at count
      have yes := small a parts.1 selected
      rw [equal] at yes
      change QProb.LE (law.pmf a) (QProb.mul cap.toQProb m) at yes
      have scaled : QProb.LE (QProb.div (law.pmf a) m live) cap.toQProb := by
        change ((law.pmf a).num*m.den)*cap.den ≤ cap.num*((law.pmf a).den*m.num)
        simpa only [QProb.LE,QProb.mul,PositiveRatio.toQProb,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using yes
      exact QProb.le_congr (QProb.equiv_symm count) (QProb.equiv_refl _) scaled
    have rowCost := row.entropy_ge_gate_score rowGrid (fibreConditional_support law readout source support b live) gate cap bound
    have actual := law.record.conditionOn_probVal (fibreEvidence readout b) gate live
    have weighted : QProb.Equiv (QProb.mul m (row.record.probVal gate)) (fibreWeight b) :=
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) actual) (QProb.mul_div_cancel _ m live)
    unfold Distro.withinFibreEntropy
    rw [dif_pos live]
    have split := ExactLog.scaleRatio_mul m (row.record.probVal gate) score
    refine (ExactLog.le_congr (ExactLog.equiv_trans ?_ (ExactLog.scaleRatio_weight_congr weighted score))
      (ExactLog.equiv_refl _)).mp (ExactLog.scaleRatio_mono m rowCost)
    rw [split]
    exact ExactLog.equiv_refl _
  · have below := law.record.probVal_mono (fibreEvent readout gate b) (fibreEvidence readout b)
      (fun a proof => (Bool.and_eq_true_iff.mp proof).1)
    have zero : QProb.Equiv (fibreWeight b) QProb.zero := by
      change (fibreWeight b).num*1 = 0*(fibreWeight b).den
      change (fibreWeight b).num*(law.record.probVal (fibreEvidence readout b)).den ≤
        (law.record.probVal (fibreEvidence readout b)).num*(fibreWeight b).den at below
      have gone : (law.record.probVal (fibreEvidence readout b)).num = 0 := Nat.eq_zero_of_not_pos live
      rw [gone,Nat.zero_mul] at below
      have removed : (fibreWeight b).num = 0 :=
        (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero below)).resolve_right (Nat.ne_of_gt law.record.den_pos)
      rw [removed,Nat.zero_mul,Nat.zero_mul]
    unfold Distro.withinFibreEntropy
    rw [dif_neg live]
    exact ((ExactLog.equiv_iff_le _ _).mp (ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr zero score)
      (ExactLog.scaleRatio_zero_weight score))).1

end Thesis.Probability.Distros
