import Thesis.Probability.Distros.RelativeEntropySupport
import Thesis.Probability.ExactLogConvex
import Thesis.Probability.Distros.TotalVariation

/-!
# The log-sum inequality for an exact finite list of masses

The two lists of cell masses use their own common denominators. Each
retained reference numerator is positive. For a block of cells, the
sum of the original KL contributions decomposes into the block's KL
contribution plus its observed mass times the conditional KL. The
conditional likelihood ratios are formed only when the observed block
is positive. The conditional KL comparison is rational AM–GM on their
inverse ratios, and unobserved cells have multiplicity zero.
-/

namespace Thesis.Probability.Distros

private abbrev MassPair := Nat × { n : Nat // 0 < n }

private def observedTotal (cells : List MassPair) : Nat := (cells.map Prod.fst).sum
private def referenceTotal (cells : List MassPair) : Nat := (cells.map fun cell => cell.2.val).sum

private theorem member_le_sum (value : Nat) (values : List Nat) (member : value ∈ values) : value ≤ values.sum := by
  induction values with
  | nil => cases member
  | cons head rest ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

private def observedMass (cell : MassPair) (den : { n : Nat // 0 < n }) : QProb := ⟨cell.1, den, den.property⟩
private def referenceMass (cell : MassPair) (den : { n : Nat // 0 < n }) : QProb := ⟨cell.2, den, den.property⟩
private def centeredRatio (cell : MassPair) (p q : { n : Nat // 0 < n }) : PositiveRatio :=
  relativeRatio (observedMass cell p) (referenceMass cell q) cell.2.property

private theorem centered_mean_nonnegative (cells : List MassPair) (p q : { n : Nat // 0 < n })
    (pTotal : p.val = observedTotal cells) (qTotal : q.val = referenceTotal cells)
    (den : { n : Nat // 0 < n }) :
    ExactLog.LE ExactLog.zero
      (RationalAMGM.logMean (cells.map fun cell => (centeredRatio cell p q, cell.1)) den den.property) := by
  apply RationalAMGM.logMean_nonnegative
  rw [RationalAMGM.totalWeight_map, RationalAMGM.inverses, List.map_map, RationalAMGM.weightedSum_map]
  have cellBounds := QProb.listSum_map_mono cells
    (fun cell => QProb.scale cell.1 (centeredRatio cell p q).inv.toQProb)
    (fun cell => (⟨p.val * cell.2.val, q.val, q.property⟩ : QProb))
    (fun cell _ => inverse_relativeRatio_bound (observedMass cell p) (referenceMass cell q) cell.2.property)
  have normalized : QProb.Equiv
      (QProb.listSum (cells.map fun cell => (⟨p.val * cell.2.val, q.val, q.property⟩ : QProb)))
      (QProb.ofNat (observedTotal cells)) := by
    have same := QProb.listSum_mk_same_den q.val q.property (cells.map fun cell => p.val * cell.2.val)
    rw [List.map_map] at same
    have sumScaled (entries : List MassPair) :
        (entries.map fun cell => p.val * cell.2.val).sum = p.val * referenceTotal entries := by
      induction entries with
      | nil => simp [referenceTotal]
      | cons cell rest ih =>
          change p.val * cell.2.val + (rest.map fun other => p.val * other.2.val).sum =
            p.val * (cell.2.val + referenceTotal rest)
          rw [ih, Nat.mul_add]
    exact QProb.equiv_trans same (by
      simp only [QProb.Equiv, QProb.ofNat, Nat.mul_one, sumScaled]
      rw [← pTotal, ← qTotal])
  exact QProb.le_congr (QProb.equiv_refl _) normalized cellBounds

private theorem logSum_massPair (cells : List MassPair) (denP denQ : { n : Nat // 0 < n })
    (qPositive : 0 < referenceTotal cells) :
    ExactLog.LE
      (relativeEntropyTerm ⟨observedTotal cells, denP, denP.property⟩
        ⟨referenceTotal cells, denQ, denQ.property⟩ qPositive)
      (ExactLog.listSum (cells.map fun cell =>
        relativeEntropyTerm (observedMass cell denP) (referenceMass cell denQ) cell.2.property)) := by
  by_cases pPositive : 0 < observedTotal cells
  · let p : { n : Nat // 0 < n } := ⟨observedTotal cells, pPositive⟩
    let q : { n : Nat // 0 < n } := ⟨referenceTotal cells, qPositive⟩
    let P : QProb := ⟨p.val, denP, denP.property⟩
    let Q : QProb := ⟨q.val, denQ, denQ.property⟩
    let baseline := ExactLog.log (relativeRatio P Q qPositive)
    let cellBaseline := fun cell : MassPair => ExactLog.scaleRatio (observedMass cell denP) baseline
    let centered := fun cell : MassPair => ExactLog.scaleRatio (observedMass cell denP) (ExactLog.log (centeredRatio cell p q))
    have terms (cell : MassPair) (_ : cell ∈ cells) : ExactLog.Equiv
        (relativeEntropyTerm (observedMass cell denP) (referenceMass cell denQ) cell.2.property)
        (ExactLog.add (cellBaseline cell) (centered cell)) := by
      by_cases positive : 0 < cell.1
      · have ratios : PositiveRatio.Equiv
            (relativeRatio (observedMass cell denP) (referenceMass cell denQ) cell.2.property)
            ((relativeRatio P Q qPositive).mul (centeredRatio cell p q)) := by
          simp only [PositiveRatio.Equiv, QProb.Equiv, relativeRatio, centeredRatio, observedMass, referenceMass,
            P, Q, p, q, pPositive, positive, dif_pos, PositiveRatio.mul, PositiveRatio.inv, PositiveRatio.toQProb]
          ac_rfl
        have converted : ExactLog.Equiv (ExactLog.log (relativeRatio (observedMass cell denP) (referenceMass cell denQ) cell.2.property))
            (ExactLog.add baseline (ExactLog.log (centeredRatio cell p q))) := by
          rw [ExactLog.log_mul]
          exact (ExactLog.log_equiv_log_iff _ _).mpr ratios
        have scaled := ExactLog.scaleRatio_value_congr (observedMass cell denP) converted
        refine ExactLog.equiv_trans ?_ (ExactLog.equiv_trans scaled (ExactLog.scaleRatio_add_value ..))
        unfold relativeEntropyTerm
        rw [dif_pos (show 0 < (observedMass cell denP).num from positive),
          relativeRatio, dif_pos (show 0 < (observedMass cell denP).num from positive)]
        exact ExactLog.equiv_refl _
      · have zero := Nat.eq_zero_of_not_pos positive
        rw [relativeEntropyTerm_zero_num _ _ _ zero]
        have cancel (value : ExactLog) : ExactLog.Equiv (ExactLog.scaleRatio (observedMass cell denP) value) ExactLog.zero :=
          ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr (by
            simp only [observedMass, QProb.Equiv, QProb.zero, zero, Nat.zero_mul]) value)
            (ExactLog.scaleRatio_zero_weight value)
        exact ExactLog.equiv_symm (ExactLog.equiv_trans (ExactLog.add_congr (cancel _) (cancel _)) (by
          rw [ExactLog.zero_add]
          exact ExactLog.equiv_refl _))
    have baseSum : ExactLog.Equiv (ExactLog.listSum (cells.map cellBaseline)) (relativeEntropyTerm P Q qPositive) := by
      have weights := ExactLog.listSum_scaleRatio_weights (cells.map fun cell => observedMass cell denP) baseline
      rw [List.map_map] at weights
      have sum := QProb.listSum_mk_same_den denP.val denP.property (cells.map Prod.fst)
      rw [List.map_map] at sum
      refine ExactLog.equiv_trans weights (ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr sum baseline) ?_)
      unfold relativeEntropyTerm baseline relativeRatio
      rw [dif_pos (show 0 < P.num from pPositive), dif_pos (show 0 < P.num from pPositive)]
      exact ExactLog.equiv_refl _
    have centeredSum : ExactLog.Equiv (ExactLog.listSum (cells.map centered))
        (RationalAMGM.logMean (cells.map fun cell => (centeredRatio cell p q, cell.1)) denP denP.property) := by
      unfold RationalAMGM.logMean
      rw [List.map_map]
      apply ExactLog.listSum_map_congr
      intro cell _
      simp only [centered, observedMass, ExactLog.root, ExactLog.scaleRatio, ExactLog.log, Nat.one_mul]
      exact ExactLog.equiv_refl _
    have split := ExactLog.equiv_trans (ExactLog.listSum_map_congr cells _ _ terms)
      (ExactLog.equiv_trans (ExactLog.listSum_map_add cells cellBaseline centered) (ExactLog.add_congr baseSum centeredSum))
    have nonnegative := centered_mean_nonnegative cells p q rfl rfl denP
    apply (ExactLog.le_congr (ExactLog.equiv_refl (relativeEntropyTerm P Q qPositive)) split).mpr
    exact (ExactLog.le_congr (by rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _) (ExactLog.equiv_refl _)).mp
      (ExactLog.add_le_add (ExactLog.le_refl (relativeEntropyTerm P Q qPositive)) nonnegative)
  · have totalZero := Nat.eq_zero_of_not_pos pPositive
    rw [relativeEntropyTerm_zero_num _ _ _ totalZero]
    have cellZero (cell : MassPair) (member : cell ∈ cells) : cell.1 = 0 := by
      have bounded : cell.1 ≤ observedTotal cells := member_le_sum _ _ (List.mem_map_of_mem member)
      rw [totalZero] at bounded
      exact Nat.le_antisymm bounded (Nat.zero_le _)
    have terms := ExactLog.listSum_map_congr cells
      (fun cell => relativeEntropyTerm (observedMass cell denP) (referenceMass cell denQ) cell.2.property)
      (fun _ => ExactLog.zero) (fun cell member => by
        change ExactLog.Equiv (relativeEntropyTerm (observedMass cell denP) (referenceMass cell denQ) cell.2.property) ExactLog.zero
        rw [relativeEntropyTerm_zero_num _ _ _ (cellZero cell member)]
        exact ExactLog.equiv_refl _)
    have sumZero (entries : List MassPair) :
        ExactLog.Equiv (ExactLog.listSum (entries.map fun _ => ExactLog.zero)) ExactLog.zero := by
      induction entries with
      | nil => exact ExactLog.equiv_refl _
      | cons cell rest ih =>
        simpa only [List.map_cons, ExactLog.listSum, ExactLog.zero_add] using ih
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans terms (sumZero cells))).mpr (ExactLog.le_refl _)


open FiniteProbRecord in
/-- The contribution of a single event block. When the block has zero
reference mass it contributes zero on absolutely continuous inputs.
Use the finite KL checker to diagnose an actual support mismatch. -/
def Distro.eventRelativeEntropyTerm [DecidableEq A] (observed reference : Distro A) (event : Event A) : ExactLog :=
  let p := observed.record.probVal event
  let q := reference.record.probVal event
  if positive : 0 < q.num then relativeEntropyTerm p q positive else ExactLog.zero

private theorem event_block_bound [DecidableEq A] (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) (event : Event A) :
    ExactLog.LE (observed.eventRelativeEntropyTerm reference event)
      (ExactLog.listSum (((reference.positiveGrid grid).cells.attach.filter (fun cell => event cell.val)).map
        (fun cell => relativeEntropyTerm (observed.pmf cell.val) (reference.pmf cell.val)
          (reference.positiveGrid_positive grid cell.val cell.property)))) := by
  let active := reference.positiveGrid grid
  let selected := active.cells.attach.filter (fun cell => event cell.val)
  let pair (cell : { value : A // value ∈ active.cells }) : MassPair :=
    ⟨(observed.pmf cell.val).num, ⟨(reference.pmf cell.val).num,
      reference.positiveGrid_positive grid cell.val cell.property⟩⟩
  let block := selected.map pair
  have contents : selected.map (fun cell => cell.val) = active.cells.filter event := by
    change List.map Subtype.val (List.filter (event ∘ Subtype.val) active.cells.attach) = _
    rw [← List.filter_map, List.attach_map_subtype_val]
  have observedCount : observedTotal block = (observed.record.probVal event).num := by
    have summed := congrArg (fun values => (values.map fun value => (observed.pmf value).num).sum) contents
    have actual := observed.event_numerator_on_grid active (dominated.support observedSupport) event
    simpa only [observedTotal, block, pair, List.map_map, Function.comp_def] using summed.trans actual.symm
  have referenceCount : referenceTotal block = (reference.record.probVal event).num := by
    have summed := congrArg (fun values => (values.map fun value => (reference.pmf value).num).sum) contents
    have actual := reference.event_numerator_on_grid active (reference.positiveGrid_support grid referenceSupport) event
    simpa only [referenceTotal, block, pair, List.map_map, Function.comp_def] using summed.trans actual.symm
  by_cases positive : 0 < (reference.record.probVal event).num
  · have blockPositive : 0 < referenceTotal block := referenceCount.symm ▸ positive
    have compared := logSum_massPair block ⟨observed.record.den, observed.record.den_pos⟩
      ⟨reference.record.den, reference.record.den_pos⟩ blockPositive
    unfold Distro.eventRelativeEntropyTerm
    rw [dif_pos positive]
    have observedSame : QProb.Equiv ⟨observedTotal block, observed.record.den, observed.record.den_pos⟩
        (observed.record.probVal event) := by
      change observedTotal block * observed.record.den = (observed.record.probVal event).num * observed.record.den
      rw [observedCount]
    have referenceSame : QProb.Equiv ⟨referenceTotal block, reference.record.den, reference.record.den_pos⟩
        (reference.record.probVal event) := by
      change referenceTotal block * reference.record.den = (reference.record.probVal event).num * reference.record.den
      rw [referenceCount]
    have moved := (ExactLog.le_congr (relativeEntropyTerm_congr observedSame referenceSame blockPositive positive)
      (ExactLog.equiv_refl _)).mp compared
    simpa only [block, pair, List.map_map, Function.comp_def, observedMass, referenceMass,
      Distro.pmf, FiniteProbRecord.probVal] using moved
  · have empty : selected = [] := by
      by_cases existsCell : selected = []
      · exact existsCell
      · have member : ∃ cell, cell ∈ selected := by
          cases found : selected with
          | nil => exact False.elim (existsCell found)
          | cons first rest => exact ⟨first, List.mem_cons_self ..⟩
        obtain ⟨cell, present⟩ := member
        have bounded : (reference.pmf cell.val).num ≤ referenceTotal block := member_le_sum _ _
          (List.mem_map.mpr ⟨pair cell, List.mem_map_of_mem present, rfl⟩)
        have nonzero : 0 < referenceTotal block := Nat.lt_of_lt_of_le (pair cell).2.property bounded
        exact False.elim (positive (referenceCount ▸ nonzero))
    change ExactLog.LE (observed.eventRelativeEntropyTerm reference event) (ExactLog.listSum (selected.map _))
    simp only [Distro.eventRelativeEntropyTerm, positive, empty, List.map_nil, ExactLog.listSum]
    exact ExactLog.le_refl _

/-- Reading only one Boolean event and its complement can only lower the
finite KL divergence. The two event probabilities are exact rationals.
The proof groups the full list and uses conditional KL in each block. -/
theorem Distro.relativeEntropy_event_le [DecidableEq A] (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) (event : Event A) :
    ExactLog.LE
      (ExactLog.add (observed.eventRelativeEntropyTerm reference event)
        (observed.eventRelativeEntropyTerm reference (fun value => !event value)))
      (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated) := by
  have combined := ExactLog.add_le_add (event_block_bound observed reference grid observedSupport referenceSupport dominated event)
    (event_block_bound observed reference grid observedSupport referenceSupport dominated (fun value => !event value))
  apply ExactLog.le_trans combined
  unfold Distro.relativeEntropyOnSupport Distro.relativeEntropy
  rw [← ExactLog.listSum_append, ← List.map_append]
  apply (ExactLog.le_congr
    (ExactLog.listSum_perm ((List.filter_append_perm (fun cell => event cell.val)
      (reference.positiveGrid grid).cells.attach).map _)) (ExactLog.equiv_refl _)).mpr
  exact ExactLog.le_refl _

end Thesis.Probability.Distros
