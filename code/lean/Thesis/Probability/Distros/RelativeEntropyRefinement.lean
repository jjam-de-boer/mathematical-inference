import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.Distros.RelativeEntropyGrouping

namespace Thesis.Probability.Distros

/-!
# KL under a deterministic change of description

Each target label contributes the KL comparison of the two class masses,
plus the observed class mass times the KL of its two conditional laws.
The source grid can be smaller than the ambient type, and the target may
contain classes of zero mass, including empty fibres. No conditional is
formed in a null observed class. Absolute continuity is checked on the
source; a positive observed class then has positive reference mass.
-/

private theorem sum_positive_of_member {masses : List QProb} {mass : QProb}
    (member : mass ∈ masses) (positive : 0 < mass.num) : 0 < (QProb.listSum masses).num := by
  induction masses with
  | nil => cases member
  | cons head tail ih =>
      change 0 < head.num * (QProb.listSum tail).den + (QProb.listSum tail).num * head.den
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.lt_of_lt_of_le (Nat.mul_pos positive (QProb.listSum tail).den_pos) (Nat.le_add_right ..)
      · exact Nat.lt_of_lt_of_le (Nat.mul_pos (ih later) head.den_pos) (Nat.le_add_left ..)

private theorem positive_member_of_sum (masses : List QProb) (positive : 0 < (QProb.listSum masses).num) :
    ∃ mass ∈ masses, 0 < mass.num := by
  induction masses with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons head tail ih =>
      by_cases headPositive : 0 < head.num
      · exact ⟨head, List.mem_cons_self .., headPositive⟩
      · change 0 < head.num * (QProb.listSum tail).den + (QProb.listSum tail).num * head.den at positive
        rw [Nat.eq_zero_of_not_pos headPositive, Nat.zero_mul, Nat.zero_add] at positive
        have tailPositive : 0 < (QProb.listSum tail).num :=
          Nat.pos_of_ne_zero (fun zero => Nat.lt_irrefl 0 (by simpa only [zero, Nat.zero_mul] using positive))
        obtain ⟨mass, member, live⟩ := ih tailPositive
        exact ⟨mass, List.mem_cons_of_mem _ member, live⟩

private theorem positive_reference_sum (cells : List (QProb × QProb))
    (dominated : ∀ cell ∈ cells, 0 < cell.1.num → 0 < cell.2.num)
    (positive : 0 < (QProb.listSum (cells.map Prod.fst)).num) :
    0 < (QProb.listSum (cells.map Prod.snd)).num := by
  obtain ⟨mass, member, live⟩ := positive_member_of_sum _ positive
  obtain ⟨cell, listed, rfl⟩ := List.mem_map.mp member
  exact sum_positive_of_member (List.mem_map_of_mem listed) (dominated cell listed live)

private theorem divide_sum_normalized (masses : List QProb) (live : 0 < (QProb.listSum masses).num) :
    QProb.Equiv (QProb.listSum (masses.map fun p => QProb.div p (QProb.listSum masses) live)) QProb.one := by
  let total := QProb.listSum masses
  let inverse : QProb := ⟨total.den, total.num, live⟩
  have multiplied := QProb.listSum_mul masses inverse
  exact QProb.equiv_trans (QProb.equiv_symm multiplied) (QProb.div_self total live)

/-- Conditional comparison on one block, already weighted by its observed
mass. Its two conditionals are formed only in the positive-mass branch. -/
def weightedConditionalKL (cells : List (QProb × QProb)) : ExactLog :=
  let p := QProb.listSum (cells.map Prod.fst)
  let q := QProb.listSum (cells.map Prod.snd)
  if hp : 0 < p.num then
    if hq : 0 < q.num then
      ExactLog.scaleRatio p (finiteKLSum (cells.map fun (a, b) => (QProb.div a p hp, QProb.div b q hq)))
    else ExactLog.zero
  else ExactLog.zero

/-- Decompose the comparison of one block into the contribution of its
class masses and the comparison of its normalized conditional columns. -/
theorem finiteKLSum_split (cells : List (QProb × QProb))
    (dominated : ∀ cell ∈ cells, 0 < cell.1.num → 0 < cell.2.num) :
    ExactLog.Equiv (finiteKLSum cells)
      (ExactLog.add
        (finiteKLTerm (QProb.listSum (cells.map Prod.fst)) (QProb.listSum (cells.map Prod.snd)))
        (weightedConditionalKL cells)) := by
  let p := QProb.listSum (cells.map Prod.fst)
  let q := QProb.listSum (cells.map Prod.snd)
  by_cases hp : 0 < p.num
  · have hq : 0 < q.num := positive_reference_sum cells dominated hp
    let conditional := fun cell : QProb × QProb => (QProb.div cell.1 p hp, QProb.div cell.2 q hq)
    have normalized : QProb.Equiv (QProb.listSum ((cells.map conditional).map Prod.fst)) QProb.one := by
      simpa only [List.map_map, Function.comp_def, conditional] using divide_sum_normalized (cells.map Prod.fst) hp
    have support : ∀ cell ∈ cells.map conditional, 0 < cell.1.num → 0 < cell.2.num := by
      intro cell listed live
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp listed
      change 0 < original.1.num * p.den at live
      have positive : 0 < original.1.num :=
        Nat.pos_of_ne_zero (fun zero => Nat.lt_irrefl 0 (by simpa only [zero, Nat.zero_mul] using live))
      exact Nat.mul_pos (dominated original member positive) q.den_pos
    have factor := finiteKLSum_scale p q (cells.map conditional) (fun _ => hq) support normalized
    have fine := ExactLog.listSum_map_congr cells
      (fun cell => finiteKLTerm cell.1 cell.2)
      (fun cell => finiteKLTerm (QProb.mul p (conditional cell).1) (QProb.mul q (conditional cell).2))
      (fun cell _ => finiteKLTerm_congr (QProb.equiv_symm (QProb.mul_div_cancel cell.1 p hp))
        (QProb.equiv_symm (QProb.mul_div_cancel cell.2 q hq)))
    have compare := ExactLog.equiv_trans fine (by simpa only [finiteKLSum, List.map_map, Function.comp_def] using factor)
    have pLive : 0 < (QProb.listSum (cells.map Prod.fst)).num := hp
    have qLive : 0 < (QProb.listSum (cells.map Prod.snd)).num := hq
    simpa only [weightedConditionalKL, dif_pos pLive, dif_pos qLive, finiteKLSum,
      List.map_map, Function.comp_def, conditional, p, q] using compare
  · have fine := ExactLog.listSum_map_congr cells
      (fun cell => finiteKLTerm cell.1 cell.2) (fun _ => ExactLog.zero) (fun cell listed => by
        have zero := Nat.eq_zero_of_not_pos (fun live => hp (sum_positive_of_member (List.mem_map_of_mem listed) live))
        change ExactLog.Equiv (finiteKLTerm cell.1 cell.2) ExactLog.zero
        rw [finiteKLTerm_of_zero _ _ zero]
        exact ExactLog.equiv_refl _)
    rw [ExactLog.listSum_map_zero] at fine
    have pNull : ¬ 0 < (QProb.listSum (cells.map Prod.fst)).num := hp
    simpa only [finiteKLSum, weightedConditionalKL, dif_neg pNull,
      finiteKLTerm_of_zero _ _ (Nat.eq_zero_of_not_pos pNull), ExactLog.zero_add] using fine

private theorem listSum_filter_zero (values : List A) (selected : A → Bool) (term : A → ExactLog)
    (vanishes : ∀ value, selected value = false → term value = ExactLog.zero) :
    ExactLog.listSum ((values.filter selected).map term) = ExactLog.listSum (values.map term) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      cases chosen : selected head
      · simp [chosen, List.map_cons, ExactLog.listSum, ih,
          vanishes head chosen, ExactLog.zero_add]
      · simp [chosen, List.map_cons, ExactLog.listSum, ih]

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

/-- The full-grid sum is usable as the finite KL value after the actual
support check. Reference-null cells contribute zero to this sum. -/
theorem Distro.relativeEntropyOnSupport_eq_gridSum (p q : Distro A) (grid : EntropyGrid A)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ grid.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ grid.cells))
    (dominated : p.GridAbsolutelyContinuous q grid) :
    ExactLog.Equiv (p.relativeEntropyOnSupport q grid pSupport qSupport dominated)
      (finiteKLSum (grid.cells.map fun x => (p.pmf x, q.pmf x))) := by
  let active := q.positiveGrid grid
  let term := fun x => finiteKLTerm (p.pmf x) (q.pmf x)
  have terms := ExactLog.listSum_map_congr active.cells.attach
    (fun cell => relativeEntropyTerm (p.pmf cell.val) (q.pmf cell.val)
      (q.positiveGrid_positive grid cell.val cell.property))
    (fun cell => term cell.val) (fun cell _ => by
      simp only [term, finiteKLTerm, dif_pos (q.positiveGrid_positive grid cell.val cell.property)]
      exact ExactLog.equiv_refl _)
  rw [List.attach_map_val (f := term)] at terms
  have expanded := listSum_filter_zero grid.cells (fun x => decide (0 < (q.pmf x).num)) term (fun x absent => by
    have null : ¬ 0 < (q.pmf x).num := fun live => by simp [live] at absent
    simp [term, finiteKLTerm, null])
  exact ExactLog.equiv_trans terms (by
    simp only [finiteKLSum, List.map_map, Function.comp_def]
    rw [← expanded]
    exact ExactLog.equiv_refl _)

/-- Cell probabilities from both laws, with the same cells on each side. -/
def Distro.fiberMassPairs (p q : Distro A) (source : EntropyGrid A) (f : A → B) (value : B) :
    List (QProb × QProb) :=
  (source.fiber f value).map fun cell => (p.pmf cell, q.pmf cell)

private theorem Distro.fiberMassPairs_dominated (p q : Distro A) (source : EntropyGrid A) (f : A → B)
    (dominated : p.GridAbsolutelyContinuous q source) (value : B) :
    ∀ cell ∈ p.fiberMassPairs q source f value, 0 < cell.1.num → 0 < cell.2.num := by
  intro pair listed positive
  obtain ⟨cell, member, rfl⟩ := List.mem_map.mp listed
  exact dominated cell (List.mem_filter.mp member).1 positive

/-- Pushforward preserves absolute continuity, even if some listed target
labels have no source cells. -/
theorem Distro.map_gridAbsolutelyContinuous (p q : Distro A) (f : A → B)
    (source : EntropyGrid A) (target : EntropyGrid B)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells))
    (dominated : p.GridAbsolutelyContinuous q source) :
    (p.map f).GridAbsolutelyContinuous (q.map f) target := by
  intro value _ live
  have pSum := (QProb.equiv_num_pos_iff (p.map_pmf_fiber_supported f source pSupport value)).mp live
  have ref := positive_reference_sum (p.fiberMassPairs q source f value)
    (p.fiberMassPairs_dominated q source f dominated value)
    (by simpa only [fiberMassPairs, List.map_map, Function.comp_def] using pSum)
  exact (QProb.equiv_num_pos_iff (q.map_pmf_fiber_supported f source qSupport value)).mpr
    (by simpa only [fiberMassPairs, List.map_map, Function.comp_def] using ref)

omit [DecidableEq A] [DecidableEq B] in
private theorem listSum_flatMap (values : List B) (cells : B → List A) (term : A → ExactLog) :
    ExactLog.listSum ((values.flatMap cells).map term) =
      ExactLog.listSum (values.map fun value => ExactLog.listSum ((cells value).map term)) := by
  induction values with
  | nil => rfl
  | cons value more ih =>
      simp only [List.flatMap_cons, List.map_append, ExactLog.listSum_append, List.map_cons, ExactLog.listSum, ih]

/-- Relative-entropy chain rule for a deterministic finite quotient.
The fine and coarse terms use the checked finite-KL meaning on the
respective supports. The weighted conditional terms retain zero classes. -/
theorem Distro.relativeEntropy_map_chain (p q : Distro A) (f : A → B)
    (source : EntropyGrid A) (target : EntropyGrid B)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells))
    (pTarget : (p.map f).AlmostSurely (fun value => value ∈ target.cells))
    (qTarget : (q.map f).AlmostSurely (fun value => value ∈ target.cells))
    (covers : ∀ cell ∈ source.cells, f cell ∈ target.cells)
    (dominated : p.GridAbsolutelyContinuous q source) :
    ExactLog.Equiv (p.relativeEntropyOnSupport q source pSupport qSupport dominated)
      (ExactLog.add
        ((p.map f).relativeEntropyOnSupport (q.map f) target pTarget qTarget
          (p.map_gridAbsolutelyContinuous q f source target pSupport qSupport dominated))
        (ExactLog.listSum (target.cells.map fun value => weightedConditionalKL (p.fiberMassPairs q source f value)))) := by
  let term := fun cell => finiteKLTerm (p.pmf cell) (q.pmf cell)
  let pairs := p.fiberMassPairs q source f
  let coarse := fun value => finiteKLTerm ((p.map f).pmf value) ((q.map f).pmf value)
  let within := fun value => weightedConditionalKL (pairs value)
  have rearranged := ExactLog.listSum_perm ((source.fiber_partition target f covers).map term)
  rw [listSum_flatMap] at rearranged
  have block (value : B) : ExactLog.Equiv (finiteKLSum (pairs value))
      (ExactLog.add (coarse value) (within value)) := by
    refine ExactLog.equiv_trans (finiteKLSum_split _ (p.fiberMassPairs_dominated q source f dominated value))
      (ExactLog.add_congr ?_ (ExactLog.equiv_refl _))
    apply finiteKLTerm_congr
    · simpa only [pairs, fiberMassPairs, List.map_map, Function.comp_def] using
        QProb.equiv_symm (p.map_pmf_fiber_supported f source pSupport value)
    · simpa only [pairs, fiberMassPairs, List.map_map, Function.comp_def] using
        QProb.equiv_symm (q.map_pmf_fiber_supported f source qSupport value)
  have compared := ExactLog.listSum_map_congr target.cells (fun value => finiteKLSum (pairs value))
    (fun value => ExactLog.add (coarse value) (within value)) (fun value _ => block value)
  have fine := p.relativeEntropyOnSupport_eq_gridSum q source pSupport qSupport dominated
  have targetSum := (p.map f).relativeEntropyOnSupport_eq_gridSum (q.map f) target pTarget qTarget
    (p.map_gridAbsolutelyContinuous q f source target pSupport qSupport dominated)
  refine ExactLog.equiv_trans fine (ExactLog.equiv_trans ?_ (ExactLog.equiv_trans compared ?_))
  · simpa only [finiteKLSum, pairs, term, fiberMassPairs, List.map_map, Function.comp_def] using rearranged
  · exact ExactLog.equiv_trans (ExactLog.listSum_map_add _ coarse within)
      (ExactLog.add_congr (ExactLog.equiv_symm (by
        simpa only [finiteKLSum, List.map_map, Function.comp_def, coarse] using targetSum))
        (ExactLog.equiv_refl _))

end Thesis.Probability.Distros
