import Thesis.CausalTransport.CliqueParityMoments
import Thesis.Probability.FiniteProductResponse
import Thesis.Probability.RationalSquareRoot
import Thesis.Probability.RationalNorm

namespace Thesis.Causality.ParityCutRecovery

open Probability
open CliqueParityMoments (Word masks mem_masks)

variable {vertices sources : Nat}

/-!
# Recover nonnegative edge means from exact cut moments

The observed nonzero masks partition vertices by their membership
patterns. Every zero-mean edge is internal to one part. We can set all
internal edges to zero and move each nonzero parallel bundle to one
edge, without changing any cut moment. The squared bundle mean is
recovered from the two individual part cuts and their union.
-/

abbrev Edges (vertices sources : Nat) := Fin sources → Option (Fin vertices × Fin vertices)

def cut (mask : Word vertices) (edge : Option (Fin vertices × Fin vertices)) : Bool :=
  match edge with
  | none => false
  | some (left, right) => Bool.xor (mask left) (mask right)

def cutMass (edges : Edges vertices sources) (weights : Fin sources → QProb) (mask : Word vertices) : QProb :=
  FiniteProduct.qProduct sources (fun source => if cut mask (edges source) then weights source else QProb.one)

private def profile (data : Word vertices → QProb) (vertex : Fin vertices) : List Bool :=
  (((masks vertices).filter (fun mask => decide (0 < (data mask).num))).map (fun mask => mask vertex))

/-- The first vertex with the same membership pattern in the nonzero cuts. -/
def representative (data : Word vertices → QProb) (vertex : Fin vertices) : Fin vertices :=
  ((List.finRange vertices).find? (fun other => decide (profile data other = profile data vertex))).getD vertex

private theorem representative_profile (data : Word vertices → QProb) (vertex : Fin vertices) :
    profile data (representative data vertex) = profile data vertex := by
  unfold representative
  cases result : (List.finRange vertices).find? (fun other => decide (profile data other = profile data vertex)) with
  | none => rfl
  | some other =>
    have hit := List.find?_some result
    exact of_decide_eq_true hit

private theorem representative_congr {data : Word vertices → QProb} {first second : Fin vertices}
    (same : profile data first = profile data second) :
    representative data first = representative data second := by
  unfold representative
  rw [same]
  cases found : (List.finRange vertices).find? (fun other => decide (profile data other = profile data second)) with
  | none =>
    have absent := List.find?_eq_none.mp found second (List.mem_finRange second)
    exact False.elim (absent (by simp))
  | some _ => rfl

private theorem selected_eq_of_profile {data : Word vertices → QProb} {left right : Fin vertices}
    (same : profile data left = profile data right) (mask : Word vertices) (live : 0 < (data mask).num) :
    mask left = mask right := by
  have inside : mask ∈ (masks vertices).filter (fun mask => decide (0 < (data mask).num)) :=
    List.mem_filter.mpr ⟨mem_masks mask, decide_eq_true live⟩
  unfold profile at same
  obtain ⟨index, listed⟩ := List.get_of_mem inside
  have atIndex := congrArg (fun bits : List Bool => bits[index.val]?) same
  simp only [List.getElem?_map, List.getElem?_eq_getElem index.isLt, Option.map_some, Option.some.injEq] at atIndex
  exact listed ▸ atIndex

private theorem profile_congr {data : Word vertices → QProb} {left right : Fin vertices}
    (all : ∀ mask, 0 < (data mask).num → mask left = mask right) :
    profile data left = profile data right := by
  apply List.map_congr_left
  intro mask listed
  exact all mask (of_decide_eq_true (List.mem_filter.mp listed).2)

private theorem representative_selected {data : Word vertices → QProb}
    (mask : Word vertices) (live : 0 < (data mask).num) (vertex : Fin vertices) :
    mask (representative data vertex) = mask vertex :=
  selected_eq_of_profile (representative_profile data vertex) mask live

private theorem representative_idem (data : Word vertices → QProb) (vertex : Fin vertices) :
    representative data (representative data vertex) = representative data vertex :=
  representative_congr (representative_profile data vertex)

def part (data : Word vertices → QProb) (center : Fin vertices) : Word vertices :=
  fun vertex => decide (representative data vertex = center)

private def union (left right : Word vertices) : Word vertices := fun v => left v || right v

private def ordered (left right : Fin vertices) : Fin vertices × Fin vertices :=
  if left.val ≤ right.val then (left, right) else (right, left)

private def bundleKey (data : Word vertices → QProb) (edge : Option (Fin vertices × Fin vertices)) :
    Option (Fin vertices × Fin vertices) :=
  match edge with
  | none => none
  | some (left, right) =>
    let first := representative data left
    let second := representative data right
    if first = second then none else some (ordered first second)

private def owner (edges : Edges vertices sources) (data : Word vertices → QProb) (source : Fin sources) : Fin sources :=
  ((List.finRange sources).find? (fun other => decide (bundleKey data (edges other) = bundleKey data (edges source)))).getD source

private theorem owner_key (edges : Edges vertices sources) (data : Word vertices → QProb) (source : Fin sources) :
    bundleKey data (edges (owner edges data source)) = bundleKey data (edges source) := by
  unfold owner
  cases result : (List.finRange sources).find? (fun other =>
    decide (bundleKey data (edges other) = bundleKey data (edges source))) with
  | none => rfl
  | some other =>
    have hit := List.find?_some result
    exact of_decide_eq_true hit

private theorem owner_congr {edges : Edges vertices sources} {data : Word vertices → QProb} {first second : Fin sources}
    (same : bundleKey data (edges first) = bundleKey data (edges second)) :
    owner edges data first = owner edges data second := by
  unfold owner
  rw [same]
  cases found : (List.finRange sources).find? (fun other =>
    decide (bundleKey data (edges other) = bundleKey data (edges second))) with
  | none =>
    have absent := List.find?_eq_none.mp found second (List.mem_finRange second)
    exact False.elim (absent (by simp))
  | some _ => rfl

private theorem owner_idem (edges : Edges vertices sources) (data : Word vertices → QProb) (source : Fin sources) :
    owner edges data (owner edges data source) = owner edges data source :=
  owner_congr (owner_key edges data source)

private theorem owner_eq_iff_key_eq {edges : Edges vertices sources} {data : Word vertices → QProb}
    {first second : Fin sources} :
    owner edges data first = owner edges data second ↔ bundleKey data (edges first) = bundleKey data (edges second) := by
  refine ⟨fun same => ?_, owner_congr⟩
  rw [← owner_key edges data first, ← owner_key edges data second, same]

private theorem view_cut {data : Word vertices → QProb} (mask : Word vertices) (live : 0 < (data mask).num)
    (edge : Option (Fin vertices × Fin vertices)) :
    cut mask edge = cut mask (bundleKey data edge) := by
  cases edge with
  | none => rfl
  | some ends =>
    obtain ⟨left, right⟩ := ends
    have leftAt := representative_selected mask live left
    have rightAt := representative_selected mask live right
    unfold bundleKey cut
    by_cases same : representative data left = representative data right
    · simp only [if_pos same]
      rw [← leftAt, ← rightAt, same, Bool.xor_self]
    · simp only [if_neg same]
      rw [← leftAt, ← rightAt]
      unfold ordered
      split
      · rfl
      · exact Bool.xor_comm _ _

private theorem qProduct_group (owner : Fin sources → Fin sources) (weights : Fin sources → QProb) :
    QProb.Equiv (FiniteProduct.qProduct sources weights)
      (FiniteProduct.qProduct sources (fun i =>
        FiniteProduct.qProduct sources (fun source => if owner source = i then weights source else QProb.one))) := by
  refine QProb.equiv_symm (QProb.equiv_trans (FiniteProduct.qProduct_exchange sources sources _) ?_)
  exact FiniteProduct.qProduct_congr sources (fun source => by
    simpa only [eq_comm] using FiniteProduct.qProduct_singleton sources (owner source) (weights source))

private theorem zero_edge_internal (edges : Edges vertices sources) (weights : Fin sources → QProb)
    (data : Word vertices → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (index : Fin sources) (left right : Fin vertices) (ends : edges index = some (left, right))
    (zero : (weights index).num = 0) : representative data left = representative data right := by
  apply representative_congr
  apply profile_congr
  intro mask live
  cases selected : cut mask (edges index) with
  | false =>
    rw [ends] at selected
    change Bool.xor (mask left) (mask right) = false at selected
    cases hl : mask left <;> cases hr : mask right <;> simp_all
  | true =>
    have all := (FiniteProduct.qProduct_num_pos_iff sources _).mp ((QProb.equiv_num_pos_iff (fit mask)).mpr live)
    have atEdge := all index
    rw [if_pos selected, zero] at atEdge
    exact False.elim ((Nat.lt_irrefl 0) atEdge)

private theorem live_parts (edges : Edges vertices sources) (weights : Fin sources → QProb)
    (data : Word vertices → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (select : Word vertices) :
    0 < (data (fun v => select (representative data v))).num := by
  apply (QProb.equiv_num_pos_iff (fit _)).mp
  apply (FiniteProduct.qProduct_num_pos_iff sources _).mpr
  intro index
  cases result : edges index with
  | none => exact Nat.succ_pos 0
  | some pair =>
    obtain ⟨left, right⟩ := pair
    cases Nat.eq_zero_or_pos (weights index).num with
    | inl zero =>
      have internal := zero_edge_internal edges weights data fit index left right result zero
      simp only [cut, internal, Bool.xor_self, Bool.false_eq_true, if_false, QProb.one, Nat.succ_pos]
    | inr positive =>
      split
      · exact positive
      · exact Nat.succ_pos 0

/-- The aggregate mean of all edges with the same key. -/
private def bundleMass (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (key : Fin vertices × Fin vertices) : QProb :=
  FiniteProduct.qProduct sources (fun i => if bundleKey data (edges i) = some key then weights i else QProb.one)

private theorem bundle_eq_iff {data : Word vertices → QProb} {a b : Fin vertices}
    (order : a.val < b.val) (left right : Fin vertices) :
    bundleKey data (some (left, right)) = some (a,b) ↔
      (representative data left = a ∧ representative data right = b) ∨
      (representative data left = b ∧ representative data right = a) := by
  let x := representative data left
  let y := representative data right
  change (if x = y then none else some (ordered x y)) = some (a,b) ↔ _
  change _ ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  have different : a ≠ b := fun eq => (Nat.ne_of_lt order) (congrArg Fin.val eq)
  by_cases same : x = y
  · rw [if_pos same]
    constructor
    · intro impossible
      cases impossible
    · rintro (⟨first, second⟩ | ⟨first, second⟩)
      · exact False.elim (different (first.symm.trans (same.trans second)))
      · exact False.elim (different (second.symm.trans (same.symm.trans first)))
  · rw [if_neg same]
    unfold ordered
    by_cases forward : x.val ≤ y.val
    · simp only [if_pos forward, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Or.inl, fun result => result.elim id fun swapped =>
        False.elim (Nat.not_le_of_lt order (by simpa only [swapped.1, swapped.2] using forward))⟩
    · simp only [if_neg forward, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro same
        exact Or.inr ⟨same.2, same.1⟩
      · rintro (⟨first, second⟩ | ⟨first, second⟩)
        · exact False.elim (forward (by simpa only [first, second] using Nat.le_of_lt order))
        · exact ⟨second, first⟩

private theorem multiply_pair_cuts (edges : Edges vertices sources) (weights : Fin sources → QProb)
    (data : Word vertices → QProb) (a b : Fin vertices) (order : a.val < b.val) :
    (QProb.mul (cutMass edges weights (part data a)) (cutMass edges weights (part data b))).Equiv
      (QProb.mul (QProb.mul (bundleMass edges data weights (a,b)) (bundleMass edges data weights (a,b)))
        (cutMass edges weights (union (part data a) (part data b)))) := by
  let first := fun i => if cut (part data a) (edges i) then weights i else QProb.one
  let second := fun i => if cut (part data b) (edges i) then weights i else QProb.one
  let paired := fun i => if bundleKey data (edges i) = some (a,b) then weights i else QProb.one
  let total := fun i => if cut (union (part data a) (part data b)) (edges i) then weights i else QProb.one
  have pointwise (i : Fin sources) :
      (QProb.mul (first i) (second i)).Equiv (QProb.mul (QProb.mul (paired i) (paired i)) (total i)) := by
    unfold first second paired total
    cases selected : edges i with
    | none => simp [cut, bundleKey, QProb.Equiv, QProb.mul, QProb.one]
    | some ends =>
      obtain ⟨left, right⟩ := ends
      have disjoint : a ≠ b := fun eq => (Nat.ne_of_lt order) (congrArg Fin.val eq)
      simp only [bundle_eq_iff order]
      by_cases la : representative data left = a <;>
        by_cases lb : representative data left = b <;>
        by_cases ra : representative data right = a <;>
        by_cases rb : representative data right = b
      all_goals first
        | exact False.elim (disjoint (la.symm.trans lb))
        | exact False.elim (disjoint (ra.symm.trans rb))
        | simp [cut, union, part, la, lb, ra, rb, disjoint, Ne.symm disjoint, QProb.Equiv, QProb.mul, QProb.one] <;> ac_rfl
  refine QProb.equiv_trans (QProb.equiv_symm (FiniteProduct.qProduct_pointwise_mul sources first second)) ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr sources pointwise) ?_
  exact QProb.equiv_trans (FiniteProduct.qProduct_pointwise_mul sources _ total)
    (QProb.mul_congr (FiniteProduct.qProduct_pointwise_mul sources paired paired) (QProb.equiv_refl _))

/-- The nonzero union moment is the divisor in the bundle square. -/
private def bundleSquare? (data : Word vertices → QProb) (a b : Fin vertices) : Option QProb :=
  let joined := data (union (part data a) (part data b))
  if live : 0 < joined.num then
    some (QProb.div (QProb.mul (data (part data a)) (data (part data b))) joined live)
  else none

private theorem bundleSquare_of_fit (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (a b : Fin vertices) (order : a.val < b.val) :
    ∃ value, bundleSquare? data a b = some value ∧
      (QProb.mul (bundleMass edges data weights (a,b)) (bundleMass edges data weights (a,b))).Equiv value := by
  let selected := union (part data a) (part data b)
  have live : 0 < (data selected).num :=
    live_parts edges weights data fit (fun r => decide (r = a) || decide (r = b))
  let square := QProb.mul (bundleMass edges data weights (a,b)) (bundleMass edges data weights (a,b))
  let product := QProb.mul (data (part data a)) (data (part data b))
  refine ⟨QProb.div product (data selected) live, ?_, ?_⟩
  · unfold bundleSquare?
    rw [dif_pos live]
  · have compared : product.Equiv (QProb.mul square (data selected)) :=
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm (fit _)) (QProb.equiv_symm (fit _)))
        (QProb.equiv_trans (multiply_pair_cuts edges weights data a b order)
          (QProb.mul_congr (QProb.equiv_refl _) (fit _)))
    have cancel : (QProb.div (QProb.mul square (data selected)) (data selected) live).Equiv square := by
      simp only [QProb.Equiv, QProb.div, QProb.mul]
      ac_rfl
    exact QProb.equiv_symm (QProb.equiv_trans
      (QProb.div_congr compared (QProb.equiv_refl _) live live) cancel)

/-- The candidate means use the recovered square root on one edge in each
bundle and the unit on the other parallel edges. A zero mean is assigned
to every edge internal to an observed part. -/
def recoveredMean? (edges : Edges vertices sources) (data : Word vertices → QProb)
    (index : Fin sources) : Option QProb :=
  match bundleKey data (edges index) with
  | none => some (if (edges index).isSome then QProb.zero else QProb.one)
  | some (a,b) =>
    if owner edges data index = index then
      (bundleSquare? data a b).bind QProb.squareRoot?
    else some QProb.one

private theorem bundleKey_order {data : Word vertices → QProb} {edge : Option (Fin vertices × Fin vertices)}
    {a b : Fin vertices} (key : bundleKey data edge = some (a,b)) : a.val < b.val := by
  cases edge with
  | none => cases key
  | some ends =>
    obtain ⟨left, right⟩ := ends
    unfold bundleKey at key
    dsimp only at key
    split at key
    · cases key
    · rename_i different
      unfold ordered at key
      split at key
      · rename_i order
        cases key
        exact Nat.lt_of_le_of_ne order (fun equal => different (Fin.ext equal))
      · rename_i order
        cases key
        exact Nat.lt_of_not_ge order

private theorem recover_spec (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (index : Fin sources) :
    ∃ rate, recoveredMean? edges data index = some rate ∧
      rate.Equiv (match bundleKey data (edges index) with
        | none => if (edges index).isSome then QProb.zero else QProb.one
        | some key => if owner edges data index = index then bundleMass edges data weights key else QProb.one) := by
  unfold recoveredMean?
  cases key : bundleKey data (edges index) with
  | none => exact ⟨_, rfl, QProb.equiv_refl _⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    by_cases leader : owner edges data index = index
    · simp only [if_pos leader]
      obtain ⟨value, produced, square⟩ := bundleSquare_of_fit edges data weights fit a b (bundleKey_order key)
      rw [produced]
      exact QProb.squareRoot?_complete value _ square
    · simp only [if_neg leader]
      exact ⟨_, rfl, QProb.equiv_refl _⟩

private theorem qProduct_unit (weights : Fin n → QProb) (unit : ∀ i, (weights i).LE QProb.one) :
    (FiniteProduct.qProduct n weights).LE QProb.one := by
  induction n with
  | zero => exact QProb.le_refl _
  | succ n ih =>
    have step := QProb.mul_le_mul (unit (Fin.last n)) (ih (fun i => weights i.castSucc) (fun i => unit i.castSucc))
    exact step

def recoveredMean (edges : Edges vertices sources) (data : Word vertices → QProb) (source : Fin sources) : QProb :=
  (recoveredMean? edges data source).getD QProb.zero

theorem recoveredMean_no_edge (edges : Edges vertices sources) (data : Word vertices → QProb)
    (source : Fin sources) (absent : edges source = none) : recoveredMean edges data source = QProb.one := by
  unfold recoveredMean recoveredMean? bundleKey
  rw [absent]
  rfl

private theorem recoveredMean_spec (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (index : Fin sources) :
    (recoveredMean edges data index).Equiv (match bundleKey data (edges index) with
      | none => if (edges index).isSome then QProb.zero else QProb.one
      | some key => if owner edges data index = index then bundleMass edges data weights key else QProb.one) := by
  obtain ⟨rate, found, exactValue⟩ := recover_spec edges data weights fit index
  unfold recoveredMean
  rw [found]
  exact exactValue

private theorem group_cut (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask))
    (mask : Word vertices) (live : 0 < (data mask).num) (index : Fin sources) :
    (FiniteProduct.qProduct sources (fun source => if owner edges data source = index then
      (if cut mask (edges source) then weights source else QProb.one) else QProb.one)).Equiv
      (if cut mask (edges index) then recoveredMean edges data index else QProb.one) := by
  have sameCut (source : Fin sources) (same : owner edges data source = index) :
      cut mask (edges source) = cut mask (edges index) := by
    rw [view_cut mask live (edges source), view_cut mask live (edges index),
      ← same, owner_key]
  cases selected : cut mask (edges index) with
  | false =>
    refine QProb.equiv_trans (FiniteProduct.qProduct_congr sources (fun source => ?_))
      (FiniteProduct.qProduct_one sources)
    by_cases same : owner edges data source = index
    · rw [if_pos same, sameCut source same, selected]
      exact QProb.equiv_refl _
    · rw [if_neg same]
      exact QProb.equiv_refl _
  | true =>
    have active : ∃ key, bundleKey data (edges index) = some key := by
      have usable := view_cut mask live (edges index)
      rw [selected] at usable
      cases key : bundleKey data (edges index) with
      | none => rw [key] at usable; cases usable
      | some pair => exact ⟨pair, rfl⟩
    obtain ⟨key, active⟩ := active
    have recovered := recoveredMean_spec edges data weights fit index
    rw [active] at recovered
    by_cases leader : owner edges data index = index
    · simp only [if_pos leader] at recovered
      refine QProb.equiv_trans (FiniteProduct.qProduct_congr sources (fun source => ?_)) (QProb.equiv_symm recovered)
      change (if owner edges data source = index then
        (if cut mask (edges source) then weights source else QProb.one) else QProb.one).Equiv
          (if bundleKey data (edges source) = some key then weights source else QProb.one)
      have sameBucket : owner edges data source = index ↔ bundleKey data (edges source) = some key := by
        rw [← active, ← owner_eq_iff_key_eq, leader]
      by_cases same : owner edges data source = index
      · rw [if_pos same, if_pos (sameBucket.mp same), sameCut source same, selected]
        exact QProb.equiv_refl _
      · rw [if_neg same, if_neg (fun equal => same (sameBucket.mpr equal))]
        exact QProb.equiv_refl _
    · simp only [if_neg leader] at recovered
      refine QProb.equiv_trans (FiniteProduct.qProduct_congr sources (fun source => ?_))
        (QProb.equiv_trans (FiniteProduct.qProduct_one sources) (QProb.equiv_symm recovered))
      have different : owner edges data source ≠ index := by
        intro same
        exact leader (by rw [← same, owner_idem])
      rw [if_neg different]
      exact QProb.equiv_refl _

/-- If the supplied table admits a system of unit-interval edge means, the
data-only reconstruction returns valid means and matches the entire cut
table. In particular a zero cut remains zero even though division was
used only on unions of complete parts. -/
theorem recover_complete (edges : Edges vertices sources) (data : Word vertices → QProb)
    (weights : Fin sources → QProb) (unit : ∀ i, (weights i).LE QProb.one)
    (fit : ∀ mask, (cutMass edges weights mask).Equiv (data mask)) :
    (∀ i, (recoveredMean? edges data i).isSome = true ∧ (recoveredMean edges data i).LE QProb.one) ∧
      ∀ mask, (cutMass edges (recoveredMean edges data) mask).Equiv (data mask) := by
  constructor
  · intro index
    obtain ⟨rate, found, exactValue⟩ := recover_spec edges data weights fit index
    refine ⟨by rw [found]; rfl, ?_⟩
    have equivalent := recoveredMean_spec edges data weights fit index
    apply QProb.le_congr (QProb.equiv_symm equivalent) (QProb.equiv_refl _)
    cases key : bundleKey data (edges index) with
    | none =>
      change (if (edges index).isSome then QProb.zero else QProb.one).LE QProb.one
      split
      · exact QProb.zero_le _
      · exact QProb.le_refl _
    | some pair =>
      change (if owner edges data index = index then bundleMass edges data weights pair else QProb.one).LE QProb.one
      split
      · exact qProduct_unit _ (fun i => by split; exact unit i; exact QProb.le_refl _)
      · exact QProb.le_refl _
  · intro mask
    cases Nat.eq_zero_or_pos (data mask).num with
    | inr positive =>
      exact QProb.equiv_trans (QProb.equiv_symm
        (QProb.equiv_trans (qProduct_group (owner edges data) _)
          (FiniteProduct.qProduct_congr sources (fun i => group_cut edges data weights fit mask positive i))))
        (fit mask)
    | inl zero =>
      have actualZero : (cutMass edges (recoveredMean edges data) mask).num = 0 := by
        cases Nat.eq_zero_or_pos (cutMass edges (recoveredMean edges data) mask).num with
        | inl zero => exact zero
        | inr live =>
          have all := (FiniteProduct.qProduct_num_pos_iff sources _).mp live
          have oldPositive : 0 < (cutMass edges weights mask).num := by
            apply (FiniteProduct.qProduct_num_pos_iff sources _).mpr
            intro index
            split
            · rename_i selected
              cases Nat.eq_zero_or_pos (weights index).num with
              | inr positive => exact positive
              | inl absent =>
                cases edge : edges index with
                | none => rw [edge] at selected; cases selected
                | some edgeEnds =>
                  obtain ⟨left,right⟩ := edgeEnds
                  have inside := zero_edge_internal edges weights data fit index left right edge absent
                  have value := recoveredMean_spec edges data weights fit index
                  have key : bundleKey data (edges index) = none := by
                    rw [edge]
                    change (if representative data left = representative data right then none else _) = _
                    rw [if_pos inside]
                  rw [key, edge] at value
                  have noneWeight : (recoveredMean edges data index).num = 0 :=
                    (QProb.equiv_num_zero_iff value).mpr rfl
                  have atEdge := all index
                  rw [if_pos selected, noneWeight] at atEdge
                  exact False.elim ((Nat.lt_irrefl 0) atEdge)
            · exact Nat.succ_pos 0
          have impossible := (QProb.equiv_num_pos_iff (fit mask)).mp oldPositive
          rw [zero] at impossible
          exact False.elim ((Nat.lt_irrefl 0) impossible)
      change (cutMass edges (recoveredMean edges data) mask).num * (data mask).den =
        (data mask).num * (cutMass edges (recoveredMean edges data) mask).den
      rw [actualZero, zero, Nat.zero_mul, Nat.zero_mul]

end Thesis.Causality.ParityCutRecovery
