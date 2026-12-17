import Init.Data.List.FinRange
import Init.Data.List.Nat

namespace Thesis.Causality.ParitySourceFactorization

/-!
# Factorization of fixed parity on a source rectangle

Each vertex reads its declared sources. When distinct sources meet in
at most one vertex, varying one source has the same effect on each
vertex in every environment. Fixed parity proves this by comparing an
environment with one that agrees with it only on the sources visible
at the vertex being tested. The factorization then follows by replacing
one coordinate at a time from a supplied reference draw.

This layer concerns actual draws on a rectangle. A probabilistic
caller can use the positive support type of each independent factor as
the corresponding coordinate type.
-/

def xorOn {α : Type u} (indices : List α) (bits : α → Bool) : Bool :=
  indices.foldr (fun index total => Bool.xor (bits index) total) false

theorem xorOn_congr {α : Type u} (indices : List α) (left right : α → Bool)
    (same : ∀ index ∈ indices, left index = right index) :
    xorOn indices left = xorOn indices right := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change Bool.xor (left head) (xorOn tail left) = Bool.xor (right head) (xorOn tail right)
    rw [same head (List.mem_cons_self ..), ih (fun i hi => same i (List.mem_cons_of_mem _ hi))]

theorem xorOn_xor {α : Type u} (indices : List α) (left right : α → Bool) :
    xorOn indices (fun i => Bool.xor (left i) (right i)) =
      Bool.xor (xorOn indices left) (xorOn indices right) := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change Bool.xor (Bool.xor (left head) (right head)) (xorOn tail (fun i => Bool.xor (left i) (right i))) =
      Bool.xor (Bool.xor (left head) (xorOn tail left)) (Bool.xor (right head) (xorOn tail right))
    rw [ih]
    cases left head <;> cases right head <;> cases xorOn tail left <;> cases xorOn tail right <;> rfl

theorem xorOn_false {α : Type u} (indices : List α) : xorOn indices (fun _ => false) = false := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    change Bool.xor false (xorOn tail (fun _ => false)) = _
    rw [ih]
    rfl

theorem and_xorOn {α : Type u} (indices : List α) (bit : Bool) (bits : α → Bool) :
    (bit && xorOn indices bits) = xorOn indices (fun i => bit && bits i) := by
  cases bit
  · exact (xorOn_false indices).symm
  · rfl

theorem xorOn_swap {α : Type u} {β : Type v} (rows : List α) (columns : List β)
    (bits : α → β → Bool) :
    xorOn rows (fun row => xorOn columns (bits row)) =
      xorOn columns (fun column => xorOn rows (fun row => bits row column)) := by
  induction rows with
  | nil => exact (xorOn_false columns).symm
  | cons row rest ih =>
    change Bool.xor (xorOn columns (bits row)) (xorOn rest (fun i => xorOn columns (bits i))) = _
    rw [ih, ← xorOn_xor]
    rfl

theorem xorOn_append {α : Type u} (left right : List α) (bits : α → Bool) :
    xorOn (left ++ right) bits = Bool.xor (xorOn left bits) (xorOn right bits) := by
  induction left with
  | nil => exact (Bool.false_xor _).symm
  | cons head tail ih =>
    change Bool.xor (bits head) (xorOn (tail ++ right) bits) =
      Bool.xor (Bool.xor (bits head) (xorOn tail bits)) (xorOn right bits)
    rw [ih, Bool.xor_assoc]

private theorem finRange_nodup (count : Nat) : (List.finRange count).Nodup := by
  induction count with
  | zero => exact List.nodup_nil
  | succ count ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro member
      obtain ⟨index, _, equal⟩ := List.mem_map.mp member
      exact Fin.succ_ne_zero index equal
    · exact List.Pairwise.map Fin.succ (fun first second different equal =>
        different (Fin.ext (Nat.succ.inj (congrArg Fin.val equal)))) ih

private theorem xorOn_single {α : Type u} [DecidableEq α] (indices : List α)
    (pivot : α) (bit : Bool) (unique : indices.Nodup) :
    xorOn indices (fun i => if i = pivot then bit else false) =
      if pivot ∈ indices then bit else false := by
  induction indices with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
    change Bool.xor (if head = pivot then bit else false) (xorOn tail (fun i => if i = pivot then bit else false)) =
      if pivot ∈ head :: tail then bit else false
    rw [ih tailUnique]
    by_cases equal : head = pivot
    · subst head
      simp only [if_neg absent, Bool.xor_false, List.mem_cons_self, if_true]
    · simp only [if_neg equal, Bool.false_xor, List.mem_cons, Ne.symm equal, false_or]

/-- A vector supported at one position has parity equal to that bit. -/
theorem xorOn_eq_at_single {n : Nat} (bits : Fin n → Bool) (pivot : Fin n)
    (only : ∀ vertex, vertex ≠ pivot → bits vertex = false) :
    xorOn (List.finRange n) bits = bits pivot := by
  calc
    _ = xorOn (List.finRange n) (fun v => if v = pivot then bits pivot else false) := by
      apply xorOn_congr
      intro vertex _
      by_cases same : vertex = pivot
      · subst vertex
        simp
      · rw [if_neg same, only vertex same]
    _ = _ := by
      rw [xorOn_single _ _ _ (finRange_nodup n), if_pos (List.mem_finRange pivot)]

/-- An even response supported at two distinct positions gives the same
bit to both positions. -/
theorem eq_of_even_pair {n : Nat} (bits : Fin n → Bool) (left right : Fin n) (different : left ≠ right)
    (only : ∀ v, v ≠ left → v ≠ right → bits v = false)
    (even : xorOn (List.finRange n) bits = false) : bits left = bits right := by
  let first (v : Fin n) := if v = left then bits left else false
  let second (v : Fin n) := if v = right then bits right else false
  have partition :
      xorOn (List.finRange n) bits = xorOn (List.finRange n) (fun v => Bool.xor (first v) (second v)) := by
    apply xorOn_congr
    intro vertex _
    by_cases atLeft : vertex = left
    · subst vertex
      simp [first, second, different]
    · by_cases atRight : vertex = right
      · subst vertex
        simp [first, second, atLeft]
      · simp [first, second, atLeft, atRight, only vertex atLeft atRight]
  have firstAt := xorOn_single (List.finRange n) left (bits left) (finRange_nodup n)
  have secondAt := xorOn_single (List.finRange n) right (bits right) (finRange_nodup n)
  change xorOn (List.finRange n) first = _ at firstAt
  change xorOn (List.finRange n) second = _ at secondAt
  rw [partition, xorOn_xor, firstAt, secondAt, if_pos (List.mem_finRange left),
    if_pos (List.mem_finRange right)] at even
  cases hLeft : bits left <;> cases hRight : bits right <;> simp_all

variable {r n : Nat} {Value : Fin r → Type u}

private def replace (draw : (i : Fin r) → Value i) (source : Fin r)
    (value : Value source) : (i : Fin r) → Value i :=
  fun i => if equal : source = i then equal ▸ value else draw i

private theorem replace_same (draw : (i : Fin r) → Value i) (source : Fin r) :
    replace draw source (draw source) = draw := by
  funext i
  by_cases equal : source = i
  · subst i
    simp [replace]
  · simp [replace, equal]

variable (incident : Fin r → Fin n → Bool) (evaluate : ((i : Fin r) → Value i) → Fin n → Bool)

/-- Incidence locality on the given source rectangle. -/
def Local : Prop :=
  ∀ vertex first second, (∀ source, incident source vertex = true → first source = second source) →
    evaluate first vertex = evaluate second vertex

/-- Two distinct sources may both reach one vertex. They cannot both reach
two distinct vertices. -/
def SingleOverlap : Prop :=
  ∀ {first second : Fin r} {left right : Fin n}, first ≠ second →
    incident first left = true → incident first right = true →
    incident second left = true → incident second right = true → left = right

private def flip (draw : (i : Fin r) → Value i) (source : Fin r)
    (old new : Value source) (vertex : Fin n) : Bool :=
  Bool.xor (evaluate (replace draw source old) vertex) (evaluate (replace draw source new) vertex)

private theorem flip_congr (loc : Local incident evaluate) (first second : (i : Fin r) → Value i)
    (source : Fin r) (old new : Value source) (vertex : Fin n)
    (agree : ∀ index, index ≠ source → incident index vertex = true → first index = second index) :
    flip evaluate first source old new vertex = flip evaluate second source old new vertex := by
  have rewritten (value : Value source) :
      evaluate (replace first source value) vertex = evaluate (replace second source value) vertex := by
    apply loc
    intro index reads
    by_cases equal : source = index
    · subst index
      simp [replace]
    · simpa only [replace, dif_neg equal] using agree index (Ne.symm equal) reads
  unfold flip
  rw [rewritten old, rewritten new]

private theorem flip_unread (loc : Local incident evaluate) (draw : (i : Fin r) → Value i)
    (source : Fin r) (old new : Value source) (vertex : Fin n)
    (unread : incident source vertex = false) : flip evaluate draw source old new vertex = false := by
  have same : evaluate (replace draw source old) vertex = evaluate (replace draw source new) vertex := by
    apply loc
    intro index reads
    have different : source ≠ index := by
      intro equal
      subst index
      rw [unread] at reads
      cases reads
    simp only [replace, dif_neg different]
  simp only [flip, same, Bool.xor_self]

private theorem flip_parity (parity : Bool)
    (fixed : ∀ draw, xorOn (List.finRange n) (evaluate draw) = parity)
    (draw : (i : Fin r) → Value i) (source : Fin r) (old new : Value source) :
    xorOn (List.finRange n) (flip evaluate draw source old new) = false := by
  unfold flip
  rw [xorOn_xor, fixed, fixed, Bool.xor_self]

/-- At each vertex, the change from replacing a source value is independent
of the values of the other sources. Compare the two environments through a
draw that takes one environment at sources read by the tested vertex and the
other environment elsewhere. The two flip vectors can then disagree only at
that vertex. Fixed parity excludes even that disagreement. -/
private theorem flip_independent (loc : Local incident evaluate) (overlap : SingleOverlap incident)
    (parity : Bool) (fixed : ∀ draw, xorOn (List.finRange n) (evaluate draw) = parity)
    (first second : (i : Fin r) → Value i) (source : Fin r) (old new : Value source)
    (pivot : Fin n) :
    flip evaluate first source old new pivot = flip evaluate second source old new pivot := by
  cases reads : incident source pivot with
  | false =>
    rw [flip_unread incident evaluate loc first source old new pivot reads,
      flip_unread incident evaluate loc second source old new pivot reads]
  | true =>
    let mixed (i : Fin r) : Value i := if incident i pivot then first i else second i
    have atPivot := flip_congr incident evaluate loc first mixed source old new pivot
      (fun index _ access => by simp [mixed, access])
    have away (vertex : Fin n) (different : vertex ≠ pivot) :
        flip evaluate mixed source old new vertex = flip evaluate second source old new vertex := by
      cases access : incident source vertex with
      | false =>
        rw [flip_unread incident evaluate loc mixed source old new vertex access,
          flip_unread incident evaluate loc second source old new vertex access]
      | true =>
        apply flip_congr incident evaluate loc
        intro index other readAtVertex
        cases readAtPivot : incident index pivot with
        | false => simp [mixed, readAtPivot]
        | true => exact False.elim (different (overlap (Ne.symm other) access reads readAtVertex readAtPivot))
    let lhs := flip evaluate mixed source old new
    let rhs := flip evaluate second source old new
    have cancels : xorOn (List.finRange n) (fun v => Bool.xor (lhs v) (rhs v)) = false := by
      rw [xorOn_xor, flip_parity evaluate parity fixed, flip_parity evaluate parity fixed]
      rfl
    have oneCoordinate :
        xorOn (List.finRange n) (fun v => Bool.xor (lhs v) (rhs v)) = Bool.xor (lhs pivot) (rhs pivot) := by
      calc
        _ = xorOn (List.finRange n) (fun v => if v = pivot then Bool.xor (lhs pivot) (rhs pivot) else false) := by
          apply xorOn_congr
          intro v _
          by_cases equal : v = pivot
          · subst v
            simp
          · simp only [if_neg equal, show lhs v = rhs v from away v equal, Bool.xor_self]
        _ = _ := by
          rw [xorOn_single _ _ _ (finRange_nodup n), if_pos (List.mem_finRange pivot)]
    have same : lhs pivot = rhs pivot := by
      rw [oneCoordinate] at cancels
      cases left : lhs pivot <;> cases right : rhs pivot <;> simp_all
    exact atPivot.trans same

/-- The response specific to one source and vertex is the change obtained
by varying only that source at the reference draw. -/
def response (reference : (i : Fin r) → Value i) (source : Fin r)
    (value : Value source) (vertex : Fin n) : Bool :=
  Bool.xor (evaluate reference vertex) (evaluate (replace reference source value) vertex)

theorem response_unread (loc : Local incident evaluate) (reference : (i : Fin r) → Value i)
    (source : Fin r) (value : Value source) (vertex : Fin n) (unread : incident source vertex = false) :
    response evaluate reference source value vertex = false := by
  simpa only [response, flip, replace_same] using
    flip_unread incident evaluate loc reference source (reference source) value vertex unread

/-- Each source's response vector has even parity, since it is the
difference between two draws in the same fixed-parity rectangle. -/
theorem response_even (parity : Bool)
    (fixed : ∀ draw, xorOn (List.finRange n) (evaluate draw) = parity)
    (reference : (i : Fin r) → Value i) (source : Fin r) (value : Value source) :
    xorOn (List.finRange n) (response evaluate reference source value) = false := by
  have same : response evaluate reference source value = flip evaluate reference source (reference source) value := by
    funext vertex
    unfold response flip
    rw [replace_same]
  rw [same]
  exact flip_parity evaluate parity fixed reference source (reference source) value

/-- Every vertex output is its reference output combined with the separate
source responses. This covers sources of arbitrary finite alphabets and
incidence scopes with single overlaps, in particular the edge blocks of
a simple graph. -/
theorem factor (loc : Local incident evaluate) (overlap : SingleOverlap incident)
    (parity : Bool) (fixed : ∀ draw, xorOn (List.finRange n) (evaluate draw) = parity)
    (reference draw : (i : Fin r) → Value i) (vertex : Fin n) :
    evaluate draw vertex = Bool.xor (evaluate reference vertex)
      (xorOn (List.finRange r) (fun source => response evaluate reference source (draw source) vertex)) := by
  let splice (indices : List (Fin r)) (i : Fin r) : Value i :=
    if i ∈ indices then draw i else reference i
  have step (indices : List (Fin r)) (unique : indices.Nodup) :
      evaluate (splice indices) vertex =
        Bool.xor (evaluate reference vertex)
          (xorOn indices (fun source => response evaluate reference source (draw source) vertex)) := by
    induction indices with
    | nil =>
      have empty : splice [] = reference := by funext i; simp [splice]
      rw [empty]
      exact (Bool.xor_false _).symm
    | cons source rest ih =>
      obtain ⟨absent, tailUnique⟩ := List.nodup_cons.mp unique
      have insert : splice (source :: rest) = replace (splice rest) source (draw source) := by
        funext i
        by_cases equal : source = i
        · subst i
          simp [splice, replace]
        · simp [splice, replace, Ne.symm equal, equal]
      have prior : (splice rest) source = reference source := by simp [splice, absent]
      have changed := flip_independent incident evaluate loc overlap parity fixed (splice rest) reference
        source (reference source) (draw source) vertex
      have usePrior : replace (splice rest) source (reference source) = splice rest := by
        rw [← prior, replace_same]
      unfold flip at changed
      rw [usePrior, replace_same, ← insert] at changed
      change Bool.xor (evaluate (splice rest) vertex) (evaluate (splice (source :: rest)) vertex) =
        response evaluate reference source (draw source) vertex at changed
      have current := ih tailUnique
      change evaluate (splice (source :: rest)) vertex =
        Bool.xor (evaluate reference vertex)
          (Bool.xor (response evaluate reference source (draw source) vertex)
            (xorOn rest (fun i => response evaluate reference i (draw i) vertex)))
      rw [← changed]
      generalize evaluate (splice rest) vertex = old at current ⊢
      generalize evaluate (splice (source :: rest)) vertex = new
      generalize evaluate reference vertex = start at current ⊢
      generalize xorOn rest (fun i => response evaluate reference i (draw i) vertex) = tail at current ⊢
      cases old <;> cases new <;> cases start <;> cases tail <;> first | rfl | cases current
  have complete : splice (List.finRange r) = draw := by
    funext i
    simp only [splice, List.mem_finRange, if_true]
  calc
    evaluate draw vertex = evaluate (splice (List.finRange r)) vertex :=
      congrArg (fun values => evaluate values vertex) complete.symm
    _ = _ := step _ (finRange_nodup r)

end Thesis.Causality.ParitySourceFactorization
