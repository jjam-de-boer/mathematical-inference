import Thesis.Probability.Distros.Reweight

namespace Thesis.Probability.Distros.PrefixPriorCode

/-!
# Finite prefix codes with semantic mass

A branch consumes one fair bit. A leaf decodes to a meaning and stops;
a rejected branch contributes no codewords. Distinct leaf paths are
prefix-free. Several leaves may denote the same meaning, in which
case they all contribute to its semantic mass. The construction also
makes rejected mass explicit before normalization.
-/

inductive Tree (A : Type u) where
  | reject
  | leaf (value : A)
  | fork (zero one : Tree A)

namespace Tree

variable {A : Type u}

/-- Read one prefix and retain the unused suffix, even at depth zero. -/
def read : Tree A → List Bool → Option (A × List Bool)
  | .reject, _ => none
  | .leaf value, input => some (value, input)
  | .fork _ _, [] => none
  | .fork zero _, false :: input => read zero input
  | .fork _ one, true :: input => read one input

/-- Only complete descriptions are admitted as catalogue codes. -/
def decode (code : Tree A) (input : List Bool) : Option A :=
  match code.read input with
  | some (value, []) => some value
  | _ => none

def words : Tree A → List (List Bool × A)
  | .reject => []
  | .leaf value => [([], value)]
  | .fork zero one => (zero.words.map fun (path, value) => (false :: path, value)) ++
      (one.words.map fun (path, value) => (true :: path, value))

/-- Prefix completeness holds with an arbitrary untouched suffix. -/
theorem read_of_word (code : Tree A) {word : List Bool} {value : A}
    (listed : (word, value) ∈ code.words) (suffix : List Bool) :
    code.read (word ++ suffix) = some (value, suffix) := by
  induction code generalizing word with
  | reject => cases listed
  | leaf a =>
      have same := List.mem_singleton.mp listed
      cases same
      rfl
  | fork zero one left right =>
      change (word, value) ∈ _ ++ _ at listed
      rcases List.mem_append.mp listed with zeroList | oneList
      · obtain ⟨entry, present, same⟩ := List.mem_map.mp zeroList
        rcases entry with ⟨path, out⟩
        cases same
        exact left present
      · obtain ⟨entry, present, same⟩ := List.mem_map.mp oneList
        rcases entry with ⟨path, out⟩
        cases same
        exact right present

/-- A successful prefix is one of the catalogued leaf paths. -/
theorem word_of_read (code : Tree A) {input suffix : List Bool} {value : A}
    (found : code.read input = some (value, suffix)) :
    ∃ word, (word, value) ∈ code.words ∧ input = word ++ suffix := by
  induction code generalizing input with
  | reject => cases found
  | leaf result =>
      obtain ⟨rfl, rfl⟩ : result = value ∧ input = suffix := Prod.mk.inj (Option.some.inj found)
      exact ⟨[], List.mem_cons_self .., rfl⟩
  | fork zero one left right =>
      cases input with
      | nil => cases found
      | cons bit rest =>
          cases bit
          · obtain ⟨word, listed, rfl⟩ := left found
            exact ⟨false :: word, List.mem_append_left _ (List.mem_map_of_mem listed), rfl⟩
          · obtain ⟨word, listed, rfl⟩ := right found
            exact ⟨true :: word, List.mem_append_right _ (List.mem_map_of_mem listed), rfl⟩

theorem decode_iff (code : Tree A) (word : List Bool) (value : A) :
    code.decode word = some value ↔ (word, value) ∈ code.words := by
  constructor
  · intro decoded
    cases parsed : code.read word with
    | none => simp [decode, parsed] at decoded
    | some result =>
        rcases result with ⟨out, suffix⟩
        cases suffix with
        | cons first tail => simp [decode, parsed] at decoded
        | nil =>
            simp only [decode, parsed, Option.some.injEq] at decoded
            subst out
            obtain ⟨path, listed, same⟩ := code.word_of_read parsed
            rw [List.append_nil] at same
            cases same
            exact listed
  · intro listed
    have read := code.read_of_word listed []
    rw [List.append_nil] at read
    simp [decode, read]

/-- Distinct leaf paths cannot be prefixes of one another. -/
theorem prefix_free (code : Tree A) {short long : List Bool} {a b : A}
    (left : (short, a) ∈ code.words) (right : (long, b) ∈ code.words)
    (tail : List Bool) (prefixEq : short ++ tail = long) : tail = [] := by
  have reached := code.read_of_word left tail
  have complete := code.read_of_word right []
  rw [prefixEq] at reached
  rw [List.append_nil, reached] at complete
  exact congrArg Prod.snd (Option.some.inj complete)

def bitMass (depth : Nat) : QProb := ⟨1, 2 ^ depth, Nat.pow_pos (by decide)⟩

/-- Mass of a semantic event before conditioning on an admitted code.
The depth argument tracks the fixed prefix already read. -/
def massAt (depth : Nat) (event : Event A) : Tree A → QProb
  | .reject => QProb.zero
  | .leaf value => if event value then bitMass depth else QProb.zero
  | .fork zero one => QProb.add (massAt (depth + 1) event zero) (massAt (depth + 1) event one)

def mass (code : Tree A) (event : Event A) : QProb := massAt 0 event code

/-- Each admitted leaf path contributes exactly its fair-bit mass to its
decoded event. Duplicate meanings add even when their lengths differ. -/
theorem massAt_eq_leaf_sum (depth : Nat) (event : Event A) (code : Tree A) :
    QProb.Equiv (massAt depth event code)
      (QProb.listSum (code.words.map fun entry =>
        if event entry.2 then bitMass (depth + entry.1.length) else QProb.zero)) := by
  induction code generalizing depth with
  | reject => exact QProb.equiv_refl _
  | leaf value =>
      simp only [massAt, words, List.map_cons, List.map_nil, QProb.listSum, List.length_nil, Nat.add_zero]
      exact QProb.equiv_symm (QProb.add_zero _)
  | fork zero one left right =>
      let branchTerm := fun entry : List Bool × A =>
        if event entry.2 then bitMass (depth + 1 + entry.1.length) else QProb.zero
      let parentTerm := fun entry : List Bool × A =>
        if event entry.2 then bitMass (depth + (entry.1.length + 1)) else QProb.zero
      have regroup : branchTerm = parentTerm := by
        funext entry
        have offset : depth + 1 + entry.1.length = depth + (entry.1.length + 1) := by omega
        simp only [branchTerm, parentTerm, offset]
      simp only [massAt, words, List.map_append, List.map_map, Function.comp_def, List.length_cons]
      change QProb.Equiv _ (QProb.listSum ((zero.words.map parentTerm) ++ (one.words.map parentTerm)))
      rw [← regroup]
      exact QProb.equiv_trans (QProb.add_congr (left (depth + 1)) (right (depth + 1)))
        (QProb.equiv_symm (QProb.listSum_append _ _))

/-- Replace a selected leaf by two same-meaning extensions. A missing
path leaves the tree unchanged. -/
def splitLeaf : Tree A → List Bool → Tree A
  | .leaf a, [] => .fork (.leaf a) (.leaf a)
  | .fork zero one, false :: tail => .fork (zero.splitLeaf tail) one
  | .fork zero one, true :: tail => .fork zero (one.splitLeaf tail)
  | code, _ => code

private theorem bitMass_double (depth : Nat) :
    QProb.Equiv (QProb.add (bitMass (depth + 1)) (bitMass (depth + 1))) (bitMass depth) := by
  simp only [QProb.add, QProb.Equiv, bitMass, Nat.pow_succ, Nat.one_mul]
  rw [← Nat.two_mul]
  ac_rfl

/-- Replacing one codeword by its two extensions changes neither the
semantic mass of any event nor the total mass of admitted descriptions. -/
theorem massAt_splitLeaf (depth : Nat) (event : Event A) (code : Tree A) (word : List Bool) :
    QProb.Equiv (massAt depth event (code.splitLeaf word)) (massAt depth event code) := by
  induction code generalizing depth word with
  | reject => cases word <;> exact QProb.equiv_refl _
  | leaf value =>
      cases word with
      | cons bit rest => exact QProb.equiv_refl _
      | nil =>
          simp only [splitLeaf, massAt]
          cases selected : event value
          · simpa only [selected, Bool.false_eq_true, if_false] using QProb.add_zero QProb.zero
          · simpa only [selected, if_true] using bitMass_double depth
  | fork zero one left right =>
      cases word with
      | nil => exact QProb.equiv_refl _
      | cons bit tail =>
          cases bit
          · exact QProb.add_congr (left (depth + 1) tail) (QProb.equiv_refl _)
          · exact QProb.add_congr (QProb.equiv_refl _) (right (depth + 1) tail)

/-- Event probabilities after restricting to the admitted language.
A language of zero mass does not have a prior. -/
def priorEvent (code : Tree A) (event : Event A) (admitted : 0 < (code.mass topEvent).num) : QProb :=
  QProb.div (code.mass event) (code.mass topEvent) admitted

theorem priorEvent_splitLeaf (code : Tree A) (word : List Bool) (event : Event A)
    (admitted : 0 < (code.mass topEvent).num) :
    QProb.Equiv ((code.splitLeaf word).priorEvent event
      ((QProb.equiv_num_pos_iff (massAt_splitLeaf 0 topEvent code word)).mpr admitted))
      (code.priorEvent event admitted) :=
  QProb.div_congr (massAt_splitLeaf 0 event code word) (massAt_splitLeaf 0 topEvent code word) _ _

/-- Maximum path length. The prior can count compressed leaves at this
common depth, without enumerating every completion of the bit tape. -/
def depth : Tree A → Nat
  | .reject | .leaf _ => 0
  | .fork zero one => max zero.depth one.depth + 1

theorem word_length_le_depth (code : Tree A) {word : List Bool} {value : A}
    (listed : (word, value) ∈ code.words) : word.length ≤ code.depth := by
  induction code generalizing word with
  | reject => cases listed
  | leaf a =>
      have same := List.mem_singleton.mp listed
      cases same
      exact Nat.le_refl _
  | fork zero one left right =>
      change (word, value) ∈ _ ++ _ at listed
      rcases List.mem_append.mp listed with zeroList | oneList
      · obtain ⟨entry, present, same⟩ := List.mem_map.mp zeroList
        rcases entry with ⟨path, out⟩
        cases same
        exact Nat.succ_le_succ (Nat.le_trans (left present) (Nat.le_max_left _ _))
      · obtain ⟨entry, present, same⟩ := List.mem_map.mp oneList
        rcases entry with ⟨path, out⟩
        cases same
        exact Nat.succ_le_succ (Nat.le_trans (right present) (Nat.le_max_right _ _))

/-- A short path occupies exactly as many complete tapes as there are
unread suffixes. Store that count directly as an integer weight. -/
def ticketAtoms (code : Tree A) : List (A × Nat) :=
  code.words.map fun (word, value) => (value, 2 ^ (code.depth - word.length))

private theorem event_count (entries : List (A × Nat)) (event : Event A) :
    (entries.map (fun entry => if event entry.1 then entry.2 else 0)).sum =
      FiniteProbRecord.eventMass entries event := by
  induction entries with
  | nil => rfl
  | cons first tail ih =>
      cases selected : event first.1 <;> simp [FiniteProbRecord.eventMass, selected, ih]

theorem mass_ticket_count (code : Tree A) (event : Event A) :
    QProb.Equiv (code.mass event)
      ⟨FiniteProbRecord.eventMass code.ticketAtoms event, 2 ^ code.depth, Nat.pow_pos (by decide)⟩ := by
  let tapeCount := 2 ^ code.depth
  let positive : 0 < tapeCount := Nat.pow_pos (by decide)
  have terms := qprob_listSum_map_congr_on_mem code.words
    (fun entry => if event entry.2 then bitMass (0 + entry.1.length) else QProb.zero)
    (fun entry => (⟨if event entry.2 then 2 ^ (code.depth - entry.1.length) else 0, tapeCount, positive⟩ : QProb))
    (fun entry listed => by
      cases selected : event entry.2
      · simp only [selected, Bool.false_eq_true, if_false, QProb.Equiv, QProb.zero, Nat.zero_mul]
      · simp only [selected, if_true, bitMass, Nat.zero_add, QProb.Equiv, Nat.one_mul]
        rw [← Nat.pow_add, Nat.sub_add_cancel (code.word_length_le_depth listed)])
  have counts := QProb.listSum_mk_same_den tapeCount positive
    (code.ticketAtoms.map fun entry => if event entry.1 then entry.2 else 0)
  rw [event_count] at counts
  simp only [ticketAtoms, List.map_map, Function.comp_def] at counts
  exact QProb.equiv_trans (massAt_eq_leaf_sum 0 event code) (QProb.equiv_trans terms counts)

private theorem ticket_positive (code : Tree A) (admitted : 0 < (code.mass topEvent).num) :
    0 < FiniteProbRecord.totalMass code.ticketAtoms := by
  have count := (QProb.equiv_num_pos_iff (code.mass_ticket_count topEvent)).mp admitted
  simpa only [FiniteProbRecord.eventMass_top] using count

/-- Produce an actual probability record using the same semantic weights.
The guarantee is a statement about every event, including zero events. -/
def prior (code : Tree A) (admitted : 0 < (code.mass topEvent).num) : Distro A :=
  ofWeightedAtoms code.ticketAtoms (code.ticket_positive admitted)

theorem prior_law (code : Tree A) (event : Event A) (admitted : 0 < (code.mass topEvent).num) :
    QProb.Equiv ((code.prior admitted).record.probVal event) (code.priorEvent event admitted) := by
  have total := code.mass_ticket_count topEvent
  rw [FiniteProbRecord.eventMass_top] at total
  let count := FiniteProbRecord.totalMass code.ticketAtoms
  let totalRatio : QProb := ⟨count, 2 ^ code.depth, Nat.pow_pos (by decide)⟩
  let eventRatio : QProb :=
    ⟨FiniteProbRecord.eventMass code.ticketAtoms event, 2 ^ code.depth, Nat.pow_pos (by decide)⟩
  have divided := QProb.div_congr (QProb.equiv_symm (code.mass_ticket_count event))
    (QProb.equiv_symm total) (code.ticket_positive admitted) admitted
  refine QProb.equiv_trans ?_ divided
  change QProb.Equiv ((code.prior admitted).record.probVal event)
    (QProb.div eventRatio totalRatio (code.ticket_positive admitted))
  simp only [prior, ofWeightedAtoms, QProb.Equiv, QProb.div, eventRatio, totalRatio, count, FiniteProbRecord.probVal]
  ac_rfl

theorem prior_splitLeaf (code : Tree A) (word : List Bool) (admitted : 0 < (code.mass topEvent).num) :
    ((code.splitLeaf word).prior ((QProb.equiv_num_pos_iff (massAt_splitLeaf 0 topEvent code word)).mpr admitted)).SameLaw
      (code.prior admitted) := by
  intro event
  exact QProb.equiv_trans ((code.splitLeaf word).prior_law event _)
    (QProb.equiv_trans (code.priorEvent_splitLeaf word event admitted) (QProb.equiv_symm (code.prior_law event admitted)))

/-- Quotient decoded descriptions by the declared semantic readout.
Several descriptions in one class contribute to the same event. -/
def semanticPrior (code : Tree A) (meaning : A → B) (admitted : 0 < (code.mass topEvent).num) : Distro B :=
  (code.prior admitted).map meaning

theorem semanticPrior_law (code : Tree A) (meaning : A → B) (event : Event B)
    (admitted : 0 < (code.mass topEvent).num) :
    QProb.Equiv ((code.semanticPrior meaning admitted).record.probVal event)
      (code.priorEvent (fun value => event (meaning value)) admitted) :=
  QProb.equiv_trans ((code.prior admitted).map_probVal meaning event) (code.prior_law _ admitted)

/-- The shortest-description convention counts only one path per
meaning. Its raw mass generally differs from the semantic mass above. -/
def shortestMass [DecidableEq A] (code : Tree A) (meaning : A) : QProb :=
  match (code.words.filterMap fun entry => if entry.2 = meaning then some entry.1.length else none).min? with
  | none => QProb.zero
  | some width => bitMass width

end Tree
end Thesis.Probability.Distros.PrefixPriorCode
