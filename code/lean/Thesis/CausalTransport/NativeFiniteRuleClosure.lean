import Init.Data.List

namespace Thesis.Causality.NativeDemandEncoding.FiniteRuleClosure

/-!
# Witnesses for finite positive rules

A rule supplies a concrete construction from the witnesses for its
premises. Saturation adds only new keys and uses the finite carrier of
keys as its decreasing measure. A finished table is closed under the
supplied rules, even if they contain cycles.
-/

universe u v
variable {Key : Type u} {Witness : Key → Type v} [DecidableEq Key]

inductive Premises (Witness : Key → Type v) : List Key → Type (max u v) where
  | nil : Premises Witness []
  | cons {key keys} : Witness key → Premises Witness keys → Premises Witness (key :: keys)

structure Rule (Witness : Key → Type v) where
  inputs : List Key
  output : Key
  apply : Premises Witness inputs → Witness output

abbrev Table (Witness : Key → Type v) := List (Sigma Witness)

def lookup (key : Key) : Table Witness → Option (Witness key)
  | [] => none
  | entry :: rest => if same : entry.1 = key then some (same ▸ entry.2) else lookup key rest

def present (table : Table Witness) (key : Key) : Bool := (lookup key table).isSome

theorem present_cons {table : Table Witness} (entry : Sigma Witness) (key : Key) :
    present (entry :: table) key = (decide (entry.1 = key) || present table key) := by
  unfold present
  simp only [lookup]
  split
  · next same => simp only [same, decide_true, Option.isSome_some, Bool.true_or]
  · next different => simp only [different, decide_false, Bool.false_or]

def premises? (table : Table Witness) : (keys : List Key) → Option (Premises Witness keys)
  | [] => some .nil
  | key :: keys =>
    (lookup key table).bind fun first => (premises? table keys).map (.cons first)

theorem premises?_present (table : Table Witness) (keys : List Key)
    (known : ∀ key ∈ keys, present table key = true) : (premises? table keys).isSome = true := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have first := known key List.mem_cons_self
    have rest := ih (fun k member => known k (List.mem_cons_of_mem _ member))
    cases head : lookup key table with
    | none => exact False.elim (Bool.noConfusion (show false = true by simpa only [present, head, Option.isSome_none] using first))
    | some witness =>
      cases tail : premises? table keys with
      | none => exact False.elim (Bool.noConfusion (tail ▸ rest))
      | some witnesses => simp only [premises?, head, Option.bind_some, tail, Option.map_some, Option.isSome_some]

def fresh? (table : Table Witness) (rule : Rule Witness) : Option (Witness rule.output) :=
  if present table rule.output then none else (premises? table rule.inputs).map rule.apply

def next? (rules : List (Rule Witness)) (table : Table Witness) : Option (Sigma Witness) :=
  rules.findSome? (fun rule => (fresh? table rule).map fun witness => ⟨rule.output, witness⟩)

theorem next?_info {rules : List (Rule Witness)} {table : Table Witness} {entry : Sigma Witness}
    (found : next? rules table = some entry) :
    (∃ rule ∈ rules, rule.output = entry.1) ∧ present table entry.1 = false := by
  obtain ⟨rule, member, selected⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨witness, fresh, same⟩ := Option.map_eq_some_iff.mp selected
  cases same
  refine ⟨⟨rule, member, rfl⟩, ?_⟩
  unfold fresh? at fresh
  split at fresh
  · cases fresh
  · next absent =>
    cases seen : present table rule.output
    · rfl
    · exact False.elim (absent seen)

def Closed (rules : List (Rule Witness)) (table : Table Witness) : Prop :=
  ∀ rule ∈ rules, (∀ key ∈ rule.inputs, present table key = true) → present table rule.output = true

theorem closed_of_no_next {rules : List (Rule Witness)} {table : Table Witness}
    (finished : next? rules table = none) : Closed rules table := by
  intro rule member known
  cases seen : present table rule.output with
  | true => rfl
  | false =>
    have missing := List.findSome?_eq_none_iff.mp finished rule member
    have inputs := premises?_present table rule.inputs known
    cases checked : premises? table rule.inputs with
    | none => exact False.elim (Bool.noConfusion (show false = true by rw [checked] at inputs; exact inputs))
    | some witnesses =>
      simp only [fresh?, seen, Bool.false_eq_true, if_false, checked, Option.map_some, reduceCtorEq] at missing

omit [DecidableEq Key] in
private theorem filter_length_decreases {entries : List Key} {p q : Key → Bool}
    (subset : ∀ key, q key = true → p key = true)
    (removed : ∃ key ∈ entries, p key = true ∧ q key = false) :
    (entries.filter q).length < (entries.filter p).length := by
  have sublist (items : List Key) : List.Sublist (items.filter q) (items.filter p) := by
    induction items with
    | nil => exact .slnil
    | cons key rest ih =>
      cases hp : p key <;> cases hq : q key
      · simpa only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false] using ih
      · exact False.elim (Bool.noConfusion (hp.symm.trans (subset key hq)))
      · simpa only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false, if_true] using ih.cons key
      · simpa only [List.filter_cons, hp, hq, if_true] using ih.cons_cons key
  have order := sublist entries
  apply Nat.lt_of_le_of_ne order.length_le
  intro same
  have equal := order.eq_of_length same
  obtain ⟨key, member, yes, no⟩ := removed
  have found : key ∈ entries.filter q := equal ▸ List.mem_filter.mpr ⟨member, yes⟩
  exact Bool.noConfusion (no.symm.trans (List.mem_filter.mp found).2)

private def missing (carrier : List Key) (table : Table Witness) : Nat :=
  (carrier.filter (fun key => !present table key)).length

private theorem missing_decreases {carrier : List Key} {table : Table Witness} (entry : Sigma Witness)
    (listed : entry.1 ∈ carrier) (fresh : present table entry.1 = false) :
    missing carrier (entry :: table) < missing carrier table := by
  apply filter_length_decreases
  · intro key new
    rw [present_cons, Bool.not_eq_true', Bool.or_eq_false_iff] at new
    rw [Bool.not_eq_true']
    exact new.2
  · refine ⟨entry.1, listed, ?_, ?_⟩
    · simp only [fresh, Bool.not_false]
    · simp only [present_cons, decide_true, Bool.true_or, Bool.not_true]

/-- Adds one certified fact at a time until none of the rules can add a
fresh fact. The supplied carrier need only cover rule outputs. -/
def saturate (carrier : List Key) (rules : List (Rule Witness))
    (covered : ∀ rule ∈ rules, rule.output ∈ carrier) (table : Table Witness) :
    {result : Table Witness // Closed rules result} :=
  match found : next? rules table with
  | none => ⟨table, closed_of_no_next found⟩
  | some entry => saturate carrier rules covered (entry :: table)
termination_by missing carrier table
decreasing_by
  obtain ⟨⟨rule, member, same⟩, fresh⟩ := next?_info found
  exact missing_decreases entry (same ▸ covered rule member) fresh

end Thesis.Causality.NativeDemandEncoding.FiniteRuleClosure
