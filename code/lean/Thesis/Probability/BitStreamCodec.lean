import Thesis.Probability.FiniteBinaryEncoding

namespace Thesis.Probability.BitStream

/-!
# Executable readers for the finite binary encodings

A reader works on a suffix of the actual input list. Its result retains the
suffix even on failure, so sequencing can account for the reads that took
place before a rejection. The counter is accumulated by the same recursion
that performs the reads. A cell inspection, Boolean branch, and construction
of a fixed-size record are the structural operations at this layer. Numeric
and variable-size operations have their own bounds at their call sites.

Prefix soundness and prefix completeness are separate properties. Together
they characterize complete decoding exactly, including rejection of trailing
bits, without a second pass through the encoder to validate the input.
-/

abbrev Bits := List Bool

structure ReadResult (α : Type) (input : Bits) where
  value : Option α
  rest : Bits
  visits : Nat
  shorter : rest.length ≤ input.length

abbrev Reader (α : Type) := (input : Bits) → ReadResult α input

def ReadResult.parsed (result : ReadResult α input) : Option (α × Bits) :=
  result.value.map fun value => (value, result.rest)

theorem ReadResult.parsed_iff (result : ReadResult α input) {value : α} {rest : Bits} :
    result.parsed = some (value, rest) ↔ result.value = some value ∧ result.rest = rest := by
  cases result with
  | mk value rest visits shorter => cases value <;> simp [ReadResult.parsed]

def Reader.pure (a : α) : Reader α := fun input => ⟨some a, input, 1, Nat.le_refl _⟩

theorem Reader.pure_parsed (a : α) (input : Bits) : (pure a input).parsed = some (a, input) := rfl

def Reader.bit : Reader Bool
  | [] => ⟨none, [], 1, Nat.le_refl _⟩
  | b :: rest => ⟨some b, rest, 1, Nat.le_succ _⟩

/-- Composition uses the remainder of the first reader. Its cost includes
the branch on success and the assembly of the resulting record. -/
def Reader.bind (first : Reader α) (next : α → Reader β) : Reader β := fun input =>
  let initial := first input
  match initial.value with
  | none => ⟨none, initial.rest, initial.visits + 2, initial.shorter⟩
  | some a =>
    let final := next a initial.rest
    ⟨final.value, final.rest, initial.visits + final.visits + 2,
      Nat.le_trans final.shorter initial.shorter⟩

theorem Reader.bind_parsed (first : Reader α) (next : α → Reader β) (input : Bits) :
    (first.bind next input).parsed = ((first input).parsed.bind fun (a, rest) => (next a rest).parsed) := by
  cases found : (first input).value <;> simp [bind, ReadResult.parsed, found]

def ReadResult.complete (result : ReadResult α input) : Option α :=
  match result.rest with
  | [] => result.value
  | _ :: _ => none

def Reader.complete (reader : Reader α) (input : Bits) : Option α := (reader input).complete

theorem Reader.complete_some (reader : Reader α) (input : Bits) (value : α) :
    reader.complete input = some value ↔ (reader input).parsed = some (value, []) := by
  rw [ReadResult.parsed_iff]
  unfold complete ReadResult.complete
  cases (reader input).rest <;> simp

/-- `Pays rate reserve` limits both rejection and success. The measured
visits are bounded by the reserve and a charge for input cells consumed by
this particular execution. An untouched suffix is available to the next
reader without a second charge. -/
def Reader.Pays (reader : Reader α) (rate reserve : Nat) : Prop :=
  ∀ input, (reader input).visits ≤ reserve + rate * (input.length - (reader input).rest.length)

theorem Reader.pure_pays (a : α) (rate : Nat) : (pure a).Pays rate 1 := by
  intro input
  simp [pure]

theorem Reader.bit_pays : bit.Pays 1 1 := by
  intro input
  cases input <;> simp [bit]

theorem Reader.bind_pays_when (first : Reader α) (next : α → Reader β) (rate firstReserve nextReserve : Nat)
    (firstPays : first.Pays rate firstReserve)
    (nextPays : ∀ input a, (first input).value = some a →
      (next a (first input).rest).visits ≤ nextReserve + rate *
        ((first input).rest.length - (next a (first input).rest).rest.length)) :
    (first.bind next).Pays rate (firstReserve + nextReserve + 2) := by
  intro input
  let initial := first input
  have initialCost := firstPays input
  have initialShort := initial.shorter
  change initial.visits ≤ firstReserve + rate * (input.length - initial.rest.length) at initialCost
  unfold bind
  cases found : initial.value with
  | none =>
    have same : (first input).value = none := found
    simp only [same]
    change initial.visits + 2 ≤ _ + rate * (input.length - initial.rest.length)
    omega
  | some a =>
    let final := next a initial.rest
    have finalCost := nextPays input a found
    change final.visits ≤ nextReserve + rate * (initial.rest.length - final.rest.length) at finalCost
    have finalShort := final.shorter
    have same : (first input).value = some a := found
    simp only [same]
    change initial.visits + final.visits + 2 ≤ _ + rate * (input.length - final.rest.length)
    have spent : input.length - final.rest.length =
        (input.length - initial.rest.length) + (initial.rest.length - final.rest.length) := by omega
    rw [spent, Nat.mul_add]
    omega

theorem Reader.bind_pays (first : Reader α) (next : α → Reader β) (rate firstReserve nextReserve : Nat)
    (firstPays : first.Pays rate firstReserve) (nextPays : ∀ a, (next a).Pays rate nextReserve) :
    (first.bind next).Pays rate (firstReserve + nextReserve + 2) :=
  first.bind_pays_when next rate firstReserve nextReserve firstPays (fun input a _ => nextPays a (first input).rest)

theorem Reader.Pays.raise {reader : Reader α} {rate reserve newRate newReserve : Nat}
    (given : reader.Pays rate reserve) (increaseRate : rate ≤ newRate) (increaseReserve : reserve ≤ newReserve) :
    reader.Pays newRate newReserve := fun input =>
  Nat.le_trans (given input) (Nat.add_le_add increaseReserve (Nat.mul_le_mul_right _ increaseRate))

/-- Pay for preparatory work that is performed even if the next field
is truncated. It leaves the parsed value and suffix intact. -/
def Reader.prepare (reader : Reader α) (work : Nat) : Reader α := fun input =>
  let result := reader input
  { result with visits := result.visits + work }

theorem Reader.prepare_parsed (reader : Reader α) (work : Nat) (input : Bits) :
    (reader.prepare work input).parsed = (reader input).parsed := rfl

theorem Reader.prepare_pays (reader : Reader α) (work : Nat) (paid : reader.Pays rate reserve) :
    (reader.prepare work).Pays rate (reserve + work) := by
  intro input
  have bound := paid input
  change (reader input).visits + work ≤ reserve + work + rate * (input.length - (reader input).rest.length)
  omega

/-- The tag `false` ends a list. A `true` tag is followed by one item, then
the remaining list. Recursion decreases on consumption of the tag even
when the item reader succeeds without advancing. -/
def Reader.sequence (item : Reader α) : Reader (List α)
  | [] => ⟨none, [], 1, Nat.le_refl _⟩
  | false :: rest => ⟨some [], rest, 1, Nat.le_succ _⟩
  | true :: rest =>
    let first := item rest
    match first.value with
    | none => ⟨none, first.rest, first.visits + 2, Nat.le_trans first.shorter (Nat.le_succ _)⟩
    | some a =>
      let following := sequence item first.rest
      ⟨following.value.map (a :: ·), following.rest, first.visits + following.visits + 3,
        Nat.le_trans following.shorter (Nat.le_trans first.shorter (Nat.le_succ _))⟩
termination_by bits => bits.length
decreasing_by exact Nat.lt_succ_of_le first.shorter

theorem Reader.sequence_empty (item : Reader α) (rest : Bits) :
    (item.sequence (false :: rest)).parsed = some ([], rest) := by
  rw [sequence]
  rfl

theorem Reader.sequence_cons (item : Reader α) (input : Bits) :
    (item.sequence (true :: input)).parsed = ((item input).parsed.bind fun (head, rest) =>
      ((item.sequence rest).parsed.map fun (tail, leftover) => (head :: tail, leftover))) := by
  rw [sequence]
  cases seen : (item input).value <;> simp only [ReadResult.parsed, seen, Option.map_none, Option.bind_none,
    Option.map_some, Option.bind_some]
  case some head => cases (item.sequence (item input).rest).value <;> rfl

theorem Reader.sequence_pays (item : Reader α) (rate reserve : Nat) (paid : item.Pays rate reserve) :
    item.sequence.Pays (rate + reserve + 3) 1 := by
  intro input
  induction input using WellFounded.induction (measure (fun bits : Bits => bits.length)).wf with
  | h input ih =>
    cases input with
    | nil => rw [sequence]; simp
    | cons tag rest =>
      cases tag
      · rw [sequence]
        simp
      · let first := item rest
        have firstShort := first.shorter
        have firstCost := paid rest
        change first.visits ≤ reserve + rate * (rest.length - first.rest.length) at firstCost
        have followingCost := ih first.rest (Nat.lt_succ_of_le firstShort)
        rw [sequence]
        cases found : first.value with
        | none =>
          change first.visits + 2 ≤ _ + _ * (rest.length + 1 - first.rest.length)
          have consumed : rest.length + 1 - first.rest.length = (rest.length - first.rest.length) + 1 := by omega
          rw [consumed, Nat.mul_add, Nat.mul_one]
          have part := Nat.mul_le_mul_right (rest.length - first.rest.length) (show rate ≤ rate + reserve + 3 by omega)
          omega
        | some head =>
          let following := item.sequence first.rest
          change first.visits + following.visits + 3 ≤ 1 + _ * (rest.length + 1 - following.rest.length)
          change following.visits ≤ 1 + (rate + reserve + 3) * (first.rest.length - following.rest.length) at followingCost
          have nextShort := following.shorter
          have consumed : rest.length + 1 - following.rest.length =
              (rest.length - first.rest.length) + (first.rest.length - following.rest.length) + 1 := by omega
          rw [consumed, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          have part := Nat.mul_le_mul_right (rest.length - first.rest.length) (show rate ≤ rate + reserve + 3 by omega)
          exact by omega

/-- A prefix codec can be used inside a larger stream. Both directions
state an exact split, so an encoder nested in a list or record agrees with
the corresponding decoder independently of the following fields. -/
structure Codec (α : Type) where
  encode : α → Bits
  read : Reader α
  accepts : ∀ a rest, (read (encode a ++ rest)).parsed = some (a, rest)
  consumed : ∀ {input a rest}, (read input).parsed = some (a, rest) → input = encode a ++ rest

def Codec.decode (codec : Codec α) : Bits → Option α := codec.read.complete

theorem Codec.decode_iff (codec : Codec α) (input : Bits) (a : α) :
    codec.decode input = some a ↔ input = codec.encode a := by
  rw [Codec.decode, Reader.complete_some]
  constructor
  · intro accepted
    simpa using codec.consumed accepted
  · intro same
    subst input
    have accepted := codec.accepts a []
    rw [List.append_nil] at accepted
    exact accepted

def Codec.bit : Codec Bool where
  encode b := [b]
  read := Reader.bit
  accepts := by intros; rfl
  consumed := by
    intro input a rest accepted
    cases input with
    | nil => cases accepted
    | cons head tail =>
      simp [Reader.bit, ReadResult.parsed] at accepted
      rw [accepted.1, accepted.2]
      rfl

/-- A field with a fixed representation validates every bit of its padding. -/
def Reader.expect (pattern : Bits) : Reader Unit :=
  match pattern with
  | [] => pure ()
  | head :: tail => fun input =>
    match input with
    | [] => ⟨none, [], 1, Nat.le_refl _⟩
    | actual :: rest =>
      if actual = head then
        let r := expect tail rest
        ⟨r.value, r.rest, r.visits + 2, Nat.le_trans r.shorter (Nat.le_succ _)⟩
      else ⟨none, rest, 2, Nat.le_succ _⟩

theorem Reader.expect_pays (pattern : Bits) : (expect pattern).Pays 2 1 := by
  induction pattern with
  | nil => exact pure_pays _ _
  | cons head tail ih =>
    intro input
    cases input with
    | nil => simp [expect]
    | cons read rest =>
      by_cases eq : read = head
      · simp only [expect, if_pos eq, List.length_cons]
        have shorter := (expect tail rest).shorter
        have spent := ih rest
        omega
      · simp [expect, eq]

def Codec.fixed (pattern : Bits) : Codec Unit where
  encode _ := pattern
  read := Reader.expect pattern
  accepts := by
    intro a rest
    cases a
    induction pattern with
    | nil => rfl
    | cons head tail ih =>
      simpa only [Reader.expect, List.cons_append, if_pos rfl, ReadResult.parsed] using ih
  consumed := by
    intro input a rest accepted
    cases a
    induction pattern generalizing input with
    | nil =>
      have eq := (ReadResult.parsed_iff _).mp accepted
      exact eq.2
    | cons head tail ih =>
      cases input with
      | nil => cases accepted
      | cons actual input =>
        by_cases eq : actual = head
        · have step : (Reader.expect tail input).parsed = some ((), rest) := by
            simpa only [Reader.expect, if_pos eq, ReadResult.parsed] using accepted
          rw [eq, ih step]
          rfl
        · simp [Reader.expect, eq, ReadResult.parsed] at accepted

/-- A run of zero padding can be checked without allocating a pattern.
The reader stops at the first one or the first missing bit. -/
def Reader.zeros : Nat → Reader Unit
  | 0 => pure ()
  | width + 1 => fun input =>
    match input with
    | [] => ⟨none, [], 1, Nat.le_refl _⟩
    | false :: tail =>
      let read := zeros width tail
      ⟨read.value, read.rest, read.visits + 2, Nat.le_trans read.shorter (Nat.le_succ _)⟩
    | true :: tail => ⟨none, tail, 2, Nat.le_succ _⟩

theorem Reader.zeros_eq_expect (width : Nat) (input : Bits) :
    zeros width input = expect (List.replicate width false) input := by
  induction width generalizing input with
  | zero => rfl
  | succ width ih =>
    cases input with
    | nil => rfl
    | cons flag tail => cases flag <;> simp only [zeros, List.replicate_succ, expect, if_true,
        Bool.true_eq_false, if_false, ih]

theorem Reader.zeros_pays (width : Nat) : (zeros width).Pays 2 1 := by
  intro input
  rw [zeros_eq_expect]
  exact expect_pays _ input

def Codec.fixedZero (width : Nat) : Codec Unit where
  encode _ := List.replicate width false
  read := Reader.zeros width
  accepts := by
    intro value rest
    rw [Reader.zeros_eq_expect]
    exact (Codec.fixed _).accepts value rest
  consumed := by
    intro input value rest found
    rw [Reader.zeros_eq_expect] at found
    exact (Codec.fixed _).consumed found

def Codec.product (first : Codec α) (second : Codec β) : Codec (α × β) where
  encode pair := first.encode pair.1 ++ second.encode pair.2
  read := first.read.bind fun a => second.read.bind fun b => Reader.pure (a, b)
  accepts := by
    rintro ⟨a, b⟩ rest
    rw [List.append_assoc, Reader.bind_parsed, first.accepts, Option.bind_some]
    change (second.read.bind (fun b => Reader.pure (a, b)) (second.encode b ++ rest)).parsed = _
    rw [Reader.bind_parsed, second.accepts, Option.bind_some]
    rfl
  consumed := by
    intro input pair rest accepted
    simp only [Reader.bind_parsed] at accepted
    cases h₁ : (first.read input).parsed with
    | none => simp [h₁] at accepted
    | some firstRead =>
      obtain ⟨a, next⟩ := firstRead
      cases h₂ : (second.read next).parsed with
      | none => simp [h₁, h₂] at accepted
      | some secondRead =>
        obtain ⟨b, final⟩ := secondRead
        rw [h₁, Option.bind_some] at accepted
        change ((second.read next).parsed.bind fun (value, tail) =>
          (Reader.pure (a, value) tail).parsed) = _ at accepted
        rw [h₂, Option.bind_some] at accepted
        change some ((a, b), final) = _ at accepted
        cases accepted
        rw [first.consumed h₁, second.consumed h₂, List.append_assoc]

def Codec.sequence (item : Codec α) : Codec (List α) where
  encode := FiniteBinaryEncoding.sequence item.encode
  read := item.read.sequence
  accepts := by
    intro terms rest
    induction terms with
    | nil => exact Reader.sequence_empty _ _
    | cons itemValue tail ih =>
      change (item.read.sequence
        (true :: ((item.encode itemValue ++ FiniteBinaryEncoding.sequence item.encode tail) ++ rest))).parsed = _
      rw [List.append_assoc, Reader.sequence_cons, item.accepts, Option.bind_some]
      change _ = some (itemValue :: tail, rest)
      simp only [ih, Option.map_some]
  consumed := by
    intro input terms rest accepted
    induction input using WellFounded.induction (measure (fun bits : Bits => bits.length)).wf generalizing terms rest with
    | h input ih =>
      cases input with
      | nil => rw [Reader.sequence] at accepted; cases accepted
      | cons tag input =>
        cases tag
        · rw [Reader.sequence_empty] at accepted
          cases accepted
          rfl
        · rw [Reader.sequence_cons] at accepted
          cases head : (item.read input).parsed with
          | none => simp [head] at accepted
          | some first =>
            obtain ⟨a, next⟩ := first
            obtain ⟨_, restEq⟩ := (ReadResult.parsed_iff _).mp head
            have short : next.length < input.length + 1 := by
              rw [← restEq]
              exact Nat.lt_succ_of_le (item.read input).shorter
            cases tail : (item.read.sequence next).parsed with
            | none => simp [head, tail] at accepted
            | some following =>
              obtain ⟨tailValues, leftover⟩ := following
              simp [head, tail] at accepted
              obtain ⟨rfl, rfl⟩ := accepted
              rw [item.consumed head, ih next short tail]
              simp [FiniteBinaryEncoding.sequence, List.append_assoc]


/-- At an individual input, a follow-on reader can use a budget depending
on data obtained from that input. In particular, a unary header bounds
later work by the original input length, even on a malformed body. -/
theorem Reader.bind_visits_le (first : Reader α) (next : α → Reader β) (input : Bits)
    (firstBound nextBound : Nat) (paid : (first input).visits ≤ firstBound)
    (paidNext : ∀ a, (first input).value = some a → (next a (first input).rest).visits ≤ nextBound) :
    (first.bind next input).visits ≤ firstBound + nextBound + 2 := by
  cases found : (first input).value with
  | none =>
    have bound : (first.bind next input).visits = (first input).visits + 2 := by simp [bind, found]
    rw [bound]
    omega
  | some a =>
    have bound : (first.bind next input).visits =
        (first input).visits + (next a (first input).rest).visits + 2 := by simp [bind, found]
    rw [bound]
    exact Nat.add_le_add_right (Nat.add_le_add paid (paidNext a found)) _

theorem Reader.Pays.visits_le {reader : Reader α} (paid : reader.Pays rate reserve) (input : Bits) :
    (reader input).visits ≤ reserve + rate * input.length :=
  Nat.le_trans (paid input) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

theorem Reader.relabel_visits_le (reader : Reader α) (map : α → β) (input : Bits) :
    (reader.bind (fun a => pure (map a)) input).visits ≤ (reader input).visits + 3 := by
  have paid := reader.bind_visits_le (fun a => pure (map a)) input (reader input).visits 1
    (Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  exact paid

end Thesis.Probability.BitStream
