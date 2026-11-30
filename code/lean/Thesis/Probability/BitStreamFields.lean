import Thesis.Probability.BitStreamWriter

namespace Thesis.Probability.BitStream

/-!
# Fields and dependent records

The variable alphabet is declared by a unary prefix in both existing
formats. A later field may therefore use names or lists indexed by the
declared size. The `sigma` codec reads the prefix once and passes its
checked value to the reader for the rest of the record.
-/

theorem Reader.map_parsed (reader : Reader α) (map : α → β) (input : Bits) :
    (reader.bind (fun a => pure (map a)) input).parsed =
      (reader input).parsed.map (fun pair => (map pair.1, pair.2)) := by
  rw [bind_parsed]
  cases value : (reader input).parsed with
  | none => rfl
  | some pair => cases pair; rfl

def Codec.relabel (codec : Codec α) (forward : α → β) (backward : β → α)
    (forward_back : ∀ b, forward (backward b) = b) (back_forward : ∀ a, backward (forward a) = a) : Codec β where
  encode b := codec.encode (backward b)
  read := codec.read.bind fun a => Reader.pure (forward a)
  accepts := by
    intro b rest
    rw [Reader.map_parsed, codec.accepts, Option.map_some]
    exact congrArg (fun value => some (value, rest)) (forward_back b)
  consumed := by
    intro input b rest accepted
    rw [Reader.map_parsed] at accepted
    cases seen : (codec.read input).parsed with
    | none => rw [seen, Option.map_none] at accepted; cases accepted
    | some pair =>
      obtain ⟨old, tail⟩ := pair
      rw [seen, Option.map_some] at accepted
      cases accepted
      rw [back_forward]
      exact codec.consumed seen

def Codec.sigma (first : Codec α) (second : (a : α) → Codec (β a)) : Codec (Sigma β) where
  encode pair := first.encode pair.1 ++ (second pair.1).encode pair.2
  read := first.read.bind fun a => (second a).read.bind fun b => Reader.pure (Sigma.mk a b)
  accepts := by
    rintro ⟨a, b⟩ rest
    rw [List.append_assoc, Reader.bind_parsed, first.accepts, Option.bind_some]
    change ((second a).read.bind (fun value => Reader.pure (Sigma.mk a value)) ((second a).encode b ++ rest)).parsed = _
    rw [Reader.map_parsed, (second a).accepts]
    rfl
  consumed := by
    intro input pair rest accepted
    rw [Reader.bind_parsed] at accepted
    cases h₁ : (first.read input).parsed with
    | none => rw [h₁, Option.bind_none] at accepted; cases accepted
    | some firstRead =>
      obtain ⟨a, next⟩ := firstRead
      rw [h₁, Option.bind_some] at accepted
      change ((second a).read.bind (fun b => Reader.pure (Sigma.mk a b)) next).parsed = _ at accepted
      rw [Reader.map_parsed] at accepted
      cases h₂ : ((second a).read next).parsed with
      | none => rw [h₂, Option.map_none] at accepted; cases accepted
      | some secondRead =>
        obtain ⟨b, final⟩ := secondRead
        rw [h₂, Option.map_some] at accepted
        cases accepted
        rw [first.consumed h₁, (second a).consumed h₂, List.append_assoc]

private def taggedReader (left : Reader α) (right : Reader β) : Reader (Sum α β) :=
  Reader.bit.bind fun bit =>
    if bit then right.bind fun b => Reader.pure (.inr b)
    else left.bind fun a => Reader.pure (.inl a)

private theorem taggedReader_nil (left : Reader α) (right : Reader β) :
    (taggedReader left right []).parsed = none := rfl

private theorem taggedReader_left (left : Reader α) (right : Reader β) (input : Bits) :
    (taggedReader left right (false :: input)).parsed =
      (left input).parsed.map (fun pair => (Sum.inl pair.1, pair.2)) := by
  unfold taggedReader
  rw [Reader.bind_parsed]
  change (left.bind (fun a => Reader.pure (Sum.inl a)) input).parsed = _
  exact Reader.map_parsed ..

private theorem taggedReader_right (left : Reader α) (right : Reader β) (input : Bits) :
    (taggedReader left right (true :: input)).parsed =
      (right input).parsed.map (fun pair => (Sum.inr pair.1, pair.2)) := by
  unfold taggedReader
  rw [Reader.bind_parsed]
  change (right.bind (fun b => Reader.pure (Sum.inr b)) input).parsed = _
  exact Reader.map_parsed ..

/-- A tag selects exactly one alternative, so a malformed alternative is
never retried as a different encoding. -/
def Codec.sum (left : Codec α) (right : Codec β) : Codec (Sum α β) where
  encode value := match value with
    | .inl a => false :: left.encode a
    | .inr b => true :: right.encode b
  read := taggedReader left.read right.read
  accepts := by
    intro value rest
    cases value
    · change (taggedReader left.read right.read (false :: (left.encode _ ++ rest))).parsed = _
      rw [taggedReader_left, left.accepts]
      rfl
    · change (taggedReader left.read right.read (true :: (right.encode _ ++ rest))).parsed = _
      rw [taggedReader_right, right.accepts]
      rfl
  consumed := by
    intro input value rest accepted
    cases input with
    | nil => rw [taggedReader_nil] at accepted; cases accepted
    | cons bit tail =>
      cases bit
      · rw [taggedReader_left] at accepted
        cases parsed : (left.read tail).parsed with
        | none => rw [parsed, Option.map_none] at accepted; cases accepted
        | some result =>
          obtain ⟨a, remaining⟩ := result
          rw [parsed, Option.map_some] at accepted
          cases accepted
          rw [left.consumed parsed]
          rfl
      · rw [taggedReader_right] at accepted
        cases parsed : (right.read tail).parsed with
        | none => rw [parsed, Option.map_none] at accepted; cases accepted
        | some result =>
          obtain ⟨b, remaining⟩ := result
          rw [parsed, Option.map_some] at accepted
          cases accepted
          rw [right.consumed parsed]
          rfl

def Reader.unary : Reader Nat
  | [] => ⟨none, [], 1, Nat.le_refl _⟩
  | false :: rest => ⟨some 0, rest, 1, Nat.le_succ _⟩
  | true :: rest =>
    let tail := unary rest
    ⟨tail.value.map Nat.succ, tail.rest, tail.visits + 2, Nat.le_trans tail.shorter (Nat.le_succ _)⟩

theorem Reader.unary_pays : unary.Pays 2 1 := by
  intro input
  induction input with
  | nil => simp [unary]
  | cons head rest ih =>
    cases head
    · simp [unary]
    · have shorter := (unary rest).shorter
      simp only [unary, List.length_cons]
      omega

def Codec.unary : Codec Nat where
  encode n := List.replicate n true ++ [false]
  read := Reader.unary
  accepts := by
    intro n rest
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, Reader.unary, ReadResult.parsed]
      obtain ⟨some, tail⟩ := (ReadResult.parsed_iff _).mp ih
      simp only [some, tail, Option.map_some]
  consumed := by
    intro input n rest accepted
    induction input generalizing n rest with
    | nil => cases accepted
    | cons head input ih =>
      cases head
      · have same : some (0, input) = some (n, rest) := accepted
        cases same
        rfl
      · cases parsed : (Reader.unary input).parsed with
        | none =>
          cases value : (Reader.unary input).value <;> simp [ReadResult.parsed, Reader.unary, value] at parsed accepted
        | some tail =>
          obtain ⟨count, suffix⟩ := tail
          obtain ⟨valueEq, restEq⟩ := (ReadResult.parsed_iff _).mp parsed
          have same : some (count.succ, suffix) = some (n, rest) := by
            simpa only [Reader.unary, ReadResult.parsed, valueEq, restEq, Option.map_some] using accepted
          cases same
          rw [ih parsed]
          rfl

/-- Read exactly `width` bits. On a short stream the counter includes only
the available cells and the failed end test. -/
def Reader.take : Nat → Reader Bits
  | 0 => pure []
  | width + 1 => fun input => match input with
    | [] => ⟨none, [], 1, Nat.le_refl _⟩
    | bit :: rest =>
      let next := take width rest
      ⟨next.value.map (bit :: ·), next.rest, next.visits + 2,
        Nat.le_trans next.shorter (Nat.le_succ _)⟩

theorem Reader.take_pays (width : Nat) : (take width).Pays 2 1 := by
  induction width with
  | zero => exact pure_pays _ _
  | succ width ih =>
    intro input
    cases input with
    | nil => simp [take]
    | cons bit rest =>
      have smaller := (take width rest).shorter
      have bound := ih rest
      simp only [take, List.length_cons]
      omega

theorem Reader.take_accepts (bits rest : Bits) : (take bits.length (bits ++ rest)).parsed = some (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    obtain ⟨valueEq, restEq⟩ := (ReadResult.parsed_iff _).mp ih
    simp only [List.cons_append, take, ReadResult.parsed, valueEq, restEq, Option.map_some]

theorem Reader.take_consumed (width : Nat) (input data rest : Bits)
    (parsed : (take width input).parsed = some (data, rest)) : data.length = width ∧ input = data ++ rest := by
  induction width generalizing input data rest with
  | zero =>
    have same : some ([], input) = some (data, rest) := parsed
    cases same
    exact ⟨rfl, rfl⟩
  | succ width ih =>
    cases input with
    | nil => cases parsed
    | cons bit input =>
      cases found : (take width input).parsed with
      | none =>
        cases reported : (take width input).value <;>
          simp [ReadResult.parsed, take, reported] at found parsed
      | some pair =>
        obtain ⟨dataTail, restTail⟩ := pair
        have ⟨readEq, restEq⟩ := (ReadResult.parsed_iff _).mp found
        have same : some (bit :: dataTail, restTail) = some (data, rest) := by
          simpa only [take, ReadResult.parsed, readEq, restEq, Option.map_some] using parsed
        cases same
        obtain ⟨widthEq, inputEq⟩ := ih _ _ _ found
        exact ⟨congrArg Nat.succ widthEq, congrArg (bit :: ·) inputEq⟩

open FiniteBinaryEncoding

/-- A check on an already parsed record can consume computation without
consuming any input. That work is recorded even when the record is rejected. -/
def Reader.checked (answer : Option α) (work : Nat) : Reader α :=
  fun input => ⟨answer, input, work, Nat.le_refl _⟩

theorem Reader.checked_parsed (answer : Option α) (work : Nat) (input : Bits) :
    (checked answer work input).parsed = answer.map (·, input) := rfl

theorem Reader.checked_pays (answer : Option α) (work rate : Nat) :
    (checked answer work).Pays rate work := by
  intro input
  simp [checked]

/-- Compare two fields bit by bit. The counter includes the last comparison
or end test. This also handles an early mismatch. -/
def compareBits : Bits → Bits → Bool × Nat
  | [], [] => (true, 1)
  | a :: left, b :: right =>
    if a = b then
      let next := compareBits left right
      (next.1, next.2 + 1)
    else (false, 1)
  | _, _ => (false, 1)

theorem compareBits_correct (left right : Bits) :
    (compareBits left right).1 = true ↔ left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [compareBits]
  | cons head tail ih =>
    cases right with
    | nil => simp [compareBits]
    | cons other rest =>
      by_cases same : head = other
      · simp [compareBits, same, ih]
      · simp [compareBits, same]

theorem compareBits_cost (left right : Bits) : (compareBits left right).2 ≤ left.length + 1 := by
  induction left generalizing right with
  | nil => cases right <;> simp [compareBits]
  | cons head tail ih =>
    cases right with
    | nil => simp [compareBits]
    | cons other rest =>
      by_cases same : head = other
      · simpa only [compareBits, if_pos same, List.length_cons] using Nat.succ_le_succ (ih rest)
      · simp [compareBits, same]

/-- Read a name at its declared width and search only the explicitly
declared alphabet. The name search never enumerates every bitstring of the
given width. This deliberately simple search also applies to the empty
alphabet, in which all names are invalid. -/
def searchName (bits : Bits) : List (Fin n) → Option (Fin n) × Nat
  | [] => (none, 1)
  | index :: tail =>
    let encoded := Writer.nameField index
    let checked := compareBits bits encoded.value
    if checked.1 then (some index, checked.2 + encoded.visits + 2)
    else
      let following := searchName bits tail
      (following.1, checked.2 + following.2 + encoded.visits + 2)

theorem searchName_some {bits : Bits} {indices : List (Fin n)} {index : Fin n}
    (found : (searchName bits indices).1 = some index) : bits = name index := by
  induction indices with
  | nil => cases found
  | cons head tail ih =>
    by_cases hit : (compareBits bits (name head)).1 = true
    · have same : head = index := by simpa [searchName, Writer.nameField_value, hit] using found
      subst head
      exact (compareBits_correct ..).mp hit
    · exact ih (by simpa [searchName, Writer.nameField_value, hit] using found)

theorem searchName_accepts {index : Fin n} {indices : List (Fin n)} (present : index ∈ indices) :
    (searchName (name index) indices).1 = some index := by
  induction indices with
  | nil => cases present
  | cons head tail ih =>
    by_cases hit : (compareBits (name index) (name head)).1 = true
    · have same := name_injective ((compareBits_correct ..).mp hit)
      simp only [searchName, Writer.nameField_value]
      rw [if_pos hit, same]
    · have different : index ≠ head := fun same => hit ((compareBits_correct ..).mpr (congrArg name same))
      simpa [searchName, Writer.nameField_value, hit] using ih ((List.mem_cons.mp present).resolve_left different)

theorem searchName_cost (bits : Bits) (indices : List (Fin n)) :
    (searchName bits indices).2 ≤ 1 + indices.length * (bits.length + 5 * nameWidth n + 7) := by
  induction indices with
  | nil => simp [searchName]
  | cons head tail ih =>
    have cost := compareBits_cost bits (name head)
    by_cases hit : (compareBits bits (name head)).1 = true
    · simp only [searchName, Writer.nameField_value, Writer.nameField_visits, if_pos hit, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [searchName, Writer.nameField_value, Writer.nameField_visits, if_neg hit, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

def nameReader (count : Nat) : Reader (Fin count) :=
  let width := nameWidth count
  let read := (Reader.take width).bind fun bits =>
    let alphabet := Counted.finRange count
    let answer := searchName bits alphabet.value
    Reader.checked answer.1 (answer.2 + alphabet.visits + 3)
  read.prepare 3

def nameCodec (count : Nat) : Codec (Fin count) where
  encode := name
  read := nameReader count
  accepts := by
    intro index rest
    have prefixRead := Reader.take_accepts (name index) rest
    rw [name_length] at prefixRead
    have found := searchName_accepts (List.mem_finRange index)
    rw [nameReader, Reader.prepare_parsed, Reader.bind_parsed, prefixRead, Option.bind_some]
    dsimp only
    rw [Counted.finRange_value]
    change (Reader.checked (searchName (name index) (List.finRange count)).1 _ rest).parsed = _
    rw [Reader.checked_parsed, found, Option.map_some]
  consumed := by
    intro input index rest accepted
    rw [nameReader, Reader.prepare_parsed, Reader.bind_parsed] at accepted
    cases seen : (Reader.take (nameWidth count) input).parsed with
    | none => simp only [seen, Option.bind_none] at accepted; cases accepted
    | some value =>
      obtain ⟨bits, suffix⟩ := value
      rw [seen, Option.bind_some] at accepted
      dsimp only at accepted
      rw [Counted.finRange_value] at accepted
      change (Reader.checked (searchName bits (List.finRange count)).1 _ suffix).parsed = _ at accepted
      rw [Reader.checked_parsed] at accepted
      cases found : (searchName bits (List.finRange count)).1 with
      | none => simp only [found, Option.map_none] at accepted; cases accepted
      | some candidate =>
        rw [found, Option.map_some] at accepted
        cases accepted
        rw [(Reader.take_consumed _ _ _ _ seen).2, searchName_some found]

open FiniteBinaryEncoding

theorem Codec.relabel_pays (codec : Codec α) (forward : α → β) (backward : β → α)
    (forwardBack : ∀ b, forward (backward b) = b) (backForward : ∀ a, backward (forward a) = a)
    (paid : codec.read.Pays rate reserve) :
    (codec.relabel forward backward forwardBack backForward).read.Pays rate (reserve + 3) := by
  show (codec.read.bind _).Pays rate _
  have h := codec.read.bind_pays (fun a => Reader.pure (forward a)) rate reserve 1 paid
    (fun a => Reader.pure_pays (forward a) rate)
  exact h.raise (Nat.le_refl _) (by omega)

theorem Codec.product_pays (first : Codec α) (second : Codec β)
    (firstPaid : first.read.Pays rate reserve₁) (secondPaid : second.read.Pays rate reserve₂) :
    (first.product second).read.Pays rate (reserve₁ + reserve₂ + 5) := by
  show (first.read.bind _).Pays rate _
  have h := first.read.bind_pays (fun a => second.read.bind fun b => Reader.pure (a, b))
    rate reserve₁ (reserve₂ + 1 + 2) firstPaid
    (fun a => second.read.bind_pays _ rate reserve₂ 1 secondPaid (fun b => Reader.pure_pays (a, b) rate))
  exact h.raise (Nat.le_refl _) (by omega)

theorem Codec.sum_pays (left : Codec α) (right : Codec β)
    (leftPaid : left.read.Pays rate reserve) (rightPaid : right.read.Pays rate reserve)
    (tagPaid : 1 ≤ rate) :
    (left.sum right).read.Pays rate (reserve + 6) := by
  show (taggedReader left.read right.read).Pays rate _
  unfold taggedReader
  have h : (Reader.bit.bind (fun bit => if bit then right.read.bind fun b => Reader.pure (Sum.inr b)
        else left.read.bind fun a => Reader.pure (Sum.inl a))).Pays rate (1 + (reserve + 1 + 2) + 2) := by
    apply Reader.bind_pays _ _ _ _ _ (Reader.bit_pays.raise tagPaid (Nat.le_refl _))
    intro tag
    cases tag
    · exact left.read.bind_pays _ rate reserve 1 leftPaid (fun _ => Reader.pure_pays _ rate)
    · exact right.read.bind_pays _ rate reserve 1 rightPaid (fun _ => Reader.pure_pays _ rate)
  exact h.raise (Nat.le_refl _) (by omega)

theorem Reader.unary_count_le {input : Bits} {count : Nat} (found : (unary input).value = some count) :
    count + 1 ≤ input.length := by
  have parsed : (unary input).parsed = some (count, (unary input).rest) :=
    (ReadResult.parsed_iff _).mpr ⟨found, rfl⟩
  have consumed := Codec.unary.consumed parsed
  change input = (List.replicate count true ++ [false]) ++ (unary input).rest at consumed
  have size := congrArg List.length consumed
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at size
  omega

theorem nameReader_pays (count : Nat) :
    (nameReader count).Pays 2 (11 + 4 * count + count * (6 * nameWidth count + 7)) := by
  unfold nameReader
  have paid := (Reader.take (nameWidth count)).bind_pays_when
    (fun bits =>
      let alphabet := Counted.finRange count
      let answer := searchName bits alphabet.value
      Reader.checked answer.1 (answer.2 + alphabet.visits + 3))
    2 1 (1 + count * (6 * nameWidth count + 7) + 4 * count + 4)
    (Reader.take_pays _) (by
      intro input bits found
      have readOk : (Reader.take (nameWidth count) input).parsed =
          some (bits, (Reader.take (nameWidth count) input).rest) :=
        (ReadResult.parsed_iff _).mpr ⟨found, rfl⟩
      have width := (Reader.take_consumed _ _ _ _ readOk).1
      have cost := searchName_cost bits (List.finRange count)
      rw [List.length_finRange, width] at cost
      have arithmetic : nameWidth count + 5 * nameWidth count + 7 = 6 * nameWidth count + 7 := by omega
      rw [arithmetic] at cost
      change (searchName bits (Counted.finRange count).value).2 + (Counted.finRange count).visits + 3 ≤
        1 + count * (6 * nameWidth count + 7) + 4 * count + 4 + 2 * (_ - _)
      rw [Counted.finRange_value, Counted.finRange_visits]
      omega)
  exact (Reader.prepare_pays _ 3 paid).raise (Nat.le_refl _) (by omega)


/-- Bounds dependent parsing by the observed unary header, with no
assumption that the body is well formed. -/
theorem Codec.unary_sigma_visits {β : Nat → Type} (body : (count : Nat) → Codec (β count)) (input : Bits) (rate reserve : Nat)
    (budget : ∀ count ≤ input.length, (body count).read.Pays rate reserve) :
    ((Codec.unary.sigma body).read input).visits ≤ 1 + 2 * input.length + (reserve + rate * input.length + 3) + 2 := by
  show (Reader.unary.bind _ input).visits ≤ _
  apply Reader.bind_visits_le _ _ _ _ _ (Reader.unary_pays.visits_le input)
  intro count found
  have countBound := Nat.le_trans (Nat.le_succ count) (Reader.unary_count_le found)
  have bodyCost := (budget count countBound).visits_le (Reader.unary input).rest
  have bodyCost' := Nat.le_trans bodyCost
    (Nat.add_le_add_left (Nat.mul_le_mul_left rate (Reader.unary input).shorter) reserve)
  exact Nat.le_trans (Reader.relabel_visits_le ..) (Nat.add_le_add_right bodyCost' 3)

def nameReserve (bound : Nat) : Nat := 11 + 4 * bound + bound * (6 * (bound + 1) + 7)

theorem nameCodec_pays (count bound : Nat) (fits : count ≤ bound) :
    (nameCodec count).read.Pays 2 (nameReserve bound) := by
  apply (nameReader_pays count).raise (Nat.le_refl 2)
  have width : FiniteBinaryEncoding.nameWidth count ≤ bound + 1 :=
    Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) fits)
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 fits) 11
  · exact Nat.mul_le_mul fits (Nat.add_le_add_right (Nat.mul_le_mul_left 6 width) 7)

end Thesis.Probability.BitStream
