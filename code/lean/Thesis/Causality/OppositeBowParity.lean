import Init.Data.Bool
import Init.Data.List.Lemmas

namespace Thesis.Causality.OppositeBowParity

/-!
# Boolean responses at one side of two opposite bows

The parity of a pair is a function of its two external inputs. If changing
the incoming input can change that parity, every private input must
distinguish the two incoming classes. Since the parent is binary, this
also determines the child's response at both hard parent settings.
-/

variable {U R V : Type}

/-- Computed labels for the two incoming classes and the resulting
parent and child response equations. -/
structure IncomingClasses (parent : U → R → Bool) (child : Bool → U → V → Bool)
    (parity : R → V → Bool) where
  code : R → Bool
  offset : U → Bool
  low : R
  high : R
  code_low : code low = false
  code_high : code high = true
  parent_eq : ∀ u r, parent u r = Bool.xor (offset u) (code r)
  parity_eq : ∀ r v, parity r v = parity (if code r then high else low) v
  child_eq : ∀ action u v, child action u v =
    Bool.xor action (parity (if Bool.xor (offset u) action then high else low) v)

private theorem parent_ne_of_parity_ne (parent : U → R → Bool) (child : Bool → U → V → Bool)
    (parity : R → V → Bool)
    (agrees : ∀ u r v, Bool.xor (parent u r) (child (parent u r) u v) = parity r v)
    (u : U) {left right : R} {v : V} (different : parity left v ≠ parity right v) :
    parent u left ≠ parent u right := by
  intro same
  apply different
  rw [← agrees u left v, ← agrees u right v, same]

private theorem xor_true_of_ne {a b : Bool} (different : a ≠ b) : Bool.xor a b = true := by
  cases a <;> cases b <;> first | rfl | exact False.elim (different rfl)

/-- Two incoming states separated at one outgoing probe suffice to label
every incoming state and recover its entire parity row. -/
def incomingClasses (parent : U → R → Bool) (child : Bool → U → V → Bool)
    (parity : R → V → Bool)
    (agrees : ∀ u r v, Bool.xor (parent u r) (child (parent u r) u v) = parity r v)
    (base : U) (low high : R) (probe : V) (different : parity low probe ≠ parity high probe) :
    IncomingClasses parent child parity := by
  let code := fun r => Bool.xor (parity low probe) (parity r probe)
  have codeLow : code low = false := Bool.xor_self _
  have codeHigh : code high = true := xor_true_of_ne different
  have highParent (u : U) : parent u high = !parent u low := by
    exact Bool.eq_not_of_ne (Ne.symm (parent_ne_of_parity_ne parent child parity agrees u different))
  have parentEq (u : U) (r : R) : parent u r = Bool.xor (parent u low) (code r) := by
    cases flag : code r with
    | false =>
      have same : parity r probe = parity low probe := by
        cases lo : parity low probe <;> cases atR : parity r probe <;>
          first | rfl | simp [code, lo, atR] at flag
      have neHigh : parent u r ≠ parent u high :=
        parent_ne_of_parity_ne parent child parity agrees u (fun eq => different (same.symm.trans eq))
      have selected := Bool.eq_not_of_ne neHigh
      rw [highParent, Bool.not_not] at selected
      simpa only [Bool.xor_false] using selected
    | true =>
      have diff : parity r probe ≠ parity low probe := by
        intro same
        simp [code, same] at flag
      exact (Bool.eq_not_of_ne (parent_ne_of_parity_ne parent child parity agrees u diff)).trans
        (Bool.xor_true _).symm
  have repCode (b : Bool) : code (if b then high else low) = b := by
    cases b
    · exact codeLow
    · exact codeHigh
  refine ⟨code, (fun u => parent u low), low, high, codeLow, codeHigh, parentEq, ?_, ?_⟩
  · intro r v
    rw [← agrees base r v, ← agrees base (if code r then high else low) v]
    have sameParent := (parentEq base (if code r then high else low)).trans
      (congrArg (Bool.xor (parent base low)) (repCode (code r)))
    rw [sameParent, ← parentEq base r]
  · intro action u v
    let r := if Bool.xor (parent u low) action then high else low
    change child action u v = Bool.xor action (parity r v)
    have set : parent u r = action := by
      rw [parentEq, show code r = Bool.xor (parent u low) action from repCode _]
      cases parent u low <;> cases action <;> rfl
    have meet := agrees u r v
    rw [set] at meet
    rw [← meet, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Boolean interaction types once both incoming classes are present.
A table depending on both inputs is either an XOR up to a constant, or
has exactly one cell with the exceptional value. -/
theorem interactionCases (gate : Bool → Bool → Bool)
    (usesLeft : ∃ v, gate false v ≠ gate true v)
    (usesRight : ∃ r, gate r false ≠ gate r true) :
    (∃ offset, ∀ r v, gate r v = Bool.xor offset (Bool.xor r v)) ∨
      ∃ (hitLeft hitRight exceptional : Bool), ∀ r v,
        gate r v = if r == hitLeft && v == hitRight then exceptional else !exceptional := by
  let a := gate false false
  let b := gate false true
  let c := gate true false
  let d := gate true true
  have left : a ≠ c ∨ b ≠ d := by
    obtain ⟨v, h⟩ := usesLeft
    cases v
    · exact Or.inl h
    · exact Or.inr h
  have right : a ≠ b ∨ c ≠ d := by
    obtain ⟨r, h⟩ := usesRight
    cases r
    · exact Or.inl h
    · exact Or.inr h
  have h : (∃ offset : Bool, a = offset ∧ b = !offset ∧ c = !offset ∧ d = offset) ∨
      ∃ (hitLeft hitRight exceptional : Bool),
        a = (if false == hitLeft && false == hitRight then exceptional else !exceptional) ∧
        b = (if false == hitLeft && true == hitRight then exceptional else !exceptional) ∧
        c = (if true == hitLeft && false == hitRight then exceptional else !exceptional) ∧
        d = (if true == hitLeft && true == hitRight then exceptional else !exceptional) := by
    exact (by decide : ∀ (a b c d : Bool), (a ≠ c ∨ b ≠ d) → (a ≠ b ∨ c ≠ d) →
      (∃ offset : Bool, a = offset ∧ b = !offset ∧ c = !offset ∧ d = offset) ∨
        ∃ (hitLeft hitRight exceptional : Bool),
          a = (if false == hitLeft && false == hitRight then exceptional else !exceptional) ∧
          b = (if false == hitLeft && true == hitRight then exceptional else !exceptional) ∧
          c = (if true == hitLeft && false == hitRight then exceptional else !exceptional) ∧
          d = (if true == hitLeft && true == hitRight then exceptional else !exceptional)) a b c d left right
  rcases h with ⟨offset, ha, hb, hc, hd⟩ | ⟨hi, hj, rare, ha, hb, hc, hd⟩
  · exact Or.inl ⟨offset, fun r v => by
      cases r <;> cases v
      · simpa using ha
      · simpa using hb
      · simpa using hc
      · simpa using hd⟩
  · exact Or.inr ⟨hi, hj, rare, fun r v => by
      cases r <;> cases v
      · exact ha
      · exact hb
      · exact hc
      · exact hd⟩

/-- The factual A/B parity can be read at a single supported private
AB input. Equality with the C/D parity makes it independent of the
choice of that input. The symmetric statement applies to the CD input. -/
theorem commonParity {W : Type}
    (a : U → R → Bool) (b : Bool → U → V → Bool)
    (c : W → V → Bool) (d : Bool → W → R → Bool)
    (baseU : U) (baseW : W)
    (even : ∀ u v w r, Bool.xor (a u r) (b (a u r) u v) =
      Bool.xor (c w v) (d (c w v) w r)) :
    ∃ gate : R → V → Bool,
      (∀ u r v, Bool.xor (a u r) (b (a u r) u v) = gate r v) ∧
      (∀ w v r, Bool.xor (c w v) (d (c w v) w r) = gate r v) := by
  refine ⟨fun r v => Bool.xor (a baseU r) (b (a baseU r) baseU v), ?_, ?_⟩
  · intro u r v
    exact (even u v baseW r).trans (even baseU v baseW r).symm
  · intro w v r
    exact (even baseU v w r).symm

/-- Finite search either separates an incoming row from the reference row
at a supplied outgoing label or proves every row equals the reference.
The carrier lists may contain repeated labels. -/
theorem incomingVariation (rows : List R) (columns : List V)
    (rowComplete : ∀ value, value ∈ rows) (columnComplete : ∀ value, value ∈ columns)
    (gate : R → V → Bool) (base : R) :
    (∃ r v, gate base v ≠ gate r v) ∨ ∀ r v, gate r v = gate base v := by
  cases checked : rows.any (fun r => columns.any (fun v => gate base v ^^ gate r v)) with
  | false =>
    apply Or.inr
    intro r v
    have equal : (gate base v ^^ gate r v) = false := by
      cases apart : (gate base v ^^ gate r v)
      · rfl
      · have found : rows.any (fun r => columns.any (fun v => gate base v ^^ gate r v)) = true :=
          List.any_eq_true.mpr ⟨r, rowComplete r,
            List.any_eq_true.mpr ⟨v, columnComplete v, apart⟩⟩
        rw [checked] at found
        cases found
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ equal
  | true =>
    obtain ⟨r, _, present⟩ := List.any_eq_true.mp checked
    obtain ⟨v, _, separated⟩ := List.any_eq_true.mp present
    exact Or.inl ⟨r, v, fun equal => by simp [← equal] at separated⟩

/-- When both inputs change the common parity, compress the four local
equations to two independent incoming bits and a two-by-two table.
The identity for the B equation uses either value of its parent,
including a value imposed by intervention. -/
theorem twoInputGate {W : Type}
    (a : U → R → Bool) (b : Bool → U → V → Bool)
    (c : W → V → Bool) (d : Bool → W → R → Bool)
    (parity : R → V → Bool)
    (left : ∀ u r v, Bool.xor (a u r) (b (a u r) u v) = parity r v)
    (right : ∀ w v r, Bool.xor (c w v) (d (c w v) w r) = parity r v)
    (baseU : U) (baseW : W)
    (usesLeft : ∃ r₀ r₁ v, parity r₀ v ≠ parity r₁ v)
    (usesRight : ∃ v₀ v₁ r, parity r v₀ ≠ parity r v₁) :
    ∃ (offset : U → Bool) (inputR : R → Bool) (inputV : V → Bool) (gate : Bool → Bool → Bool),
      (∀ u r, a u r = Bool.xor (offset u) (inputR r)) ∧
      (∀ r v, parity r v = gate (inputR r) (inputV v)) ∧
      (∀ action u v, b action u v =
        Bool.xor action (gate (Bool.xor (offset u) action) (inputV v))) ∧
      (∃ v, gate false v ≠ gate true v) ∧ (∃ r, gate r false ≠ gate r true) := by
  obtain ⟨r₀, r₁, vProbe, leftDiff⟩ := usesLeft
  obtain ⟨v₀, v₁, rProbe, rightDiff⟩ := usesRight
  let row := incomingClasses a b parity left baseU r₀ r₁ vProbe leftDiff
  let col := incomingClasses c d (fun v r => parity r v) right baseW v₀ v₁ rProbe rightDiff
  let gate := fun (r v : Bool) => parity (if r then row.high else row.low) (if v then col.high else col.low)
  have parityEq (r : R) (v : V) : parity r v = gate (row.code r) (col.code v) :=
    (row.parity_eq r v).trans (col.parity_eq v _)
  have atRow (flag : Bool) : row.code (if flag then row.high else row.low) = flag := by
    cases flag
    · exact row.code_low
    · exact row.code_high
  refine ⟨row.offset, row.code, col.code, gate, row.parent_eq, parityEq, ?_, ?_, ?_⟩
  · intro action u v
    rw [row.child_eq]
    apply congrArg (Bool.xor action)
    rw [parityEq, atRow]
  · have atLow := parityEq row.low vProbe
    have atHigh := parityEq row.high vProbe
    rw [row.code_low] at atLow
    rw [row.code_high] at atHigh
    exact ⟨col.code vProbe, fun equal => leftDiff (atLow.trans (equal.trans atHigh.symm))⟩
  · have atLow := parityEq rProbe col.low
    have atHigh := parityEq rProbe col.high
    rw [col.code_low] at atLow
    rw [col.code_high] at atHigh
    exact ⟨row.code rProbe, fun equal => rightDiff (atLow.trans (equal.trans atHigh.symm))⟩

end Thesis.Causality.OppositeBowParity
