import Thesis.Causality.QualitativeTies
import Thesis.Probability.BitStreamFields
import Thesis.Probability.BitStreamWriter

namespace Thesis.Causality.QualitativeTies
open Probability FiniteBinaryEncoding

/-!
# Explicit matching inputs

The semantic matching has a function for its parents. Such a function
could be expensive if left supplied as an oracle. For the reduction
statements it is represented by a concrete list of parent entries.
The graph invariants certify well-formed input and erase at execution.
-/

private def parentAt (entries : List (Option (Fin n))) (length : entries.length = n) (index : Fin n) : Option (Fin n) :=
  entries[index.val]'(length.symm ▸ index.isLt)

structure ExplicitInstance where
  count : Nat
  parents : List (Option (Fin count))
  parentCount : parents.length = count
  parentEarlier : ∀ {child source}, parentAt parents parentCount child = some source → source.val < child.val
  parentRoot : ∀ {child source}, parentAt parents parentCount child = some source → parentAt parents parentCount source = none
  uniqueChild : ∀ {left right source},
    parentAt parents parentCount left = some source → parentAt parents parentCount right = some source → left = right
  ties : List (Tie count)

def ExplicitInstance.toInstance (problem : ExplicitInstance) : Instance :=
  ⟨problem.count, ⟨parentAt problem.parents problem.parentCount,
    problem.parentEarlier, problem.parentRoot, problem.uniqueChild⟩, problem.ties⟩

private theorem parentAt_map (fn : Fin n → Option (Fin n)) (index : Fin n) (length) :
    parentAt ((List.finRange n).map fn) length index = fn index := by
  simp [parentAt]

def Instance.explicit (problem : Instance) : ExplicitInstance where
  count := problem.count
  parents := (List.finRange problem.count).map problem.graph.parent
  parentCount := by simp
  parentEarlier := fun eq => problem.graph.parentEarlier (by simpa only [parentAt_map] using eq)
  parentRoot := fun eq => by
    simp only [parentAt_map] at eq ⊢
    exact problem.graph.parentRoot eq
  uniqueChild := fun left right => by
    simp only [parentAt_map] at left right
    exact problem.graph.uniqueChild left right
  ties := problem.ties

theorem Instance.explicit_roundtrip (problem : Instance) : problem.explicit.toInstance = problem := by
  have matchingExt {n : Nat} {a b : Matching n} (same : a.parent = b.parent) : a = b := by
    cases a
    cases b
    simp only at same
    cases same
    rfl
  cases problem with
  | mk count graph ties =>
    change Instance.mk count _ ties = Instance.mk count graph ties
    congr 1
    apply matchingExt
    funext i
    exact parentAt_map graph.parent i (by simp)

private def padName (count : Nat) : List Bool := List.replicate (nameWidth count) false

private def parentBits : Option (Fin n) → List Bool
  | none => false :: padName n
  | some value => true :: name value

private def experimentBits : Experiment n → List Bool
  | .observe => false :: false :: padName n
  | .set node value => true :: value :: name node

private def literalBits (event : Literal n) : List Bool := event.value :: name event.node

private def tieBits (tie : Tie n) : List Bool :=
  experimentBits tie.experiment ++ literalBits tie.left ++ literalBits tie.right

private theorem parentBits_length (parent : Option (Fin n)) : (parentBits parent).length = nameWidth n + 1 := by
  cases parent <;> simp [parentBits, padName, name_length]

private theorem experimentBits_length (experiment : Experiment n) : (experimentBits experiment).length = nameWidth n + 2 := by
  cases experiment <;> simp [experimentBits, padName, name_length]

private theorem tieBits_length (tie : Tie n) : (tieBits tie).length = 3 * nameWidth n + 4 := by
  simp only [tieBits, List.length_append, experimentBits_length, literalBits, List.length_cons, name_length]
  omega

def ExplicitInstance.encode (problem : ExplicitInstance) : List Bool :=
  List.replicate problem.count true ++ false ::
    (sequence parentBits problem.parents ++ sequence tieBits problem.ties)

def ExplicitInstance.bitLength (problem : ExplicitInstance) : Nat :=
  3 + problem.count + problem.count * (nameWidth problem.count + 2) +
    problem.ties.length * (3 * nameWidth problem.count + 5)

private theorem sum_constant (items : List α) (value : Nat) : (items.map fun _ => value).sum = items.length * value := by
  induction items with
  | nil => simp
  | cons first rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem ExplicitInstance.encode_length (problem : ExplicitInstance) : problem.encode.length = problem.bitLength := by
  simp only [encode, List.length_append, List.length_cons, List.length_replicate, sequence_length,
    parentBits_length, tieBits_length, bitLength]
  have h₁ : (fun (_ : Option (Fin problem.count)) => 1 + (nameWidth problem.count + 1)) =
      fun _ => nameWidth problem.count + 2 := by funext _; omega
  have h₂ : (fun (_ : Tie problem.count) => 1 + (3 * nameWidth problem.count + 4)) =
      fun _ => 3 * nameWidth problem.count + 5 := by funext _; omega
  rw [h₁, h₂, sum_constant, sum_constant]
  simp only [problem.parentCount]
  omega

open BitStream

private theorem parentAt_congr {first second : List (Option (Fin n))} (same : first = second)
    (firstSize : first.length = n) (secondSize : second.length = n) (i : Fin n) :
    parentAt first firstSize i = parentAt second secondSize i := by
  cases same
  rfl

/-- Materialize the parent oracle as a counted list of entries. The
caller supplies the checked computation of one parent. The copied ties
remain the same list and no second parent enumeration is performed. -/
def Instance.explicitCounted (problem : Instance)
    (parent : Fin problem.count → Counted (Option (Fin problem.count)))
    (agrees : ∀ i, (parent i).value = problem.graph.parent i) : Counted ExplicitInstance :=
  let slots := Counted.finRange problem.count
  let entries := Counted.map parent slots.value
  have computed : entries.value = (List.finRange problem.count).map problem.graph.parent := by
    rw [Counted.map_value, Counted.finRange_value]
    exact congrArg (fun f => (List.finRange problem.count).map f) (funext agrees)
  have correctLength : entries.value.length = problem.count := by
    simp only [computed, List.length_map, List.length_finRange]
  have parentEq (i : Fin problem.count) :
      parentAt entries.value correctLength i = problem.graph.parent i := by
    exact (parentAt_congr computed _ (by simp) i).trans (parentAt_map problem.graph.parent i _)
  ⟨{
    count := problem.count
    parents := entries.value
    parentCount := correctLength
    parentEarlier := fun {child} _ found => problem.graph.parentEarlier ((parentEq child).symm ▸ found)
    parentRoot := fun {child} {source} found =>
      (parentEq source).trans (problem.graph.parentRoot ((parentEq child).symm ▸ found))
    uniqueChild := fun {left} {right} {_} a b => problem.graph.uniqueChild
      ((parentEq left).symm ▸ a) ((parentEq right).symm ▸ b)
    ties := problem.ties
  }, slots.visits + entries.visits + 5⟩

private theorem ExplicitInstance.eq_of_entries {left right : ExplicitInstance}
    (count : left.count = right.count) (parents : HEq left.parents right.parents) (ties : HEq left.ties right.ties) :
    left = right := by
  cases left
  cases right
  dsimp only at count parents ties
  cases count
  cases eq_of_heq parents
  cases eq_of_heq ties
  rfl

theorem Instance.explicitCounted_value (problem : Instance)
    (parent : Fin problem.count → Counted (Option (Fin problem.count)))
    (agrees : ∀ i, (parent i).value = problem.graph.parent i) :
    (problem.explicitCounted parent agrees).value = problem.explicit := by
  have same : (Counted.map parent (Counted.finRange problem.count).value).value =
      (List.finRange problem.count).map problem.graph.parent := by
    rw [Counted.map_value, Counted.finRange_value]
    exact congrArg (fun f => (List.finRange problem.count).map f) (funext agrees)
  exact ExplicitInstance.eq_of_entries rfl (heq_of_eq same) HEq.rfl

theorem Instance.explicitCounted_visits (problem : Instance)
    (parent : Fin problem.count → Counted (Option (Fin problem.count)))
    (agrees : ∀ i, (parent i).value = problem.graph.parent i) (cap : Nat)
    (limit : ∀ i, (parent i).visits ≤ cap) :
    (problem.explicitCounted parent agrees).visits ≤ problem.count * (cap + 6) + 7 := by
  have work := Counted.map_visits parent (Counted.finRange problem.count).value cap (fun i _ => limit i)
  rw [Counted.finRange_value, List.length_finRange] at work
  simp only [explicitCounted, Counted.finRange_visits, Counted.finRange_value, Nat.mul_add] at work ⊢
  rw [Nat.mul_comm 4 problem.count]
  omega

/-!
# Parsing the declared graph and ties

Name fields are checked against the supplied alphabet. A missing parent
or an observational regime has one specified padding pattern. The parser
checks it as data. The graph checks below audit every declared vertex and
exclude loops, children of children, and branching. Only these checks
turn unchecked parent entries into an explicit instance.
-/

private def parentCodec (count : Nat) : Codec (Option (Fin count)) :=
  ((Codec.fixedZero (nameWidth count)).sum (nameCodec count)).relabel
    (fun entry => match entry with | .inl () => none | .inr node => some node)
    (fun entry => match entry with | none => .inl () | some node => .inr node)
    (by intro entry; cases entry <;> rfl)
    (by intro entry; cases entry with | inl u => cases u; rfl | inr i => rfl)

private theorem parentCodec_encode {count : Nat} (entry : Option (Fin count)) :
    (parentCodec count).encode entry = parentBits entry := by cases entry <;> rfl

private def experimentCodec (count : Nat) : Codec (Experiment count) :=
  ((Codec.fixedZero (nameWidth count + 1)).sum (Codec.bit.product (nameCodec count))).relabel
    (fun entry => match entry with | .inl () => .observe | .inr (value, node) => .set node value)
    (fun entry => match entry with | .observe => .inl () | .set node value => .inr (value, node))
    (by intro entry; cases entry <;> rfl)
    (by intro entry; cases entry with | inl u => cases u; rfl | inr i => rfl)

private theorem experimentCodec_encode {count : Nat} (entry : Experiment count) :
    (experimentCodec count).encode entry = experimentBits entry := by cases entry <;> rfl

private def literalCodec (count : Nat) : Codec (Literal count) :=
  (Codec.bit.product (nameCodec count)).relabel
    (fun (value, node) => ⟨node, value⟩) (fun event => (event.value, event.node))
    (fun _ => rfl) (fun _ => rfl)

private def tieCodec (count : Nat) : Codec (Tie count) :=
  ((experimentCodec count).product (literalCodec count)).product (literalCodec count)
    |>.relabel (fun ((experiment, left), right) => ⟨experiment, left, right⟩)
      (fun tie => ((tie.experiment, tie.left), tie.right)) (fun _ => rfl) (fun _ => rfl)

private theorem tieCodec_encode {count : Nat} (tie : Tie count) :
    (tieCodec count).encode tie = tieBits tie := by
  change ((experimentCodec count).encode tie.experiment ++ literalBits tie.left) ++ literalBits tie.right = _
  rw [experimentCodec_encode]
  rfl

abbrev ExplicitFields := Σ count : Nat, List (Option (Fin count)) × List (Tie count)

private def fieldsCodec : Codec ExplicitFields :=
  Codec.unary.sigma fun count => (parentCodec count).sequence.product (tieCodec count).sequence

private def ExplicitInstance.fields (problem : ExplicitInstance) : ExplicitFields :=
  ⟨problem.count, (problem.parents, problem.ties)⟩

private theorem ExplicitInstance.fields_encode (problem : ExplicitInstance) :
    fieldsCodec.encode problem.fields = problem.encode := by
  change (List.replicate problem.count true ++ [false]) ++
    (sequence (parentCodec problem.count).encode problem.parents ++
      sequence (tieCodec problem.count).encode problem.ties) = _
  have parentSame : (parentCodec problem.count).encode = parentBits := funext parentCodec_encode
  have tieSame : (tieCodec problem.count).encode = tieBits := funext tieCodec_encode
  rw [parentSame, tieSame, List.append_assoc]
  rfl

private def checkParent (parent : Fin n → Option (Fin n)) (child : Fin n) : Bool :=
  match parent child with
  | none => true
  | some source =>
    decide (source.val < child.val) && decide (parent source = none) &&
      (List.finRange n).all fun other => decide (parent other = some source → other = child)

private theorem checkedParent {parent : Fin n → Option (Fin n)} {child source : Fin n}
    (checked : checkParent parent child = true) (found : parent child = some source) :
    source.val < child.val ∧ parent source = none ∧ ∀ other, parent other = some source → other = child := by
  simp only [checkParent, found, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact ⟨checked.1.1, checked.1.2, fun other => checked.2 other (List.mem_finRange other)⟩

private def readParent (entries : List (Option (Fin n))) (length : entries.length = n)
    (index : Fin n) : Counted (Option (Fin n)) :=
  Counted.get entries ⟨index.val, length.symm ▸ index.isLt⟩

private theorem readParent_value (entries : List (Option (Fin n))) (length : entries.length = n) (index : Fin n) :
    (readParent entries length index).value = parentAt entries length index :=
  Counted.get_value ..

private theorem readParent_visits (entries : List (Option (Fin n))) (length : entries.length = n) (index : Fin n) :
    (readParent entries length index).visits ≤ n := by
  unfold readParent
  rw [Counted.get_visits]
  exact index.isLt

/-- Parent access for a compiled matching uses the concrete input list. -/
def ExplicitInstance.readParent (problem : ExplicitInstance) (index : Fin problem.count) :
    Counted (Option (Fin problem.count)) :=
  QualitativeTies.readParent problem.parents problem.parentCount index

theorem ExplicitInstance.readParent_value (problem : ExplicitInstance) (index : Fin problem.count) :
    (problem.readParent index).value = problem.toInstance.graph.parent index :=
  QualitativeTies.readParent_value _ _ _

theorem ExplicitInstance.readParent_visits (problem : ExplicitInstance) (index : Fin problem.count) :
    (problem.readParent index).visits ≤ problem.count :=
  QualitativeTies.readParent_visits _ _ _

private def checkParentCounted (parent : Fin n → Counted (Option (Fin n))) (vertices : List (Fin n))
    (child : Fin n) : Counted Bool :=
  let lookup := parent child
  match lookup.value with
  | none => ⟨true, lookup.visits + 1⟩
  | some source =>
    let root := parent source
    let unique := Counted.all (fun other =>
      let assigned := parent other
      ⟨decide (assigned.value = some source → other = child), assigned.visits + 4⟩) vertices
    ⟨decide (source.val < child.val) && decide (root.value = none) && unique.value,
      lookup.visits + root.visits + unique.visits + 6⟩

private theorem checkParentCounted_value (parent : Fin n → Counted (Option (Fin n))) (child : Fin n) :
    (checkParentCounted parent (List.finRange n) child).value = checkParent (fun i => (parent i).value) child := by
  cases found : (parent child).value <;> simp only [checkParentCounted, checkParent, found, Counted.all_value]

private theorem checkParentCounted_visits (parent : Fin n → Counted (Option (Fin n))) (child : Fin n)
    (lookups : ∀ i, (parent i).visits ≤ n) :
    (checkParentCounted parent (List.finRange n) child).visits ≤ 2 * n + n * (n + 6) + 7 := by
  have first := lookups child
  cases found : (parent child).value with
  | none => simp only [checkParentCounted, found]; omega
  | some source =>
    have root := lookups source
    have unique := Counted.all_visits (fun other : Fin n =>
      let assigned := parent other
      ⟨decide (assigned.value = some source → other = child), assigned.visits + 4⟩)
        (List.finRange n) (n + 4) (fun other _ => Nat.add_le_add_right (lookups other) 4)
    simp only [List.length_finRange, show n + 4 + 2 = n + 6 by omega] at unique
    simp only [checkParentCounted, found]
    omega

private def validateCounted (data : ExplicitFields) : Counted (Option ExplicitInstance) :=
  let size := Counted.length data.2.1
  if same : size.value = data.1 then
    let length := (Counted.length_value _).symm.trans same
    let parent := readParent data.2.1 length
    let vertices := List.finRange data.1
    let checks := Counted.all (checkParentCounted parent vertices) vertices
    if checked : checks.value = true then
      have oldCheck : vertices.all (checkParent (parentAt data.2.1 length)) = true := by
        have projected : checks.value = vertices.all (checkParent (parentAt data.2.1 length)) := by
          rw [Counted.all_value]
          have one : (fun child => (checkParentCounted parent vertices child).value) =
              checkParent (parentAt data.2.1 length) := by
            funext child
            rw [checkParentCounted_value]
            congr 1
            funext i
            exact readParent_value _ _ _
          rw [one]
        exact projected.symm.trans checked
      let verifies (child : Fin data.1) := List.all_eq_true.mp oldCheck child (List.mem_finRange child)
      let problem : ExplicitInstance := {
        count := data.1
        parents := data.2.1
        parentCount := length
        ties := data.2.2
        parentEarlier := fun {child} {_} found => (checkedParent (verifies child) found).1
        parentRoot := fun {child} {_} found => (checkedParent (verifies child) found).2.1
        uniqueChild := fun {left} {_} {_} first second =>
          ((checkedParent (verifies left) first).2.2 _ second).symm
      }
      ⟨some problem, size.visits + 4 * data.1 + checks.visits + 9⟩
    else ⟨none, size.visits + 4 * data.1 + checks.visits + 9⟩
  else ⟨none, size.visits + 3⟩

private def validateFields (data : ExplicitFields) : Option ExplicitInstance := (validateCounted data).value

private theorem validateFields_fields (problem : ExplicitInstance) :
    validateFields problem.fields = some problem := by
  unfold validateFields validateCounted ExplicitInstance.fields
  dsimp only
  have countChecked : (Counted.length problem.parents).value = problem.count :=
    (Counted.length_value _).trans problem.parentCount
  rw [dif_pos countChecked]
  have checked : (List.finRange problem.count).all (checkParent (parentAt problem.parents problem.parentCount)) = true := by
    apply List.all_eq_true.mpr
    intro child _
    unfold checkParent
    split
    · rfl
    · rename_i source found
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨problem.parentEarlier found, problem.parentRoot found⟩,
        fun other _ same => problem.uniqueChild same found⟩
  have scanned : (Counted.all (checkParentCounted (readParent problem.parents problem.parentCount)
      (List.finRange problem.count)) (List.finRange problem.count)).value = true := by
    rw [Counted.all_value]
    have same : (fun child => (checkParentCounted (readParent problem.parents problem.parentCount)
        (List.finRange problem.count) child).value) =
        checkParent (parentAt problem.parents problem.parentCount) := by
      funext child
      rw [checkParentCounted_value]
      congr 1
      funext i
      exact readParent_value _ _ _
    rw [same]
    exact checked
  rw [dif_pos scanned]

private theorem validateFields_some (data : ExplicitFields) (problem : ExplicitInstance)
    (found : validateFields data = some problem) : data = problem.fields := by
  unfold validateFields validateCounted at found
  dsimp only at found
  split at found
  · split at found
    · cases found
      cases data
      rfl
    · cases found
  · cases found

/-- Complete decoding shares the parser result with the validator.
A valid prefix with a nonempty suffix is rejected before validation. -/
def ExplicitInstance.decodeCounted (input : Bits) : Counted (Option ExplicitInstance) :=
  let parsed := fieldsCodec.read input
  match parsed.complete with
  | none => ⟨none, parsed.visits + 3⟩
  | some data =>
    let validated := validateCounted data
    ⟨validated.value, parsed.visits + validated.visits + 3⟩

def ExplicitInstance.decode (input : Bits) : Option ExplicitInstance := (decodeCounted input).value

private theorem ExplicitInstance.decode_eq_bind (input : Bits) :
    decode input = (fieldsCodec.decode input).bind validateFields := by
  change (decodeCounted input).value = ((fieldsCodec.read input).complete).bind validateFields
  cases found : (fieldsCodec.read input).complete <;> simp only [decodeCounted, found,
    Option.bind_none, Option.bind_some, validateFields]


theorem ExplicitInstance.decode_iff (input : Bits) (problem : ExplicitInstance) :
    decode input = some problem ↔ input = problem.encode := by
  constructor
  · intro success
    rw [decode_eq_bind] at success
    cases parsed : fieldsCodec.decode input with
    | none => rw [parsed, Option.bind_none] at success; cases success
    | some data =>
      rw [parsed, Option.bind_some] at success
      rw [(fieldsCodec.decode_iff input data).mp parsed, validateFields_some data problem success, fields_encode]
  · intro same
    rw [decode_eq_bind]
    rw [(fieldsCodec.decode_iff _ _).mpr (same.trans problem.fields_encode.symm), Option.bind_some, validateFields_fields]

@[simp] theorem ExplicitInstance.decode_encode (problem : ExplicitInstance) :
    decode problem.encode = some problem := (decode_iff _ _).mpr rfl


private theorem fieldsCodec_visits (input : Bits) :
    (fieldsCodec.read input).visits ≤ (3 * nameReserve input.length + 53) * input.length + 13 := by
  let nameWork := nameReserve input.length
  have bodyCost (count : Nat) (fits : count ≤ input.length) :
      ((parentCodec count).sequence.product (tieCodec count).sequence).read.Pays (3 * nameWork + 51) 7 := by
    have nameCost : (nameCodec count).read.Pays 2 nameWork := nameCodec_pays _ _ fits
    have paddingCost : (Codec.fixedZero (nameWidth count)).read.Pays 2 nameWork :=
      (Reader.zeros_pays _).raise (Nat.le_refl _) (by unfold nameWork nameReserve; omega)
    have parentCost : (parentCodec count).read.Pays 2 (nameWork + 9) := by
      exact Codec.relabel_pays _ _ _ _ _ (Codec.sum_pays _ _ paddingCost nameCost (by decide))
    have bitCost : Codec.bit.read.Pays 2 1 := Reader.bit_pays.raise (by decide) (Nat.le_refl _)
    have literalBody : (Codec.bit.product (nameCodec count)).read.Pays 2 (nameWork + 6) :=
      (Codec.product_pays _ _ bitCost nameCost).raise (Nat.le_refl _) (by omega)
    have literalCost : (literalCodec count).read.Pays 2 (nameWork + 9) :=
      Codec.relabel_pays _ _ _ _ _ literalBody
    have observeCost : (Codec.fixedZero (nameWidth count + 1)).read.Pays 2 (nameWork + 6) :=
      (Reader.zeros_pays _).raise (Nat.le_refl _) (by omega)
    have experimentCost : (experimentCodec count).read.Pays 2 (nameWork + 15) :=
      Codec.relabel_pays _ _ _ _ _ (Codec.sum_pays _ _ observeCost literalBody (by decide))
    have tieBound : (tieCodec count).read.Pays 2
        (nameWork + 15 + (nameWork + 9) + 5 + (nameWork + 9) + 5 + 3) :=
      Codec.relabel_pays _ _ _ _ _
      (Codec.product_pays _ _ (Codec.product_pays _ _ experimentCost literalCost) literalCost)
    have tieCost : (tieCodec count).read.Pays 2 (3 * nameWork + 46) :=
      tieBound.raise (Nat.le_refl _) (by omega)
    have parents := Reader.sequence_pays _ _ _ parentCost
    have ties := Reader.sequence_pays _ _ _ tieCost
    have parentsAtRate : (parentCodec count).sequence.read.Pays (3 * nameWork + 51) 1 :=
      parents.raise (by omega) (Nat.le_refl _)
    have tiesAtRate : (tieCodec count).sequence.read.Pays (3 * nameWork + 51) 1 :=
      ties.raise (by omega) (Nat.le_refl _)
    exact Codec.product_pays _ _ parentsAtRate tiesAtRate
  have paid := Codec.unary_sigma_visits _ input _ _ bodyCost
  unfold fieldsCodec
  change _ ≤ (3 * nameWork + 53) * input.length + 13
  simp only [Nat.add_mul] at paid ⊢
  omega

private theorem parentList_le_encoding (parents : List (Option (Fin n))) :
    parents.length ≤ (sequence parentBits parents).length := by
  induction parents with
  | nil => simp
  | cons head tail ih =>
    simp only [sequence, List.length_cons, List.length_append]
    omega

private theorem fieldsCodec_decodedSize (input : Bits) (data : ExplicitFields)
    (found : fieldsCodec.decode input = some data) : data.1 ≤ input.length ∧ data.2.1.length ≤ input.length := by
  have source := (fieldsCodec.decode_iff _ _).mp found
  have parents : (parentCodec data.1).encode = parentBits := funext parentCodec_encode
  change input = (List.replicate data.1 true ++ [false]) ++
    (sequence (parentCodec data.1).encode data.2.1 ++ sequence (tieCodec data.1).encode data.2.2) at source
  rw [parents] at source
  have size := congrArg List.length source
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at size
  have parentBound := parentList_le_encoding data.2.1
  exact ⟨by omega, by omega⟩

private def checkBound (vertices : Nat) : Nat :=
  1 + vertices * (2 * vertices + vertices * (vertices + 6) + 9)

private theorem validateCounted_visits (data : ExplicitFields) (bound : Nat)
    (countFits : data.1 ≤ bound) (listFits : data.2.1.length ≤ bound) :
    (validateCounted data).visits ≤ bound + 1 + 4 * bound + checkBound bound + 9 := by
  let size := Counted.length data.2.1
  have measuredSize : size.visits ≤ bound + 1 := by
    rw [Counted.length_visits]
    exact Nat.add_le_add_right listFits _
  unfold validateCounted
  dsimp only
  by_cases same : size.value = data.1
  · have rawSame : (Counted.length data.2.1).value = data.1 := same
    rw [dif_pos rawSame]
    let length := (Counted.length_value data.2.1).symm.trans same
    let vertices := List.finRange data.1
    let checker := checkParentCounted (readParent data.2.1 length) vertices
    have scan := Counted.all_visits checker vertices (2 * data.1 + data.1 * (data.1 + 6) + 7)
      (fun vertex _ => checkParentCounted_visits _ vertex (readParent_visits data.2.1 length))
    have scanBound : (Counted.all checker vertices).visits ≤ checkBound bound := by
      have lengthVertices : vertices.length = data.1 := List.length_finRange
      rw [lengthVertices] at scan
      refine Nat.le_trans scan ?_
      unfold checkBound
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul countFits
      have increment := Nat.mul_le_mul countFits (Nat.add_le_add_right countFits 6)
      have linear := Nat.mul_le_mul_left 2 countFits
      omega
    have vertexCost := Nat.mul_le_mul_left 4 countFits
    split <;> change size.visits + 4 * data.1 + (Counted.all checker vertices).visits + 9 ≤ _
    all_goals omega
  · have rawDifferent : ¬ (Counted.length data.2.1).value = data.1 := same
    rw [dif_neg rawDifferent]
    change size.visits + 3 ≤ _
    omega

/-- A polynomial in the number of supplied bits. The declaration bound
also applies to the graph part of a syntactically valid but invalid matching. -/
def ExplicitInstance.decodeVisitBound (bits : Nat) : Nat :=
  (3 * nameReserve bits + 53) * bits + 13 + (bits + 1 + 4 * bits + checkBound bits + 9) + 3

/-- Both the visit bound for a failed raw parse and the bound for a failed
graph check use the original number of bits. The graph check cannot start
with a large unchecked binary declaration. A successful syntactic read has
already consumed one header bit per vertex and one tag per parent entry. -/
theorem ExplicitInstance.decodeCounted_visits (input : Bits) :
    (decodeCounted input).visits ≤ decodeVisitBound input.length := by
  unfold decodeVisitBound
  have parsedCost := fieldsCodec_visits input
  unfold decodeCounted
  dsimp only
  cases found : (fieldsCodec.read input).complete with
  | none =>
    change (fieldsCodec.read input).visits + 3 ≤ _
    omega
  | some data =>
    change (fieldsCodec.read input).visits + (validateCounted data).visits + 3 ≤ _
    obtain ⟨countFits, listFits⟩ := fieldsCodec_decodedSize input data found
    exact Nat.add_le_add_right (Nat.add_le_add parsedCost (validateCounted_visits data _ countFits listFits)) _


private def writeParent : Option (Fin n) → Writer.Write
  | none => Writer.cons false (Writer.replicate (nameWidth n) false)
  | some index => Writer.cons true (Writer.nameField index)

private def writeExperiment : Experiment n → Writer.Write
  | .observe => Writer.cons false (Writer.cons false (Writer.replicate (nameWidth n) false))
  | .set node value => Writer.cons true (Writer.cons value (Writer.nameField node))

private def writeLiteral (event : Literal n) : Writer.Write := Writer.cons event.value (Writer.nameField event.node)

private def writeTie (tie : Tie n) : Writer.Write :=
  Writer.join (Writer.join (writeExperiment tie.experiment) (writeLiteral tie.left)) (writeLiteral tie.right)

private theorem writeParent_value (entry : Option (Fin n)) : (writeParent entry).value = parentBits entry := by
  cases entry <;> simp only [writeParent, parentBits, padName, Writer.cons, Writer.replicate_value, Writer.nameField_value]

private theorem writeExperiment_value (entry : Experiment n) : (writeExperiment entry).value = experimentBits entry := by
  cases entry <;> simp only [writeExperiment, experimentBits, padName, Writer.cons, Writer.replicate_value, Writer.nameField_value]

private theorem writeLiteral_value (event : Literal n) : (writeLiteral event).value = literalBits event := by
  simp only [writeLiteral, Writer.cons, Writer.nameField_value, literalBits]

private theorem writeTie_value (tie : Tie n) : (writeTie tie).value = tieBits tie := by
  simp only [writeTie, Writer.join_value, writeExperiment_value, writeLiteral_value, tieBits]

private theorem writeParent_linear (entry : Option (Fin n)) : (writeParent entry).Linear 5 := by
  cases entry with
  | none => exact Writer.cons_linear _ ((Writer.replicate_linear _ _).raise (by decide)) (by decide)
  | some index => exact Writer.cons_linear _ (Writer.nameField_linear index) (by decide)

private theorem writeExperiment_linear (entry : Experiment n) : (writeExperiment entry).Linear 5 := by
  cases entry with
  | observe =>
    exact Writer.cons_linear _ (Writer.cons_linear _ ((Writer.replicate_linear _ _).raise (by decide)) (by decide)) (by decide)
  | set node value =>
    exact Writer.cons_linear _ (Writer.cons_linear _ (Writer.nameField_linear node) (by decide)) (by decide)

private theorem writeLiteral_linear (event : Literal n) : (writeLiteral event).Linear 5 :=
  Writer.cons_linear _ (Writer.nameField_linear event.node) (by decide)

private theorem writeTie_linear (tie : Tie n) : (writeTie tie).Linear 32 := by
  have first := Writer.join_linear (writeExperiment_linear tie.experiment) (writeLiteral_linear tie.left)
  have last := (writeLiteral_linear tie.right).raise (show 5 ≤ 14 by decide)
  exact Writer.join_linear first last

def ExplicitInstance.encodeCounted (problem : ExplicitInstance) : Writer.Write :=
  Writer.join (Writer.replicate problem.count true)
    (Writer.cons false (Writer.join (Writer.sequence writeParent problem.parents) (Writer.sequence writeTie problem.ties)))

theorem ExplicitInstance.encodeCounted_value (problem : ExplicitInstance) :
    (problem.encodeCounted).value = problem.encode := by
  unfold encodeCounted encode
  simp only [Writer.join_value, Writer.replicate_value, Writer.cons, Writer.sequence_value,
    writeParent_value, writeTie_value]

theorem ExplicitInstance.encodeCounted_visits (problem : ExplicitInstance) :
    (problem.encodeCounted).visits ≤ 156 * (problem.encode.length + 1) := by
  have parents := Writer.sequence_linear_of_fields writeParent problem.parents 5 (fun entry _ => writeParent_linear entry)
  have ties := Writer.sequence_linear_of_fields writeTie problem.ties 32 (fun tie _ => writeTie_linear tie)
  have body := Writer.join_linear (parents.raise (show 9 ≤ 36 by decide)) ties
  have header := (Writer.replicate_linear problem.count true).raise (show 1 ≤ 76 by decide)
  have paid := Writer.join_linear header (Writer.cons_linear false body (by decide))
  change problem.encodeCounted.Linear 156 at paid
  unfold Counted.Linear at paid
  rw [encodeCounted_value] at paid
  exact paid

/-- Emitting the unary declaration pays for every declared name even
when that name has no other occurrence in the output. -/
theorem ExplicitInstance.encodeCounted_declared (problem : ExplicitInstance) :
    problem.count ≤ (problem.encodeCounted).visits := by
  simp only [encodeCounted, Writer.join_visits, Writer.replicate_visits]
  omega

end Thesis.Causality.QualitativeTies
