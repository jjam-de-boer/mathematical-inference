import Thesis.Probability.CountedList
import Thesis.Probability.ElementaryRationalEquations

namespace Thesis.Probability.RationalCircuit
open SignedRatio

/-!
# Acyclic, shared arithmetic gates

Each gate uses earlier register indices. The output register is fresh and
is introduced exactly once. A square, for example, puts the same register
on both inputs of one multiplication gate. Compiling this circuit to
elementary rational equations creates one equation per gate, so it never
copies a previously constructed arithmetic expression.
-/

inductive Gate (V : Type) where
  | zero
  | one
  | neg (input : V)
  | add (left right : V)
  | mul (left right : V)

def Gate.evaluate (gate : Gate V) (value : V → SignedRatio) : SignedRatio :=
  match gate with
  | .zero => .zero
  | .one => .one
  | .neg a => (value a).neg
  | .add a b => (value a).add (value b)
  | .mul a b => (value a).mul (value b)

theorem Gate.evaluate_congr (gate : Gate V) {a b : V → SignedRatio} (same : ∀ i, (a i).Equiv (b i)) :
    (gate.evaluate a).Equiv (gate.evaluate b) := by
  cases gate with
  | zero => exact equiv_refl _
  | one => exact equiv_refl _
  | neg a => exact neg_congr (same a)
  | add a b => exact add_congr (same a) (same b)
  | mul a b => exact mul_congr (same a) (same b)

def Gate.equation (gate : Gate V) (rename : V → W) (output : W) : RationalEquation W :=
  match gate with
  | .zero => .zero output
  | .one => .one output
  | .neg a => .negative (rename a) output
  | .add a b => .add (rename a) (rename b) output
  | .mul a b => .multiply (rename a) (rename b) output

theorem Gate.equation_holds (gate : Gate V) (rename : V → W) (output : W) (assignment : W → SignedRatio) :
    (gate.equation rename output).holds assignment ↔
      (assignment output).Equiv (gate.evaluate (assignment ∘ rename)) := by
  cases gate <;> rfl

/-- A circuit extends the input prefix by adding one well-scoped gate at a
time. The input register names remain valid at every stage. -/
inductive Circuit (inputs : Nat) : Nat → Type where
  | empty : Circuit inputs inputs
  | push {width : Nat} (before : Circuit inputs width) (gate : Gate (Fin width)) : Circuit inputs (width + 1)

namespace Circuit

def gates : Circuit inputs width → Nat
  | .empty => 0
  | .push before _ => before.gates + 1

theorem width_eq (code : Circuit inputs width) : width = inputs + code.gates := by
  induction code with
  | empty => rfl
  | push before gate ih => simp only [gates]; omega

theorem inputs_le (code : Circuit inputs width) : inputs ≤ width := by
  rw [code.width_eq]
  exact Nat.le_add_right _ _

def input (code : Circuit inputs width) (name : Fin inputs) : Fin width := name.castLE code.inputs_le

def append (before : Circuit inputs middle) : Circuit middle width → Circuit inputs width
  | .empty => before
  | .push code gate => .push (append before code) gate

/-- An append performs one copy per suffix gate and one end test.
The earlier circuit is shared when the suffix is exhausted. -/
def appendCounted (before : Circuit inputs middle) :
    Circuit middle width → BitStream.Counted (Circuit inputs width)
  | .empty => ⟨before, 1⟩
  | .push code gate =>
    let tail := appendCounted before code
    ⟨.push tail.value gate, tail.visits + 1⟩

theorem appendCounted_value (before : Circuit inputs middle) (after : Circuit middle width) :
    (appendCounted before after).value = before.append after := by
  induction after with
  | empty => rfl
  | push code gate ih => simp only [appendCounted, append, ih]

theorem appendCounted_visits (before : Circuit inputs middle) (after : Circuit middle width) :
    (appendCounted before after).visits = after.gates + 1 := by
  induction after with
  | empty => rfl
  | push code gate ih => simp only [appendCounted, gates, ih]

theorem gates_append (before : Circuit inputs middle) (after : Circuit middle width) :
    (before.append after).gates = before.gates + after.gates := by
  induction after with
  | empty => simp [append, gates]
  | push code gate ih => simp [append, gates, ih, Nat.add_assoc]

private def extendValue (values : Fin width → SignedRatio) (next : SignedRatio) (index : Fin (width + 1)) : SignedRatio :=
  if old : index.val < width then values ⟨index.val, old⟩ else next

def evaluate : (code : Circuit inputs width) → (Fin inputs → SignedRatio) → Fin width → SignedRatio
  | .empty, values => values
  | .push code gate, values =>
    let earlier := code.evaluate values
    extendValue earlier (gate.evaluate earlier)

theorem evaluate_push_old (code : Circuit inputs width) (gate : Gate (Fin width))
    (values : Fin inputs → SignedRatio) (i : Fin width) :
    (code.push gate).evaluate values i.castSucc = code.evaluate values i := by
  simp [evaluate, extendValue, i.isLt]

theorem evaluate_push_new (code : Circuit inputs width) (gate : Gate (Fin width)) (values : Fin inputs → SignedRatio) :
    (code.push gate).evaluate values (Fin.last width) = gate.evaluate (code.evaluate values) := by
  simp [evaluate, extendValue]

theorem evaluate_input (code : Circuit inputs width) (values : Fin inputs → SignedRatio) (i : Fin inputs) :
    code.evaluate values (code.input i) = values i := by
  induction code with
  | empty => rfl
  | push before gate ih =>
    have same : (before.push gate).input i = (before.input i).castSucc := Fin.ext rfl
    rw [same, evaluate_push_old, ih]

theorem evaluate_append (before : Circuit inputs middle) (after : Circuit middle width) (values : Fin inputs → SignedRatio) :
    (before.append after).evaluate values = after.evaluate (before.evaluate values) := by
  induction after with
  | empty => rfl
  | push code gate ih => simp only [append, evaluate, ih]

theorem input_append (before : Circuit inputs middle) (after : Circuit middle width) (i : Fin inputs) :
    (before.append after).input i = after.input (before.input i) := Fin.ext rfl

/-- Instructions are emitted from newest to oldest. Satisfaction is a
conjunction, so equation order has no semantic effect. Names are mapped
directly into the final namespace without equation substitution. -/
def equations (code : Circuit inputs width) (rename : Fin width → Fin size) : List (RationalEquation (Fin size)) :=
  match code with
  | .empty => []
  | .push before gate =>
    let old := fun i => rename i.castSucc
    gate.equation old (rename (Fin.last _)) :: before.equations old

theorem equations_length (code : Circuit inputs width) (rename : Fin width → Fin size) :
    (code.equations rename).length = code.gates := by
  induction code with
  | empty => rfl
  | push before gate ih => simp [equations, gates, ih]

/-- Emit references directly in the final alphabet. Earlier gates can
reuse the same numerical indices, so the recursive call only changes
the erased proof that they fit. -/
def equationsCounted (code : Circuit inputs width) (fits : width ≤ size) :
    BitStream.Counted (List (RationalEquation (Fin size))) :=
  match code with
  | .empty => ⟨[], 1⟩
  | .push before gate =>
    let earlier := equationsCounted before (Nat.le_trans (Nat.le_succ _) fits)
    let equation := gate.equation (fun i => i.castLE (Nat.le_trans (Nat.le_succ _) fits))
      ((Fin.last _).castLE fits)
    ⟨equation :: earlier.value, earlier.visits + 8⟩

theorem equationsCounted_value (code : Circuit inputs width) (fits : width ≤ size) :
    (equationsCounted code fits).value = code.equations (fun i => i.castLE fits) := by
  induction code with
  | empty => rfl
  | push before gate ih =>
    simp only [equationsCounted, equations, ih]
    rfl

theorem equationsCounted_visits (code : Circuit inputs width) (fits : width ≤ size) :
    (equationsCounted code fits).visits = 8 * code.gates + 1 := by
  induction code with
  | empty => rfl
  | push before gate ih =>
    simp only [equationsCounted, ih, gates, Nat.mul_succ]

/-- Charge the linear traversal and up to three register names in each
equation. Each name passes through at most one cast per enclosing gate.
This accounting follows the recursion used by `equations`, including the
output register and the case where no previous register is referenced. -/
def equationVisits : Circuit inputs width → Nat → Nat
  | .empty, _ => 0
  | .push before _, depth => 4 * (depth + 1) + equationVisits before (depth + 1)

theorem equationVisits_bound (code : Circuit inputs width) (depth : Nat) :
    code.equationVisits depth ≤ 4 * code.gates * (depth + code.gates + 1) := by
  induction code generalizing depth with
  | empty => simp [equationVisits, gates]
  | push before gate ih =>
    simp only [equationVisits, gates]
    have names := ih (depth + 1)
    have indexBound : depth + 1 ≤ depth + (before.gates + 1) + 1 := by omega
    have newer := Nat.mul_le_mul_left 4 indexBound
    have same : depth + 1 + before.gates + 1 = depth + (before.gates + 1) + 1 := by omega
    rw [same] at names
    rw [Nat.mul_add 4 before.gates 1, Nat.add_mul, Nat.mul_one]
    exact Nat.le_trans (Nat.add_le_add newer names) (by rw [Nat.add_comm]; exact Nat.le_refl _)

/-- Any satisfying assignment must agree with forward evaluation on all
registers. In the other direction, these register equalities guarantee
every equation. Both statements use cross-multiplication equivalence. -/
theorem equations_correct (code : Circuit inputs width) (rename : Fin width → Fin size)
    (values : Fin size → SignedRatio) :
    (∀ eq ∈ code.equations rename, eq.holds values) ↔
      ∀ i, (values (rename i)).Equiv (code.evaluate (fun j => values (rename (code.input j))) i) := by
  induction code with
  | empty => simp [equations, evaluate, input, equiv_refl]
  | @push width before gate ih =>
    let old := fun i : Fin width => rename i.castSucc
    let original := fun i => values (old (before.input i))
    have originalEq : (fun i => values (rename ((before.push gate).input i))) = original := by
      funext i
      rfl
    rw [originalEq]
    constructor
    · intro valid index
      have earlier := (ih old).mp (fun eq mem => valid eq (List.mem_cons_of_mem _ mem))
      refine Fin.lastCases ?_ (fun i => ?_) index
      · rw [evaluate_push_new]
        have newest := (gate.equation_holds old _ values).mp (valid _ List.mem_cons_self)
        exact equiv_trans newest (gate.evaluate_congr earlier)
      · rw [evaluate_push_old]
        exact earlier i
    · intro accepted eq member
      have earlier (i : Fin width) : (values (old i)).Equiv (before.evaluate original i) := by
        have comparable := accepted i.castSucc
        rwa [evaluate_push_old] at comparable
      rcases List.mem_cons.mp member with head | tail
      · subst eq
        apply (gate.equation_holds old _ values).mpr
        have newest := accepted (Fin.last width)
        rw [evaluate_push_new] at newest
        exact equiv_trans newest (equiv_symm (gate.evaluate_congr earlier))
      · exact (ih old).mpr earlier eq tail

end Circuit

end Thesis.Probability.RationalCircuit
