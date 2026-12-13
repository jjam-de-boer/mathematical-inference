import Thesis.Probability.BinaryWordExecution

/-!
# Fixed arithmetic formulas evaluated on binary words

Frontier queries use fixed arithmetic formulas with a handful of input
fields, repeated at most once per candidate clique width. Each node is
executed by the existing binary addition, subtraction or multiplication
loop. Bounds count the actual intermediate widths even when multiplication
or input padding leaves high zero digits.
-/

namespace Thesis.Probability.BitStream.BinaryWord

/-- The saturating subtraction loop writes at most one digit per visited
column, and returns the empty word on underflow. -/
theorem borrowSubtract_length (borrow : Bool) (left right : Bits) :
    (borrowSubtract borrow left right).value.1.length = max left.length right.length := by
  match left, right with
  | [], [] => rw [borrowSubtract]; rfl
  | a::left, [] =>
    rw [borrowSubtract, List.length_cons, borrowSubtract_length]
    simp
  | [], b::right =>
    rw [borrowSubtract, List.length_cons, borrowSubtract_length]
    simp
  | a::left, b::right =>
    rw [borrowSubtract, List.length_cons, borrowSubtract_length]
    simp only [List.length_cons]
    omega
termination_by left.length + right.length

theorem subtract_length (left right : Bits) :
    (subtract left right).value.length ≤ max left.length right.length := by
  let out := (borrowSubtract false left right).value
  change (if out.2 then ([] : Bits) else out.1).length ≤ max left.length right.length
  split
  · exact Nat.zero_le _
  · exact Nat.le_of_eq (borrowSubtract_length false left right)

/-- Unsigned arithmetic formulas whose leaves are given input fields or
fixed constants. Subtraction is truncated at zero, as on natural numbers. -/
inductive Formula (inputs : Nat) where
  | input : Fin inputs → Formula inputs
  | literal : Nat → Formula inputs
  | plus : Formula inputs → Formula inputs → Formula inputs
  | minus : Formula inputs → Formula inputs → Formula inputs
  | times : Formula inputs → Formula inputs → Formula inputs

namespace Formula

def value (arguments : Fin inputs → Nat) : Formula inputs → Nat
  | .input i => arguments i
  | .literal v => v
  | .plus a b => value arguments a + value arguments b
  | .minus a b => value arguments a - value arguments b
  | .times a b => value arguments a * value arguments b

/-- Each child is evaluated by the same measured evaluator. The parent
then visits the two resulting words using the indicated scalar loop. -/
def execute (arguments : Fin inputs → Bits) : Formula inputs → Counted Bits
  | .input i => ⟨arguments i,1⟩
  | .literal v => BinaryNatural.encodeCounted v
  | .plus a b =>
    let x := execute arguments a
    let y := execute arguments b
    let out := add false x.value y.value
    ⟨out.value,x.visits+y.visits+out.visits+1⟩
  | .minus a b =>
    let x := execute arguments a
    let y := execute arguments b
    let out := subtract x.value y.value
    ⟨out.value,x.visits+y.visits+out.visits+1⟩
  | .times a b =>
    let x := execute arguments a
    let y := execute arguments b
    let out := multiply x.value y.value
    ⟨out.value,x.visits+y.visits+out.visits+1⟩

theorem execute_value (arguments : Fin inputs → Bits) (term : Formula inputs) :
    BinaryNatural.decode (execute arguments term).value = value (fun i => BinaryNatural.decode (arguments i)) term := by
  induction term with
  | input i => rfl
  | literal v => simp only [execute,value,BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode]
  | plus a b first second => simp only [execute,value,add_value,Bool.toNat_false,Nat.zero_add,first,second]
  | minus a b first second => simp only [execute,value,subtract_value,first,second]
  | times a b first second => simp only [execute,value,multiply_value,first,second]

/-- The multiplier depends on the fixed formula. All execution nodes
use widths at most this multiplier times the common input width plus one. -/
def widthFactor : Formula inputs → Nat
  | .input _ => 1
  | .literal v => (BinaryNatural.encode v).length+1
  | .plus a b => a.widthFactor+b.widthFactor+1
  | .minus a b => a.widthFactor+b.widthFactor+1
  | .times a b => 2*a.widthFactor+b.widthFactor+1

def steps : Formula inputs → Nat
  | .input _ | .literal _ => 1
  | .plus a b | .minus a b | .times a b => a.steps+b.steps+2

/-- A common width pays for all padded intermediate values. -/
theorem execute_width (arguments : Fin inputs → Bits) (term : Formula inputs) (L : Nat)
    (bounded : ∀ i, (arguments i).length ≤ L) :
    (term.execute arguments).value.length ≤ term.widthFactor*(L+1) := by
  induction term with
  | input i => simpa [execute,widthFactor] using Nat.le_trans (bounded i) (Nat.le_succ L)
  | literal v =>
    rw [execute,BinaryNatural.encodeCounted_value,widthFactor]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
  | plus a b first second =>
    simp only [execute,widthFactor,add_length,Nat.add_mul,Nat.one_mul]
    have both := Nat.add_le_add first second
    have cap : max (a.execute arguments).value.length (b.execute arguments).value.length ≤
        (a.execute arguments).value.length+(b.execute arguments).value.length := Nat.max_le.mpr
          ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
    omega
  | minus a b first second =>
    have width := subtract_length (a.execute arguments).value (b.execute arguments).value
    simp only [execute,widthFactor,Nat.add_mul,Nat.one_mul]
    have both := Nat.add_le_add first second
    have cap : max (a.execute arguments).value.length (b.execute arguments).value.length ≤
        (a.execute arguments).value.length+(b.execute arguments).value.length := Nat.max_le.mpr
          ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
    omega
  | times a b first second =>
    have width := multiply_length (a.execute arguments).value (b.execute arguments).value
    have both := Nat.add_le_add (Nat.mul_le_mul_left 2 first) second
    simp only [execute,widthFactor,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega

theorem tariff_mono {a b : Nat} (h : a ≤ b) : tariff a ≤ tariff b := by
  unfold tariff
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))

private theorem one_le_tariff (W : Nat) : 1 ≤ tariff W :=
  Nat.mul_pos (by decide : 0 < 100) (Nat.pow_pos (Nat.succ_pos W))

private theorem width_parent (a b L : Nat) :
    a*(L+1) ≤ (a+b+1)*(L+1) ∧ b*(L+1) ≤ (a+b+1)*(L+1) :=
  ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

/-- The returned value and measured work are those of the same
evaluation. For a fixed formula the bound is quadratic in the widest
input field, even when the represented natural number is exponential
in its word length. -/
theorem execute_visits (arguments : Fin inputs → Bits) (term : Formula inputs) (L : Nat)
    (bounded : ∀ i, (arguments i).length ≤ L) :
    (term.execute arguments).visits ≤ term.steps*tariff (term.widthFactor*(L+1)) := by
  induction term with
  | input i =>
    simp only [execute, steps, Nat.one_mul]
    exact one_le_tariff _
  | literal v =>
    rw [execute,BinaryNatural.encodeCounted_visits,steps,Nat.one_mul,widthFactor]
    let a := (BinaryNatural.encode v).length
    let width := (a+1)*(L+1)
    have fit : a+1 ≤ width+1 := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)) (Nat.le_succ _)
    have enlarge : width+1 ≤ (width+1)*(width+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos width)
    change 6*a+1 ≤ 100*(width+1)^2
    rw [Nat.pow_two]
    omega
  | plus a b first second =>
    let W := (a.widthFactor+b.widthFactor+1)*(L+1)
    have cap := width_parent a.widthFactor b.widthFactor L
    have left := Nat.le_trans first (Nat.mul_le_mul_left _ (tariff_mono cap.1))
    have right := Nat.le_trans second (Nat.mul_le_mul_left _ (tariff_mono cap.2))
    have paid := (tariff_covers _ _ W (Nat.le_trans (execute_width arguments a L bounded) cap.1)
      (Nat.le_trans (execute_width arguments b L bounded) cap.2)).1
    have unit : 1 ≤ tariff W := one_le_tariff W
    have bound := Nat.add_le_add (Nat.add_le_add left right) (Nat.add_le_add paid unit)
    simpa only [execute,steps,widthFactor,W,Nat.add_mul,Nat.two_mul,Nat.add_assoc] using bound
  | minus a b first second =>
    let W := (a.widthFactor+b.widthFactor+1)*(L+1)
    have cap := width_parent a.widthFactor b.widthFactor L
    have left := Nat.le_trans first (Nat.mul_le_mul_left _ (tariff_mono cap.1))
    have right := Nat.le_trans second (Nat.mul_le_mul_left _ (tariff_mono cap.2))
    have paid := (tariff_covers _ _ W (Nat.le_trans (execute_width arguments a L bounded) cap.1)
      (Nat.le_trans (execute_width arguments b L bounded) cap.2)).2.1
    have unit : 1 ≤ tariff W := one_le_tariff W
    have bound := Nat.add_le_add (Nat.add_le_add left right) (Nat.add_le_add paid unit)
    simpa only [execute,steps,widthFactor,W,Nat.add_mul,Nat.two_mul,Nat.add_assoc] using bound
  | times a b first second =>
    let W := (2*a.widthFactor+b.widthFactor+1)*(L+1)
    have cap : a.widthFactor*(L+1) ≤ W ∧ b.widthFactor*(L+1) ≤ W :=
      ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩
    have left := Nat.le_trans first (Nat.mul_le_mul_left _ (tariff_mono cap.1))
    have right := Nat.le_trans second (Nat.mul_le_mul_left _ (tariff_mono cap.2))
    have paid := (tariff_covers _ _ W (Nat.le_trans (execute_width arguments a L bounded) cap.1)
      (Nat.le_trans (execute_width arguments b L bounded) cap.2)).2.2.1
    have unit : 1 ≤ tariff W := one_le_tariff W
    have bound := Nat.add_le_add (Nat.add_le_add left right) (Nat.add_le_add paid unit)
    simpa only [execute,steps,widthFactor,W,Nat.add_mul,Nat.two_mul,Nat.add_assoc] using bound


/-- A coarse power bound for the numerical value, separate from the
word-width bound used for running time. Addition can consume one
extra exponent when the common bound on inputs is at least two. -/
def degreeBound : Formula inputs → Nat
  | .input _ | .literal _ => 1
  | .plus a b => a.degreeBound+b.degreeBound+1
  | .minus a _ => a.degreeBound
  | .times a b => a.degreeBound+b.degreeBound

def literalBound : Formula inputs → Nat
  | .input _ => 0
  | .literal v => v
  | .plus a b | .minus a b | .times a b => max a.literalBound b.literalBound

theorem value_le_power (arguments : Fin inputs → Nat) (term : Formula inputs) (M : Nat)
    (two : 2 ≤ M) (bounded : ∀ i, arguments i ≤ M) (literalFits : term.literalBound ≤ M) :
    term.value arguments ≤ M ^ term.degreeBound := by
  induction term with
  | input i => simpa [value,degreeBound] using bounded i
  | literal v => simpa [value,degreeBound,literalBound] using literalFits
  | plus a b first second =>
    have left := first (Nat.le_trans (Nat.le_max_left _ _) literalFits)
    have right := second (Nat.le_trans (Nat.le_max_right _ _) literalFits)
    let joint := M^(a.degreeBound+b.degreeBound)
    have bigA : M^a.degreeBound ≤ joint := by
      rw [show joint = M^a.degreeBound * M^b.degreeBound from Nat.pow_add ..]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have bigB : M^b.degreeBound ≤ joint := by
      rw [show joint = M^a.degreeBound * M^b.degreeBound from Nat.pow_add ..,Nat.mul_comm]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    change a.value arguments+b.value arguments ≤ M^(a.degreeBound+b.degreeBound+1)
    rw [Nat.pow_succ]
    have sum := Nat.add_le_add (Nat.le_trans left bigA) (Nat.le_trans right bigB)
    exact Nat.le_trans sum (by simpa only [Nat.mul_two] using Nat.mul_le_mul_left joint two)
  | minus a b first _ =>
    exact Nat.le_trans (Nat.sub_le _ _) (first (Nat.le_trans (Nat.le_max_left _ _) literalFits))
  | times a b first second =>
    rw [degreeBound, Nat.pow_add]
    exact Nat.mul_le_mul (first (Nat.le_trans (Nat.le_max_left _ _) literalFits))
      (second (Nat.le_trans (Nat.le_max_right _ _) literalFits))

end Formula
end Thesis.Probability.BitStream.BinaryWord
