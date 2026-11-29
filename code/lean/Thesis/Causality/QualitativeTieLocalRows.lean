import Thesis.Causality.QualitativeTieLocalCoordinates
import Thesis.Probability.QProbOrder

namespace Thesis.Causality.QualitativeTies.LocalTies
open Probability

/-!
# Eliminating the two intervention rows of a local component

Setting the root leaves one unknown, the success probability of the
child in that one row. The two events being compared can each read that
probability, its complement, or a forced constant. Consequently a row
restriction is either vacuous, contradictory, or a pin to zero, half or
one. The two settings of the root constrain these rows independently.
-/

inductive Pin where
  | zero
  | half
  | one
  deriving DecidableEq

def Pin.rate : Pin → UnitRate
  | .zero => .zero
  | .half => .half
  | .one => .one

private def Pin.ofBit (value : Bool) : Pin := if value then .one else .zero

private theorem Pin.eq_of_equiv {a b : Pin} (same : QProb.Equiv a.rate.val b.rate.val) : a = b := by
  cases a <;> cases b <;> simp_all [Pin.rate, UnitRate.zero, UnitRate.one, UnitRate.half,
    QProb.Equiv, QProb.zero, QProb.one]

inductive RowDemand where
  | free
  | fixed (pin : Pin)
  | impossible
  deriving DecidableEq

def RowDemand.Holds : RowDemand → UnitRate → Prop
  | .free, _ => True
  | .fixed pin, rate => QProb.Equiv rate.val pin.rate.val
  | .impossible, _ => False

def RowDemand.merge : RowDemand → RowDemand → RowDemand
  | .impossible, _ | _, .impossible => .impossible
  | .free, other | other, .free => other
  | .fixed left, .fixed right => if left = right then .fixed left else .impossible

theorem RowDemand.merge_holds (left right : RowDemand) (rate : UnitRate) :
    (left.merge right).Holds rate ↔ left.Holds rate ∧ right.Holds rate := by
  cases left <;> cases right <;> simp [merge, Holds]
  rename_i left right
  by_cases same : left = right
  · simp only [if_pos same]
    subst right
    simp
  · simp only [if_neg same]
    exact ⟨False.elim, fun ⟨first, second⟩ =>
      same (Pin.eq_of_equiv (QProb.equiv_trans (QProb.equiv_symm first) second))⟩

private inductive RowReading where
  | constant (value : Bool)
  | rate (positive : Bool)

private def RowReading.ofReading (setting : Bool) (reading : Reading) : RowReading :=
  match reading.position with
  | .root => .constant (setting == reading.value)
  | .child => .rate reading.value

private def RowReading.mass (reading : RowReading) (rate : UnitRate) : QProb :=
  match reading with
  | .constant bit => bitMass true bit
  | .rate bit => rate.mass bit

private def RowReading.compare : RowReading → RowReading → RowDemand
  | .constant left, .constant right => if left = right then .free else .impossible
  | .constant bit, .rate positive | .rate positive, .constant bit =>
    .fixed (Pin.ofBit (bit == positive))
  | .rate left, .rate right => if left = right then .free else .fixed .half

private theorem RowReading.compare_correct (left right : RowReading) (rate : UnitRate) :
    (left.compare right).Holds rate ↔ QProb.Equiv (left.mass rate) (right.mass rate) := by
  obtain ⟨⟨num, den, positive⟩, bounded⟩ := rate
  simp only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] at bounded
  cases left <;> cases right <;> rename_i a b <;> cases a <;> cases b <;>
    simp [compare, RowReading.mass, RowDemand.Holds, UnitRate.mass, Pin.ofBit, Pin.rate,
      UnitRate.zero, UnitRate.half, UnitRate.one, bitMass, opposite, QProb.Equiv, QProb.zero, QProb.one,
      Nat.mul_right_cancel_iff positive] <;> constructor <;> intro equal <;> omega

private theorem RowReading.mass_correct (recipe : Recipe) (bit : Bool) (reading : Reading) :
    ((ofReading bit reading).mass (recipe.row bit)) = recipe.read (.set .root bit) reading := by
  obtain ⟨position, value⟩ := reading
  cases position <;> cases bit <;> cases value <;> rfl

def Judgment.rowDemand (judgment : Judgment) (row : Bool) : RowDemand :=
  match judgment.regime with
  | .set .root bit =>
    if bit = row then (RowReading.ofReading bit judgment.left).compare (RowReading.ofReading bit judgment.right)
    else .free
  | _ => .free

/-- The joint restriction on one row, with every comparison from every
other regime ignored. In particular, an unobserved parent value does not
remove the comparisons in its own intervention regime. -/
def rowDemand (row : Bool) : List Judgment → RowDemand
  | [] => .free
  | judgment :: rest => (judgment.rowDemand row).merge (rowDemand row rest)

theorem rowDemand_holds_iff (judgments : List Judgment) (recipe : Recipe) (row : Bool) :
    (rowDemand row judgments).Holds (recipe.row row) ↔
      ∀ judgment ∈ judgments, judgment.regime = .set .root row → judgment.Holds recipe := by
  have single (judgment : Judgment) : (judgment.rowDemand row).Holds (recipe.row row) ↔
      (judgment.regime = .set .root row → judgment.Holds recipe) := by
    cases regime : judgment.regime with
    | observe => simp [Judgment.rowDemand, regime, RowDemand.Holds]
    | set position bit =>
      cases position with
      | child => simp [Judgment.rowDemand, regime, RowDemand.Holds]
      | root =>
        by_cases same : bit = row
        · subst bit
          simp only [Judgment.rowDemand, regime, ↓reduceIte, true_implies]
          rw [RowReading.compare_correct, RowReading.mass_correct, RowReading.mass_correct]
          simp only [Judgment.Holds, regime]
        · simp [Judgment.rowDemand, regime, same, RowDemand.Holds]
  induction judgments with
  | nil => simp [rowDemand, RowDemand.Holds]
  | cons judgment rest ih => simp [rowDemand, RowDemand.merge_holds, single, ih]

/-- A closed interval of admissible local success probabilities. Both
endpoints are legal probabilities, and may be presentation-equivalent. -/
structure Range where
  lowerPin : Pin
  upperPin : Pin
  ordered : QProb.LE lowerPin.rate.val upperPin.rate.val

def Range.lower (range : Range) : UnitRate := range.lowerPin.rate
def Range.upper (range : Range) : UnitRate := range.upperPin.rate

def Range.Contains (range : Range) (rate : UnitRate) : Prop :=
  QProb.LE range.lower.val rate.val ∧ QProb.LE rate.val range.upper.val

def RowDemand.range : RowDemand → Option Range
  | .free => some ⟨.zero, .one, by change 0 ≤ 1; decide⟩
  | .fixed pin => some ⟨pin, pin, QProb.le_refl _⟩
  | .impossible => none

theorem RowDemand.range_correct (demand : RowDemand) (rate : UnitRate) :
    demand.Holds rate ↔ ∃ range, demand.range = some range ∧ range.Contains rate := by
  cases demand with
  | impossible => simp [Holds, range]
  | free => exact ⟨fun _ => ⟨_, rfl, QProb.zero_le _, rate.property⟩, fun _ => trivial⟩
  | fixed pin =>
    constructor
    · intro same
      exact ⟨_, rfl, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm same) (QProb.le_refl _),
        QProb.le_congr (QProb.equiv_symm same) (QProb.equiv_refl _) (QProb.le_refl _)⟩
    · rintro ⟨range, eq, contained⟩
      cases Option.some.inj eq
      exact QProb.equiv_of_le_of_le contained.2 contained.1

end Thesis.Causality.QualitativeTies.LocalTies
