import Thesis.Probability.Distros.RationalToleranceBoundary
import Thesis.Probability.RationalApproximation

/-!
# Safety on a proper face

The baseline rows tight at every safe law describe the smallest baseline
face containing the safe laws. At a safe relative-interior anchor of that
face, an invisible feasible direction can leave the face exactly when some
reading fiber crosses it. Once face membership is determined, the original
tolerance-boundary theorem applies inside the face.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

def Inequality.opposite (row : Inequality n) : Inequality n :=
  ⟨fun i => -row.coefficients i, neg row.bound⟩

theorem Inequality.opposite_holds (row : Inequality n) (values : Assignment n) :
    row.opposite.Holds values ↔ LE row.bound (dot n row.coefficients values) :=
  (le_congr (dot_neg_coefficients n row.coefficients values) (equiv_refl _)).trans (neg_le_neg_iff _ _)

/-- The face rows of the baseline are exactly those tight throughout the
safe set. The anchor simultaneously has slack in all other baseline rows. -/
structure SafetyFace (baseline safety : List (Inequality n)) where
  tightRows : List (Inequality n)
  tight_iff : ∀ row, row ∈ tightRows ↔ row ∈ baseline ∧ AlwaysTight (baseline ++ safety) row
  anchor : Assignment n
  anchorFits : Satisfies baseline anchor
  anchorSafe : Satisfies safety anchor
  anchorRow : ∀ row ∈ baseline, row.Strict anchor ∨ row ∈ tightRows

namespace SafetyFace

variable {baseline safety : List (Inequality n)}

def rows (face : SafetyFace baseline safety) : List (Inequality n) :=
  baseline ++ face.tightRows.map Inequality.opposite

theorem holds_iff (face : SafetyFace baseline safety) (point : Assignment n) :
    Satisfies face.rows point ↔ Satisfies baseline point ∧ ∀ row ∈ face.tightRows, row.Tight point := by
  constructor
  · intro holds
    refine ⟨fun row member => holds row (List.mem_append_left _ member), ?_⟩
    intro row member
    exact equiv_of_le_of_le
      (holds row (List.mem_append_left _ ((face.tight_iff row).mp member).1))
      ((row.opposite_holds point).mp (holds _ (List.mem_append_right _ (List.mem_map_of_mem member))))
  · rintro ⟨valid, tight⟩ row member
    rcases List.mem_append.mp member with original | reverse
    · exact valid row original
    · obtain ⟨required, listed, rfl⟩ := List.mem_map.mp reverse
      exact (required.opposite_holds point).mpr
        ((le_congr (equiv_refl _) (equiv_symm (tight required listed))).mp (le_refl _))

theorem safe_tight (face : SafetyFace baseline safety) {point : Assignment n}
    (valid : Satisfies baseline point) (safe : Satisfies safety point) :
    ∀ row ∈ face.tightRows, row.Tight point :=
  fun row member => ((face.tight_iff row).mp member).2 point
    (fun other listed => (List.mem_append.mp listed).elim (valid other) (safe other))

theorem safe_on_face (face : SafetyFace baseline safety) {point : Assignment n}
    (valid : Satisfies baseline point) (safe : Satisfies safety point) : Satisfies face.rows point :=
  (face.holds_iff point).mpr ⟨valid, face.safe_tight valid safe⟩

/-- Every face described by baseline equalities and containing all safe
points contains this face, since its defining rows are among the tight rows. -/
theorem least (face : SafetyFace baseline safety) (required : List (Inequality n))
    (listed : ∀ row ∈ required, row ∈ baseline)
    (contains : ∀ row ∈ required, AlwaysTight (baseline ++ safety) row)
    {point : Assignment n} (fits : Satisfies face.rows point) :
    ∀ row ∈ required, row.Tight point :=
  fun row member => ((face.holds_iff point).mp fits).2 row
    ((face.tight_iff row).mpr ⟨listed row member, contains row member⟩)

theorem anchorInterior (face : SafetyFace baseline safety) : RelativeInterior face.rows face.anchor := by
  refine ⟨face.safe_on_face face.anchorFits face.anchorSafe, ?_⟩
  intro row member
  rcases List.mem_append.mp member with original | reverse
  · rcases face.anchorRow row original with slack | tight
    · exact Or.inl slack
    · exact Or.inr fun point fits => ((face.holds_iff point).mp fits).2 row tight
  · obtain ⟨required, listed, rfl⟩ := List.mem_map.mp reverse
    apply Or.inr
    intro point fits
    exact equiv_trans (dot_neg_coefficients n required.coefficients point)
      (neg_congr (((face.holds_iff point).mp fits).2 required listed))

/-- A face is determined by the readings if every compatible point with
the readings of a point on the face belongs to the face as well. -/
def Determined (face : SafetyFace baseline safety) (measurements : List (Fin n → Int)) : Prop :=
  ∀ x y, Satisfies face.rows x → Satisfies baseline y → EqualReadings measurements x y →
    Satisfies face.rows y

/-- Along a direction leaving the face, all tight rows allow a forward
step and at least one becomes strict. The readings must remain fixed. -/
structure Departure (face : SafetyFace baseline safety) (measurements : List (Fin n → Int)) where
  direction : Assignment n
  invisible : Invisible measurements direction
  nonincreasing : ∀ row ∈ face.tightRows, LE (dot n row.coefficients direction) zero
  leaves : ∃ row ∈ face.tightRows, ¬ LE zero (dot n row.coefficients direction)

/-- A face-crossing direction produces a concrete pair, starting at the
safe anchor. The violated row is chosen from the original safety suite. -/
def Departure.ambiguity {face : SafetyFace baseline safety} {measurements : List (Fin n → Int)}
    (departure : Departure face measurements) : RowAmbiguity baseline safety measurements := by
  let step := feasibleStep baseline face.anchor departure.direction face.anchorFits (by
    intro row member rising
    exact (face.anchorRow row member).resolve_right (fun listed => by
      have nonpositive := (le_zero_iff_nonpositive _).mp (departure.nonincreasing row listed)
      omega))
  let target := advance face.anchor departure.direction step.val
  have notSafe : ¬ Satisfies safety target := by
    intro safe
    obtain ⟨row, member, leaves⟩ := departure.leaves
    have start := face.safe_tight face.anchorFits face.anchorSafe row member
    have finish := face.safe_tight step.property.2 safe row member
    have moved := dot_advance n row.coefficients face.anchor departure.direction step.val
    have flat : Equiv (mul step.val (dot n row.coefficients departure.direction)) zero := by
      have unchanged := (sub_equiv_zero_iff _ _).mpr (equiv_trans
        (equiv_symm moved) (equiv_trans finish (equiv_symm start)))
      exact equiv_trans (equiv_symm (add_sub_cancel_left _ _)) unchanged
    have forward : 0 < step.val.num :=
      Int.lt_of_not_ge (fun h => step.property.1 ((le_zero_iff_nonpositive _).mpr h))
    have slope : (dot n row.coefficients departure.direction).num < 0 :=
      Int.lt_of_not_ge (fun h => leaves ((zero_le_iff_nonnegative _).mpr h))
    exact (Int.ne_of_lt (Int.mul_neg_of_pos_of_neg forward slope)) ((equiv_zero_iff _).mp flat)
  let failure := violatedRow target safety notSafe
  refine ⟨face.anchor, target, face.anchorFits, step.property.2, ?_, face.anchorSafe,
    failure.val, failure.property.1, failure.property.2⟩
  intro read member
  exact equiv_symm ((Inequality.mk read zero).dot_advance_flat face.anchor departure.direction
    step.val (departure.invisible read member))

theorem determined_of_no_departure (face : SafetyFace baseline safety)
    (measurements : List (Fin n → Int)) (excluded : Departure face measurements → False) :
    face.Determined measurements := by
  intro x y xFits yFits same
  apply (face.holds_iff y).mpr
  refine ⟨yFits, fun row member => ?_⟩
  have xTight := ((face.holds_iff x).mp xFits).2
  by_cases yTight : row.Tight y
  · exact yTight
  · exfalso
    refine excluded ⟨difference y x, ?_, ?_, ⟨row, member, ?_⟩⟩
    · intro read listed
      exact equiv_trans (dot_difference n read y x)
        ((sub_equiv_zero_iff _ _).mpr (equiv_symm (same read listed)))
    · intro other listed
      exact (le_congr (dot_difference n other.coefficients y x) (equiv_refl _)).mpr
        ((sub_le_zero_iff _ _).mpr
          ((le_congr (equiv_refl _) (equiv_symm (xTight other listed))).mp
            (yFits other ((face.tight_iff other).mp listed).1)))
    · intro nonnegative
      apply yTight
      apply equiv_of_le_of_le (yFits row ((face.tight_iff row).mp member).1)
      exact (le_congr (xTight row member) (equiv_refl _)).mp
        ((zero_le_sub_iff _ _).mp
          ((le_congr (equiv_refl _) (dot_difference n row.coefficients y x)).mp nonnegative))

theorem settles_of_determined (face : SafetyFace baseline safety) (measurements : List (Fin n → Int))
    (determined : face.Determined measurements) (inside : SettlesRows face.rows safety measurements) :
    SettlesRows baseline safety measurements := by
  intro x y xFits yFits same
  constructor
  · intro safe
    have xFace := face.safe_on_face xFits safe
    exact (inside x y xFace (determined x y xFace yFits same) same).mp safe
  · intro safe
    have yFace := face.safe_on_face yFits safe
    have reverse : EqualReadings measurements y x := fun read member => equiv_symm (same read member)
    exact (inside x y (determined y x yFace xFits reverse) yFace same).mpr safe

theorem settles_iff (face : SafetyFace baseline safety) (measurements : List (Fin n → Int)) :
    SettlesRows baseline safety measurements ↔
      face.Determined measurements ∧ SettlesRows face.rows safety measurements := by
  constructor
  · intro settles
    refine ⟨face.determined_of_no_departure measurements (fun departure => departure.ambiguity.refutes settles), ?_⟩
    intro x y xFits yFits same
    exact settles x y ((face.holds_iff x).mp xFits).1 ((face.holds_iff y).mp yFits).1 same
  · rintro ⟨determined, inside⟩
    exact face.settles_of_determined measurements determined inside

end SafetyFace

end Thesis.Probability.Distros.RationalLinear
