import Thesis.Probability.Distros.RationalLinearPaths

/-!
# Exact decision boundaries on a rational polytope

The baseline rows bound feasible assignments. The tolerance rows specify
which feasible assignments are safe, and the measurement rows supply only
linear readouts. A readout settles the decision precisely when safety is
constant on each feasible fiber.

Relative interior is represented by strict slack in each row that is not
universally tight. The universally tight rows describe the directions
along which a relative-interior point can be moved a small distance.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

abbrev Assignment (n : Nat) := Fin n → SignedRatio

def AlwaysTight (baseline : List (Inequality n)) (row : Inequality n) : Prop :=
  ∀ values, Satisfies baseline values → row.Tight values

def RelativeInterior (baseline : List (Inequality n)) (values : Assignment n) : Prop :=
  Satisfies baseline values ∧
    ∀ row ∈ baseline, row.Strict values ∨ AlwaysTight baseline row

def AffineDirection (baseline : List (Inequality n)) (direction : Assignment n) : Prop :=
  ∀ row ∈ baseline, AlwaysTight baseline row → Equiv (dot n row.coefficients direction) zero

theorem affineDirection_difference (baseline : List (Inequality n)) (x y : Assignment n)
    (first : Satisfies baseline x) (second : Satisfies baseline y) :
    AffineDirection baseline (difference x y) := by
  intro row _ tight
  exact equiv_trans (dot_difference n row.coefficients x y)
    ((sub_equiv_zero_iff _ _).mpr (equiv_trans (tight x first) (equiv_symm (tight y second))))

private def exitSteps (rows : List (Inequality n)) (origin direction : Assignment n) : List SignedRatio :=
  (rows.filter (fun row => decide (0 < (dot n row.coefficients direction).num))).map
    (fun row => row.exitStep origin direction)

private theorem mem_exitSteps (rows : List (Inequality n)) (origin direction : Assignment n)
    (step : SignedRatio) : step ∈ exitSteps rows origin direction ↔
    ∃ row ∈ rows, 0 < (dot n row.coefficients direction).num ∧ row.exitStep origin direction = step := by
  constructor
  · intro member
    obtain ⟨row, listed, equal⟩ := List.mem_map.mp member
    have selected := List.mem_filter.mp listed
    exact ⟨row, selected.1, of_decide_eq_true selected.2, equal⟩
  · rintro ⟨row, listed, increasing, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, decide_eq_true increasing⟩)

private def firstStep (rows : List (Inequality n)) (origin direction : Assignment n) : SignedRatio :=
  selectMin one (exitSteps rows origin direction)

private theorem firstStep_nonnegative (rows : List (Inequality n)) (origin direction : Assignment n)
    (fits : Satisfies rows origin) : LE zero (firstStep rows origin direction) := by
  rcases List.mem_cons.mp (selectMin_mem one (exitSteps rows origin direction)) with equal | listed
  · unfold firstStep
    rw [equal]
    exact (zero_le_iff_nonnegative _).mpr (by decide)
  · obtain ⟨row, member, increasing, equal⟩ := (mem_exitSteps _ _ _ _).mp listed
    unfold firstStep
    rw [← equal]
    exact row.exitStep_nonnegative origin direction (fits row member) increasing

private theorem firstStep_holds (rows : List (Inequality n)) (origin direction : Assignment n)
    (fits : Satisfies rows origin) : Satisfies rows (advance origin direction (firstStep rows origin direction)) := by
  intro row listed
  by_cases increasing : 0 < (dot n row.coefficients direction).num
  · apply (row.holds_advance_increasing_iff origin direction _ increasing).mpr
    exact selectMin_bounds one _ _ (List.mem_cons_of_mem _
      ((mem_exitSteps _ _ _ _).mpr ⟨row, listed, increasing, rfl⟩))
  · exact le_trans (row.dot_advance_nonincreasing origin direction _ (firstStep_nonnegative _ _ _ fits)
      (by omega)) (fits row listed)

/-- Positive movement is possible whenever every increasing row has slack.
Rows tight at the starting point may become slack in the chosen direction. -/
def feasibleStep (baseline : List (Inequality n)) (origin direction : Assignment n)
    (fits : Satisfies baseline origin)
    (slack : ∀ row ∈ baseline, 0 < (dot n row.coefficients direction).num → row.Strict origin) :
    {step : SignedRatio // ¬ LE step zero ∧ Satisfies baseline (advance origin direction step)} := by
  refine ⟨firstStep baseline origin direction, ?_, firstStep_holds _ _ _ fits⟩
  rcases List.mem_cons.mp (selectMin_mem one (exitSteps baseline origin direction)) with equal | listed
  · unfold firstStep
    rw [equal]
    decide
  · obtain ⟨row, member, increasing, equal⟩ := (mem_exitSteps _ _ _ _).mp listed
    unfold firstStep
    rw [← equal]
    exact row.exitStep_positive origin direction (slack row member increasing) increasing

/-- A relative-interior point admits positive movement in every direction
annihilating the universally tight baseline rows. -/
def interiorStep (baseline : List (Inequality n)) (origin direction : Assignment n)
    (interior : RelativeInterior baseline origin) (along : AffineDirection baseline direction) :
    {step : SignedRatio // ¬ LE step zero ∧ Satisfies baseline (advance origin direction step)} :=
  feasibleStep baseline origin direction interior.1 fun row member increasing => by
    rcases interior.2 row member with strict | tight
    · exact strict
    · have flat := (equiv_zero_iff _).mp (along row member tight)
      omega

/-- Every point of the closed segment satisfies the baseline. Before
its final endpoint, any row strict at the origin remains strict. -/
private theorem segment_holds (baseline : List (Inequality n)) (origin target : Assignment n)
    (left : Satisfies baseline origin) (right : Satisfies baseline target)
    (step : SignedRatio) (forward : LE zero step) (within : LE step one) :
    Satisfies baseline (advance origin (difference target origin) step) := by
  intro row member
  by_cases increasing : 0 < (dot n row.coefficients (difference target origin)).num
  · have terminal : row.Holds (advance origin (difference target origin) one) :=
      (le_congr (dot_congr n row.coefficients _ _ (advance_between_one origin target))
        (equiv_refl _)).mpr (right row member)
    exact (row.holds_advance_increasing_iff origin _ step increasing).mpr
      (le_trans within ((row.holds_advance_increasing_iff origin _ one increasing).mp terminal))
  · exact le_trans (row.dot_advance_nonincreasing origin _ step forward (by omega)) (left row member)

theorem relativeInterior_segment (baseline : List (Inequality n)) (origin target : Assignment n)
    (inside : RelativeInterior baseline origin) (right : Satisfies baseline target)
    (step : SignedRatio) (forward : LE zero step) (before : ¬ LE one step) :
    RelativeInterior baseline (advance origin (difference target origin) step) := by
  refine ⟨segment_holds baseline origin target inside.1 right step forward
    ((le_total step one).resolve_right before), ?_⟩
  intro row member
  rcases inside.2 row member with strict | universal
  · left
    by_cases increasing : 0 < (dot n row.coefficients (difference target origin)).num
    · have terminal : row.Holds (advance origin (difference target origin) one) :=
        (le_congr (dot_congr n row.coefficients _ _ (advance_between_one origin target))
          (equiv_refl _)).mpr (right row member)
      exact row.strict_advance_increasing origin _ step increasing (fun later =>
        before (le_trans ((row.holds_advance_increasing_iff origin _ one increasing).mp terminal) later))
    · exact (row.strict_iff _).mpr (fun reverse => (row.strict_iff _).mp strict
        (le_trans reverse (row.dot_advance_nonincreasing origin _ step forward (by omega))))
  · exact Or.inr universal

/-- Recover the violating row as finite data instead of a bare existential. -/
def violatedRow (values : Assignment n) : (rows : List (Inequality n)) →
    (¬ Satisfies rows values) → {row // row ∈ rows ∧ ¬ row.Holds values}
  | [], fails => False.elim (fails (fun _ member => False.elim (List.not_mem_nil member)))
  | head :: tail, fails =>
    if holds : head.Holds values then
      have tailFails : ¬ Satisfies tail values := fun remaining => fails (fun row member =>
        (List.mem_cons.mp member).elim (fun equal => equal ▸ holds) (remaining row))
      let violation := violatedRow values tail tailFails
      ⟨violation.val, List.mem_cons_of_mem _ violation.property.1, violation.property.2⟩
    else ⟨head, List.mem_cons_self .., holds⟩

def ActiveBoundary (baseline safety : List (Inequality n)) (row : Inequality n) : Prop :=
  ∃ values, RelativeInterior baseline values ∧ Satisfies safety values ∧ row.Tight values

/-- An interior-safe origin lets us find a safety row that is both
active at an interior-safe law and violated at the unsafe target. The
first exit is the finite minimum of exact rising-row endpoints. -/
theorem unsafe_violates_active (baseline safety : List (Inequality n)) (origin target : Assignment n)
    (inside : RelativeInterior baseline origin) (safe : Satisfies safety origin)
    (fits : Satisfies baseline target) (fails : ¬ Satisfies safety target) :
    ∃ row ∈ safety, ActiveBoundary baseline safety row ∧ ¬ row.Holds target := by
  let direction := difference target origin
  let step := firstStep safety origin direction
  have terminal (row : Inequality n) :
      row.Holds (advance origin direction one) ↔ row.Holds target :=
    le_congr (dot_congr n row.coefficients _ _ (advance_between_one origin target)) (equiv_refl _)
  have before : ¬ LE one step := by
    obtain ⟨row, member, violation⟩ := violatedRow target safety fails
    have increasing : 0 < (dot n row.coefficients direction).num := by
      by_cases upwards : 0 < (dot n row.coefficients direction).num
      · exact upwards
      · exact False.elim (violation ((terminal row).mp
          (le_trans (row.dot_advance_nonincreasing origin direction one
            ((zero_le_iff_nonnegative _).mpr (by decide)) (by omega)) (safe row member))))
    intro late
    have upper := selectMin_bounds one (exitSteps safety origin direction) (row.exitStep origin direction)
      (List.mem_cons_of_mem _ ((mem_exitSteps _ _ _ _).mpr ⟨row, member, increasing, rfl⟩))
    exact violation ((terminal row).mp ((row.holds_advance_increasing_iff origin direction one increasing).mpr
      (le_trans late upper)))
  rcases List.mem_cons.mp (selectMin_mem one (exitSteps safety origin direction)) with atOne | listed
  · exact False.elim (before (atOne.symm ▸ le_refl one))
  · obtain ⟨row, member, rising, atExit⟩ := (mem_exitSteps _ _ _ _).mp listed
    have exactStep : row.exitStep origin direction = step := atExit
    refine ⟨row, member, ⟨advance origin direction step, ?_, firstStep_holds _ _ _ safe, ?_⟩, ?_⟩
    · exact relativeInterior_segment baseline origin target inside fits step
        (firstStep_nonnegative _ _ _ safe) before
    · exact exactStep ▸ row.tight_at_exitStep origin direction rising
    · intro held
      apply before
      rw [← exactStep]
      exact (row.holds_advance_increasing_iff origin direction one rising).mp ((terminal row).mpr held)

def EqualReadings (measurements : List (Fin n → Int)) (x y : Assignment n) : Prop :=
  ∀ read ∈ measurements, Equiv (dot n read x) (dot n read y)

def SettlesRows (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int)) : Prop :=
  ∀ x y, Satisfies baseline x → Satisfies baseline y → EqualReadings measurements x y →
    (Satisfies safety x ↔ Satisfies safety y)

def Invisible (measurements : List (Fin n → Int)) (direction : Assignment n) : Prop :=
  ∀ read ∈ measurements, Equiv (dot n read direction) zero

def PreservesActive (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int)) : Prop :=
  ∀ row ∈ safety, ActiveBoundary baseline safety row → ∀ direction,
    AffineDirection baseline direction → Invisible measurements direction →
      Equiv (dot n row.coefficients direction) zero

structure RowAmbiguity (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int)) where
  safe : Assignment n
  unsafeValues : Assignment n
  safeFits : Satisfies baseline safe
  unsafeFits : Satisfies baseline unsafeValues
  same : EqualReadings measurements safe unsafeValues
  safeHolds : Satisfies safety safe
  violated : Inequality n
  listed : violated ∈ safety
  violation : ¬ violated.Holds unsafeValues

theorem RowAmbiguity.refutes {baseline safety : List (Inequality n)} {measurements : List (Fin n → Int)}
    (witness : RowAmbiguity baseline safety measurements) : ¬ SettlesRows baseline safety measurements :=
  fun settles => witness.violation
    ((settles witness.safe witness.unsafeValues witness.safeFits witness.unsafeFits witness.same).mp
      witness.safeHolds witness.violated witness.listed)

/-- A directions-only failure at an active row yields two actual
baseline-compatible assignments. The positive rational step is chosen
before the law is reconstructed and keeps the readings fixed. -/
def ambiguity_of_rising (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int))
    (row : Inequality n) (listed : row ∈ safety) (origin direction : Assignment n)
    (inside : RelativeInterior baseline origin) (safe : Satisfies safety origin)
    (tight : row.Tight origin) (along : AffineDirection baseline direction)
    (invisible : Invisible measurements direction) (rising : 0 < (dot n row.coefficients direction).num) :
    RowAmbiguity baseline safety measurements := by
  let step := interiorStep baseline origin direction inside along
  refine ⟨origin, advance origin direction step.val, inside.1, step.property.2, ?_,
    safe, row, listed, ?_⟩
  · intro read member
    exact equiv_symm ((Inequality.mk read zero).dot_advance_flat origin direction step.val
      (invisible read member))
  · intro holds
    have shift := (row.holds_advance_iff origin direction step.val).mp holds
    have noSlack : Equiv (row.slack origin) zero := (sub_equiv_zero_iff _ _).mpr (equiv_symm tight)
    have nonpositive := (le_zero_iff_nonpositive _).mp
      ((le_congr (equiv_refl _) noSlack).mp shift)
    have stepPositive : 0 < step.val.num := by
      by_cases positive : 0 < step.val.num
      · exact positive
      · exact False.elim (step.property.1 ((le_zero_iff_nonpositive _).mpr (by omega)))
    exact (Int.not_le_of_gt (Int.mul_pos stepPositive rising)) nonpositive

private def reverseDirection (direction : Assignment n) : Assignment n :=
  fun i => mul (neg one) (direction i)

private theorem dot_reverse (read : Fin n → Int) (direction : Assignment n) :
    Equiv (dot n read (reverseDirection direction)) (neg (dot n read direction)) :=
  equiv_trans (dot_mul_values n read direction (neg one)) (equiv_trans (neg_mul _ _)
    (neg_congr (one_mul _)))

private theorem reverse_preserves_zero (read : Fin n → Int) (direction : Assignment n)
    (flat : Equiv (dot n read direction) zero) :
    Equiv (dot n read (reverseDirection direction)) zero :=
  equiv_trans (dot_reverse read direction) (equiv_trans (neg_congr flat) ((equiv_zero_iff _).mpr rfl))

/-- Every globally deciding measurement design must identify all changes
that are tight at a safe relative-interior law. This direction needs only
the interior-safe point for the particular active row. -/
theorem preservesActive_of_settlesRows (baseline safety : List (Inequality n))
    (measurements : List (Fin n → Int)) (settles : SettlesRows baseline safety measurements) :
    PreservesActive baseline safety measurements := by
  rintro row listed ⟨origin, inside, safe, tight⟩ direction along invisible
  apply (equiv_zero_iff _).mpr
  by_cases rising : 0 < (dot n row.coefficients direction).num
  · exact False.elim ((ambiguity_of_rising baseline safety measurements row listed origin direction
      inside safe tight along invisible rising).refutes settles)
  · by_cases falling : (dot n row.coefficients direction).num < 0
    · have reverseRises : 0 < (dot n row.coefficients (reverseDirection direction)).num := by
        have positive : ¬ LE (neg (dot n row.coefficients direction)) zero := fun failed => by
          have nonpositive := (le_zero_iff_nonpositive _).mp failed
          change -(dot n row.coefficients direction).num ≤ 0 at nonpositive
          omega
        have exclude : ¬ (dot n row.coefficients (reverseDirection direction)).num ≤ 0 :=
          fun failed => positive ((le_congr (dot_reverse row.coefficients direction)
            (equiv_refl _)).mp ((le_zero_iff_nonpositive _).mpr failed))
        omega
      exact False.elim ((ambiguity_of_rising baseline safety measurements row listed origin
        (reverseDirection direction) inside safe tight
        (fun test member constant => reverse_preserves_zero _ _ (along test member constant))
        (fun read member => reverse_preserves_zero _ _ (invisible read member)) reverseRises).refutes settles)
    · omega

/-- With an interior-safe baseline, active safety rows already characterize
safety. Their constancy on measurement fibers is therefore sufficient. -/
theorem settlesRows_of_preservesActive (baseline safety : List (Inequality n))
    (measurements : List (Fin n → Int)) (origin : Assignment n)
    (inside : RelativeInterior baseline origin) (safe : Satisfies safety origin)
    (preserves : PreservesActive baseline safety measurements) :
    SettlesRows baseline safety measurements := by
  have forward (x y : Assignment n) (left : Satisfies baseline x) (right : Satisfies baseline y)
      (same : EqualReadings measurements x y) (xSafe : Satisfies safety x) : Satisfies safety y := by
    by_cases ySafe : Satisfies safety y
    · exact ySafe
    · obtain ⟨row, member, active, fails⟩ := unsafe_violates_active baseline safety origin y inside safe right ySafe
      have invisible : Invisible measurements (difference y x) := fun read listed =>
        equiv_trans (dot_difference n read y x) ((sub_equiv_zero_iff _ _).mpr (equiv_symm (same read listed)))
      have flat := preserves row member active _ (affineDirection_difference baseline y x right left) invisible
      have sameRisk := (sub_equiv_zero_iff _ _).mp
        (equiv_trans (equiv_symm (dot_difference n row.coefficients y x)) flat)
      exact False.elim (fails ((le_congr sameRisk (equiv_refl _)).mpr (xSafe row member)))
  intro x y left right same
  exact ⟨forward x y left right same, forward y x right left (fun read member => equiv_symm (same read member))⟩

theorem settlesRows_iff_preservesActive (baseline safety : List (Inequality n))
    (measurements : List (Fin n → Int)) (origin : Assignment n)
    (inside : RelativeInterior baseline origin) (safe : Satisfies safety origin) :
    SettlesRows baseline safety measurements ↔ PreservesActive baseline safety measurements :=
  ⟨preservesActive_of_settlesRows baseline safety measurements,
    settlesRows_of_preservesActive baseline safety measurements origin inside safe⟩

end Thesis.Probability.Distros.RationalLinear
