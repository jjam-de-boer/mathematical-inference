import Thesis.Probability.Distros.RationalLinearFormula
import Thesis.Probability.Distros.RationalFibreUpper

/-!
# Supremum of a rational formula on the unit interval

Close the faces of a region only after finding a point satisfying all its
strict rows. One-variable order shows that every point from that seed up
to the closed optimum, excluding the optimum, is still in the region.
Checking the original formula then determines endpoint inclusion.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio LinearFormula

def unitIntervalRows : List (Inequality 1) :=
  [headRow 0 (-1) (neg zero), headRow 0 1 one]

theorem unitIntervalRows_iff (value : SignedRatio) :
    Satisfies unitIntervalRows (oneValues value) ↔ LE zero value ∧ LE value one := by
  have lower : (headRow 0 (-1) (neg zero)).Holds (oneValues value) ↔ LE zero value :=
    (headRow_holds_iff 0 (-1) (neg zero) _).trans
      ((le_congr (minus_one_scaleInt _) (equiv_refl _)).trans (neg_le_neg_iff _ _))
  have upper : (headRow 0 1 one).Holds (oneValues value) ↔ LE value one :=
    (headRow_holds_iff 0 1 one _).trans (le_congr (one_scaleInt _) (equiv_refl _))
  constructor
  · intro rows
    exact ⟨lower.mp (rows _ (List.mem_cons_self ..)), upper.mp (rows _
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)))⟩
  · intro ⟨lo, hi⟩ row listed
    rcases List.mem_cons.mp listed with rfl | later
    · exact lower.mpr lo
    · cases List.mem_singleton.mp later
      exact upper.mpr hi

private theorem dot_one (row : Inequality 1) (value : SignedRatio) :
    Equiv (dot 1 row.coefficients (oneValues value)) (scaleInt (row.coefficients 0) value) := by
  change Equiv (add (scaleInt (row.coefficients 0) (oneValues value 0)) zero) _
  rw [oneValues_zero]
  exact add_zero _

private theorem descending (row : Inequality 1) (sign : row.coefficients 0 ≤ 0)
    {x y : SignedRatio} (order : LE x y) :
    LE (dot 1 row.coefficients (oneValues y)) (dot 1 row.coefficients (oneValues x)) := by
  apply (le_congr (dot_one row y) (dot_one row x)).mpr
  by_cases zero : row.coefficients 0 = 0
  · rw [zero]
    exact (le_congr (zero_scaleInt _) (zero_scaleInt _)).mpr (le_refl _)
  · let coefficient := row.coefficients 0
    have positive : 0 < -coefficient := by dsimp [coefficient]; omega
    have reversed := (neg_le_neg_iff _ _).mpr ((scaleInt_le_iff _ positive _ _).mpr order)
    simpa only [Int.neg_neg] using
      (le_congr (neg_scaleInt (-coefficient) y) (neg_scaleInt (-coefficient) x)).mpr reversed

private theorem ascending (row : Inequality 1) (sign : 0 < row.coefficients 0) (x y : SignedRatio) :
    LE (dot 1 row.coefficients (oneValues x)) (dot 1 row.coefficients (oneValues y)) ↔ LE x y :=
  (le_congr (dot_one row x) (dot_one row y)).trans (scaleInt_le_iff _ sign _ _)

private theorem atom_between (atom : LinearAtom 1) {seed point top : SignedRatio}
    (inside : atom.Holds (oneValues seed)) (cap : atom.row.Holds (oneValues top))
    (afterSeed : LE seed point) (belowTop : ¬ LE top point) :
    atom.Holds (oneValues point) := by
  have weaken : atom.row.Holds (oneValues seed) := by
    unfold LinearAtom.Holds at inside
    split at inside
    · exact atom.row.holds_of_strict _ inside
    · exact inside
  by_cases sign : 0 < atom.row.coefficients 0
  · have forward := (le_total point top).resolve_right belowTop
    unfold LinearAtom.Holds
    split
    · exact (atom.row.strict_iff _).mpr (fun reverse => belowTop ((ascending atom.row sign _ _).mp
        (le_trans cap reverse)))
    · exact le_trans ((ascending atom.row sign _ _).mpr forward) cap
  · have down := descending atom.row (Int.le_of_not_gt sign) afterSeed
    unfold LinearAtom.Holds
    split
    · rename_i strict
      have seedStrict : atom.row.Strict (oneValues seed) := by simpa [LinearAtom.Holds, strict] using inside
      exact (atom.row.strict_iff _).mpr (fun reverse => (atom.row.strict_iff _).mp seedStrict (le_trans reverse down))
    · exact le_trans down weaken

def WithinUnit (formula : LinearFormula 1) (value : SignedRatio) : Prop :=
  (LE zero value ∧ LE value one) ∧ formula.Holds (oneValues value)

/-- Every feasible value is bounded by the reported supremum, and every
strictly smaller rational bound can be met by a feasible value. -/
structure UnitSupremum (formula : LinearFormula 1) where
  value : SignedRatio
  within : LE zero value ∧ LE value one
  bounds : ∀ x, WithinUnit formula x → LE x value
  approximation : ∀ x, ¬ LE value x → ∃ y, WithinUnit formula y ∧ LE x y

private def regionSupremum (region : LinearRegion 1) (seed : SignedRatio)
    (fits : WithinUnit [region] seed) : UnitSupremum [region] := by
  let rows := unitIntervalRows ++ region.map LinearAtom.row
  have relax (x : SignedRatio) (valid : WithinUnit [region] x) :
      Satisfies rows (oneValues x) := by
    intro row listed
    rcases List.mem_append.mp listed with range | member
    · exact (unitIntervalRows_iff _).mpr valid.1 row range
    · obtain ⟨atom, inRegion, rfl⟩ := List.mem_map.mp member
      have inside : region.Holds (oneValues x) := by
        obtain ⟨other, mem, feasible⟩ := valid.2
        cases List.mem_singleton.mp mem
        exact feasible
      have holds := inside atom inRegion
      unfold LinearAtom.Holds at holds
      split at holds
      · exact atom.row.holds_of_strict _ holds
      · exact holds
  have range (x : SignedRatio) (valid : Satisfies rows (oneValues x)) : LE zero x ∧ LE x one :=
    (unitIntervalRows_iff _).mp (fun row mem => valid row (List.mem_append_left _ mem))
  cases fibreUpper rows (fun i => Fin.elim0 i) seed (relax seed fits) with
  | unbounded beyond =>
    let refutes := beyond one
    exact False.elim (refutes.property.2 (range _ refutes.property.1).2)
  | attained top valid bounds _ =>
    refine ⟨top, range _ valid, fun x member => bounds x (relax x member), ?_⟩
    intro x below
    by_cases earlier : LE x seed
    · exact ⟨seed, fits, earlier⟩
    · have after := (le_total seed x).resolve_right earlier
      refine ⟨x, ⟨⟨le_trans fits.1.1 after, le_trans ((le_total x top).resolve_right below) (range _ valid).2⟩,
        region, List.mem_singleton_self _, ?_⟩, le_refl _⟩
      obtain ⟨other, member, original⟩ := fits.2
      cases List.mem_singleton.mp member
      exact fun atom listed => atom_between atom (original atom listed)
        (valid atom.row (List.mem_append_right _ (List.mem_map_of_mem listed))) after below

inductive UnitSupremumCheck (formula : LinearFormula 1) where
  | empty (excludes : ∀ x, ¬ WithinUnit formula x)
  | bounded (result : UnitSupremum formula)

/-- Compute the greatest of the rational region suprema. Empty regions
are discarded before relaxing strict constraints. -/
def unitSupremum : (formula : LinearFormula 1) → UnitSupremumCheck formula
  | [] => .empty (fun _ fits => by obtain ⟨region, listed, _⟩ := fits.2; exact List.not_mem_nil listed)
  | region :: rest => by
    have split (x : SignedRatio) : WithinUnit (region :: rest) x ↔
        WithinUnit [region] x ∨ WithinUnit rest x := by
      change WithinUnit ([region] ++ rest) x ↔ _
      unfold WithinUnit
      rw [union_iff]
      exact ⟨fun ⟨interval, h⟩ => h.elim (fun h => Or.inl ⟨interval, h⟩) (fun h => Or.inr ⟨interval, h⟩),
        fun h => h.elim (fun ⟨range, h⟩ => ⟨range, Or.inl h⟩) (fun ⟨range, h⟩ => ⟨range, Or.inr h⟩)⟩
    have headIff (x : SignedRatio) : ((ofClosed unitIntervalRows).intersection [region]).Holds (oneValues x) ↔
        WithinUnit [region] x := by
      rw [intersection_iff, ofClosed_iff, unitIntervalRows_iff]
      rfl
    let first : UnitSupremumCheck [region] :=
      match ((ofClosed unitIntervalRows).intersection [region]).check with
      | .excluded impossible => .empty (fun x fits => impossible _ ((headIff _).mpr fits))
      | .feasible point fits => .bounded (regionSupremum region (point 0)
          ((headIff _).mp ((oneValues_restrict point).symm ▸ fits)))
    cases first with
    | empty none =>
      cases unitSupremum rest with
      | empty noMore => exact .empty (fun x holds => ((split x).mp holds).elim (none x) (noMore x))
      | bounded tail =>
        exact .bounded ⟨tail.value, tail.within,
          fun x holds => ((split x).mp holds).elim (fun h => False.elim (none x h)) (tail.bounds x),
          fun x below => by obtain ⟨y, fits, above⟩ := tail.approximation x below
                            exact ⟨y, (split y).mpr (Or.inr fits), above⟩⟩
    | bounded head =>
      cases unitSupremum rest with
      | empty none =>
        exact .bounded ⟨head.value, head.within,
          fun x holds => ((split x).mp holds).elim (head.bounds x) (fun h => False.elim (none x h)),
          fun x below => by obtain ⟨y, fits, above⟩ := head.approximation x below
                            exact ⟨y, (split y).mpr (Or.inl fits), above⟩⟩
      | bounded tail =>
        if order : LE tail.value head.value then
          exact .bounded ⟨head.value, head.within,
            fun x holds => ((split x).mp holds).elim (head.bounds x) (fun h => le_trans (tail.bounds x h) order),
            fun x below => by obtain ⟨y, fits, above⟩ := head.approximation x below
                              exact ⟨y, (split y).mpr (Or.inl fits), above⟩⟩
        else
          exact .bounded ⟨tail.value, tail.within,
            fun x holds => ((split x).mp holds).elim
              (fun h => le_trans (head.bounds x h) ((le_total _ _).resolve_left order)) (tail.bounds x),
            fun x below => by obtain ⟨y, fits, above⟩ := tail.approximation x below
                              exact ⟨y, (split y).mpr (Or.inr fits), above⟩⟩

private def mirror (x : SignedRatio) : SignedRatio := sub one x

private theorem mirror_order (x y : SignedRatio) : LE (mirror y) (mirror x) ↔ LE x y := by
  rw [le_iff_cross, le_iff_cross]
  simp only [mirror, sub, add, neg, one, Nat.one_mul, Int.natCast_one, Int.mul_one,
    Int.mul_add, Int.mul_neg, Int.mul_comm]
  constructor <;> intro ordered <;> omega

private theorem mirror_twice (x : SignedRatio) : Equiv (mirror (mirror x)) x := by
  simp only [mirror, Equiv, sub, add, neg, one, Nat.one_mul, Int.natCast_one, Int.mul_one,
    Int.neg_add, Int.neg_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]
  omega

private theorem mirror_unit (x : SignedRatio) :
    (LE zero (mirror x) ∧ LE (mirror x) one) ↔ (LE zero x ∧ LE x one) := by
  have zeroAtOne : Equiv (mirror one) zero := by decide
  have oneAtZero : Equiv (mirror zero) one := by decide
  rw [← le_congr zeroAtOne (equiv_refl _), ← le_congr (equiv_refl _) oneAtZero,
    mirror_order, mirror_order]
  exact and_comm

private def mirrorAtom (atom : LinearAtom 1) : LinearAtom 1 :=
  ⟨⟨fun i => -atom.row.coefficients i, sub atom.row.bound (scaleInt (atom.row.coefficients 0) one)⟩,
    atom.strict⟩

private theorem mirrorAtom_iff (atom : LinearAtom 1) (x : SignedRatio) :
    (mirrorAtom atom).Holds (oneValues x) ↔ atom.Holds (oneValues (mirror x)) := by
  let c := atom.row.coefficients 0
  let origin := scaleInt c one
  let value := neg (scaleInt c x)
  have reflected : Equiv (dot 1 (mirrorAtom atom).row.coefficients (oneValues x)) value :=
    equiv_trans (dot_one (mirrorAtom atom).row x) (neg_scaleInt c x)
  have original : Equiv (dot 1 atom.row.coefficients (oneValues (mirror x))) (add value origin) :=
    equiv_trans (dot_one atom.row _) (equiv_trans (scaleInt_sub c one x) (add_comm _ _))
  unfold LinearAtom.Holds
  change (if atom.strict then (mirrorAtom atom).row.Strict _ else (mirrorAtom atom).row.Holds _) ↔ _
  split
  · rw [Inequality.strict_iff, Inequality.strict_iff, le_congr (equiv_refl _) reflected,
      le_congr (equiv_refl _) original]
    exact not_congr (sub_le_iff_le_add _ _ _)
  · unfold Inequality.Holds
    rw [le_congr reflected (equiv_refl _), le_congr original (equiv_refl _)]
    exact (add_le_iff_le_sub _ _ _).symm

private def mirrorFormula (formula : LinearFormula 1) : LinearFormula 1 :=
  formula.map (List.map mirrorAtom)

private theorem mirror_formula (formula : LinearFormula 1) (x : SignedRatio) :
    WithinUnit (mirrorFormula formula) x ↔ WithinUnit formula (mirror x) := by
  unfold WithinUnit
  refine and_congr (mirror_unit x).symm ?_
  constructor
  · rintro ⟨region, listed, valid⟩
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨source, member, fun atom inRegion => (mirrorAtom_iff atom x).mp (valid _ (List.mem_map_of_mem inRegion))⟩
  · rintro ⟨region, listed, valid⟩
    refine ⟨_, List.mem_map_of_mem listed, fun atom member => ?_⟩
    obtain ⟨source, inRegion, rfl⟩ := List.mem_map.mp member
    exact (mirrorAtom_iff source x).mpr (valid source inRegion)

private theorem withinUnit_congr (formula : LinearFormula 1) {x y : SignedRatio} (eq : Equiv x y) :
    WithinUnit formula x ↔ WithinUnit formula y := by
  refine and_congr (and_congr (le_congr (equiv_refl _) eq) (le_congr eq (equiv_refl _))) ?_
  have value : ∀ i, Equiv (oneValues x i) (oneValues y i) := by
    intro i
    have atZero : i = 0 := Fin.ext (by have bound := i.isLt; omega)
    rw [atZero, oneValues_zero, oneValues_zero]
    exact eq
  have atom (a : LinearAtom 1) : a.Holds (oneValues x) ↔ a.Holds (oneValues y) := by
    have evaluated := dot_congr _ a.row.coefficients _ _ value
    unfold LinearAtom.Holds
    split
    · rw [Inequality.strict_iff, Inequality.strict_iff, le_congr (equiv_refl _) evaluated]
    · exact le_congr evaluated (equiv_refl _)
  exact exists_congr (fun _ => and_congr Iff.rfl (forall_congr' (fun a =>
    forall_congr' (fun _ => atom a))))

structure UnitInfimum (formula : LinearFormula 1) where
  value : SignedRatio
  within : LE zero value ∧ LE value one
  bounds : ∀ x, WithinUnit formula x → LE value x
  approximation : ∀ x, ¬ LE x value → ∃ y, WithinUnit formula y ∧ LE y x

inductive UnitInfimumCheck (formula : LinearFormula 1) where
  | empty (excludes : ∀ x, ¬ WithinUnit formula x)
  | bounded (result : UnitInfimum formula)

/-- Take the infimum of a union directly. Reflection preserves each
open face, so the existing interval fold skips exactly the empty regions. -/
def unitInfimum (formula : LinearFormula 1) : UnitInfimumCheck formula :=
  match unitSupremum (mirrorFormula formula) with
  | .empty excludes => .empty (fun x within =>
      excludes (mirror x) ((mirror_formula _ _).mpr ((withinUnit_congr _ (mirror_twice x)).mpr within)))
  | .bounded result => .bounded
    { value := mirror result.value
      within := (mirror_unit _).mpr result.within
      bounds := fun x within => by
        have reflected := result.bounds (mirror x)
          ((mirror_formula _ _).mpr ((withinUnit_congr _ (mirror_twice x)).mpr within))
        exact (le_congr (equiv_refl _) (mirror_twice x)).mp ((mirror_order _ _).mpr reflected)
      approximation := fun x above => by
        have below : ¬ LE result.value (mirror x) := fun order =>
          above ((le_congr (mirror_twice x) (equiv_refl _)).mp ((mirror_order _ _).mpr order))
        obtain ⟨y, inside, large⟩ := result.approximation (mirror x) below
        exact ⟨mirror y, (mirror_formula _ _).mp inside,
          (le_congr (equiv_refl _) (mirror_twice x)).mp ((mirror_order _ _).mpr large)⟩ }

end Thesis.Probability.Distros.RationalLinear
