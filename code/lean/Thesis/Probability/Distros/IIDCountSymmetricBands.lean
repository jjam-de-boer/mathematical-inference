import Thesis.Probability.Distros.IIDCountBands
import Thesis.Probability.Distros.RationalLinearPaths
import Thesis.Probability.SignedRatioFiniteSum

/-!
# Signed precision of a checked count band

Clipping an interval to the unit interval leaves membership unchanged
for a probability. The resulting signed inequalities are the two
rows used by the parametric precision checker.
-/

namespace Thesis.Probability.Distros.IIDCount.Design

open SignedRatio RationalLinear

def fraction (design : Design) (count : Nat) : QProb :=
  ⟨count, design.trials, design.nonempty⟩

def precision (design : Design) : SignedRatio := (design.fraction design.radius).toSignedRatio

theorem band_symmetric (design : Design) (count : Nat) (bounded : count ≤ design.trials)
    (value : QProb) (probability : QProb.LE value QProb.one) :
    (design.band count).Contains value ↔
      LE value.toSignedRatio (add (design.fraction count).toSignedRatio design.precision) ∧
      LE (neg value.toSignedRatio) (add (neg (design.fraction count).toSignedRatio) design.precision) := by
  let upper := design.fraction (count + design.radius)
  let lower : SignedRatio := ⟨(count : Int) - (design.radius : Int), design.trials, design.nonempty⟩
  have upperSum : Equiv (add (design.fraction count).toSignedRatio design.precision) upper.toSignedRatio := by
    change Equiv (add ⟨(count : Int), design.trials, _⟩ ⟨(design.radius : Int), design.trials, _⟩)
      ⟨((count + design.radius : Nat) : Int), design.trials, _⟩
    rw [Int.natCast_add]
    exact add_mk_same_den _ _ _ _
  have lowerSum : Equiv (add (neg (design.fraction count).toSignedRatio) design.precision) (neg lower) := by
    change Equiv (add ⟨-(count : Int), design.trials, _⟩ ⟨(design.radius : Int), design.trials, _⟩)
      ⟨-((count : Int) - (design.radius : Int)), design.trials, _⟩
    rw [← show -(count : Int) + (design.radius : Int) = -((count : Int) - (design.radius : Int)) by omega]
    exact add_mk_same_den _ _ _ _
  have lowerIff : QProb.LE (design.band count).lower value ↔ LE lower value.toSignedRatio := by
    have fits : count - design.radius ≤ design.trials := Nat.le_trans (Nat.sub_le ..) bounded
    change QProb.LE (design.fraction (min design.trials (count - design.radius))) value ↔ _
    rw [Nat.min_eq_right fits]
    by_cases enough : design.radius ≤ count
    · have signed : (design.fraction (count - design.radius)).toSignedRatio = lower := by
        unfold fraction QProb.toSignedRatio lower
        rw [Int.ofNat_sub enough]
      rw [← signed, toSignedRatio_le_iff]
    · have zeroCount : count - design.radius = 0 := by omega
      have atZero : LE lower zero := (le_zero_iff_nonpositive _).mpr (by dsimp [lower]; omega)
      have nonnegative : LE zero value.toSignedRatio := (toSignedRatio_le_iff _ _).mpr (QProb.zero_le _)
      rw [zeroCount]
      exact ⟨fun _ => le_trans atZero nonnegative, fun _ => by
        change 0 * value.den ≤ value.num * design.trials
        simp⟩
  have upperIff : QProb.LE value (design.band count).upper ↔ LE value.toSignedRatio upper.toSignedRatio := by
    change QProb.LE value (design.fraction (min design.trials (count + design.radius))) ↔ _
    by_cases within : count + design.radius ≤ design.trials
    · rw [Nat.min_eq_right within, toSignedRatio_le_iff]
    · have over : design.trials ≤ count + design.radius := by omega
      rw [Nat.min_eq_left over]
      have equalsOne : QProb.Equiv (design.fraction design.trials) QProb.one := by
        simp [fraction, QProb.Equiv, QProb.one]
      have holds := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm equalsOne) probability
      exact ⟨fun h => (toSignedRatio_le_iff _ _).mpr
          (QProb.le_trans h (QProb.le_of_same_den rfl over)), fun _ => holds⟩
  constructor
  · intro inside
    exact ⟨(le_congr (equiv_refl _) upperSum).mpr (upperIff.mp inside.2),
      (le_congr (equiv_refl _) lowerSum).mpr ((neg_le_neg_iff _ _).mpr (lowerIff.mp inside.1))⟩
  · intro inside
    exact ⟨lowerIff.mpr ((neg_le_neg_iff _ _).mp ((le_congr (equiv_refl _) lowerSum).mp inside.2)),
      upperIff.mpr ((le_congr (equiv_refl _) upperSum).mp inside.1)⟩

/-- Use a cohort size divisible by the denominator of the certified
radius, so the count radius realizes that precision exactly. -/
def atPrecision (radius : QProb) (positive : 0 < radius.num) (multiple : Nat) (nonzero : 0 < multiple) : Design :=
  ⟨radius.den * multiple, Nat.mul_pos radius.den_pos nonzero,
    radius.num * multiple, Nat.mul_pos positive nonzero⟩

theorem atPrecision_exact (radius : QProb) (positive : 0 < radius.num) (multiple : Nat) (nonzero : 0 < multiple) :
    Equiv (atPrecision radius positive multiple nonzero).precision radius.toSignedRatio := by
  apply QProb.toSignedRatio_congr
  change radius.num * multiple * radius.den = radius.num * (radius.den * multiple)
  ac_rfl

/-- A declared budget is met whenever the indicated integer bound on
the number of denominator-sized blocks holds. -/
theorem atPrecision_budget (radius : QProb) (positive : 0 < radius.num) (multiple : Nat) (nonzero : 0 < multiple)
    (cells : Nat) (budget : QProb)
    (enough : cells * radius.den * budget.den ≤ budget.num * radius.num * radius.num * multiple) :
    QProb.LE ((atPrecision radius positive multiple nonzero).failureBound cells) budget := by
  have scaled := Nat.mul_le_mul_right multiple enough
  change cells * (radius.den * multiple) * budget.den ≤ budget.num * ((radius.num * multiple) * (radius.num * multiple))
  calc
    _ = cells * radius.den * budget.den * multiple := by ac_rfl
    _ ≤ budget.num * radius.num * radius.num * multiple * multiple := scaled
    _ = _ := by ac_rfl

end Thesis.Probability.Distros.IIDCount.Design

namespace Thesis.Probability.Distros

/-- Every atom of the fixed-size IID sample has the declared length,
including atoms stored with zero weight. -/
theorem iidWordDistro_atom_length (population : Distro A) (trials : Nat)
    (word : List A) (weight : Nat) (listed : (word, weight) ∈ (iidWordDistro population trials).record.atoms) :
    word.length = trials := by
  induction trials generalizing word weight with
  | zero =>
    change (word, weight) ∈ [([], 1)] at listed
    have same := congrArg Prod.fst (List.mem_singleton.mp listed)
    simpa [same]
  | succ n ih =>
    change (word, weight) ∈
      ((FiniteProbRecord.weightedCartesian population.record.atoms (iidWordDistro population n).record.atoms).map
        (fun atom => (atom.1.1 :: atom.1.2, atom.2))) at listed
    obtain ⟨atom, pair, reading⟩ := List.mem_map.mp listed
    obtain ⟨head, _, fromTail⟩ := List.mem_flatMap.mp pair
    obtain ⟨tail, tailListed, same⟩ := List.mem_map.mp fromTail
    subst atom
    have read := congrArg Prod.fst reading
    change head.1 :: tail.1 = word at read
    rw [← read, List.length_cons, ih tail.1 tail.2 tailListed]

end Thesis.Probability.Distros
