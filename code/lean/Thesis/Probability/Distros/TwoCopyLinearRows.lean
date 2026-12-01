import Thesis.Probability.Distros.RationalLinearObjective
import Thesis.Probability.Distros.RationalLinearBounds

/-!
# Linear rows on two copies of a finite population

Each block has its own mass vector. Block-local inequalities constrain
one population, and agreement rows impose equality of a measured linear
quantity across the two populations.
-/

namespace Thesis.Probability.Distros.RationalLinear

theorem dot_split (m n : Nat) (coefficients : Fin (m + n) → Int)
    (values : Fin (m + n) → SignedRatio) :
    SignedRatio.Equiv (dot (m + n) coefficients values)
      (SignedRatio.add
        (dot n (fun i => coefficients (Fin.natAdd m i)) (fun i => values (Fin.natAdd m i)))
        (dot m (fun i => coefficients (Fin.castAdd n i)) (fun i => values (Fin.castAdd n i)))) := by
  induction n with
  | zero => exact SignedRatio.equiv_symm (SignedRatio.zero_add _)
  | succ n ih =>
    exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _)
      (ih (fun i => coefficients i.castSucc) (fun i => values i.castSucc)))
      (SignedRatio.equiv_symm (SignedRatio.add_assoc _ _ _))

theorem dot_blocks (left : Fin m → Int) (right : Fin n → Int) (values : Fin (m + n) → SignedRatio) :
    SignedRatio.Equiv (dot (m + n) (Fin.addCases left right) values)
      (SignedRatio.add (dot n right (fun i => values (Fin.natAdd m i)))
        (dot m left (fun i => values (Fin.castAdd n i)))) := by
  simpa only [Fin.addCases_left, Fin.addCases_right] using dot_split m n (Fin.addCases left right) values

def Inequality.leftBlock (n : Nat) (row : Inequality m) : Inequality (m + n) :=
  ⟨Fin.addCases row.coefficients (fun _ => 0), row.bound⟩

def Inequality.rightBlock (m : Nat) (row : Inequality n) : Inequality (m + n) :=
  ⟨Fin.addCases (fun _ => 0) row.coefficients, row.bound⟩

theorem dot_leftBlock (n : Nat) (coefficients : Fin m → Int) (values : Fin (m + n) → SignedRatio) :
    SignedRatio.Equiv (dot (m + n) (Fin.addCases coefficients (fun _ => 0)) values)
      (dot m coefficients (fun i => values (Fin.castAdd n i))) :=
  SignedRatio.equiv_trans (dot_blocks coefficients (fun _ => 0) values)
    (SignedRatio.equiv_trans (SignedRatio.add_congr (dot_zero n _) (SignedRatio.equiv_refl _))
      (SignedRatio.zero_add _))

theorem dot_rightBlock (m : Nat) (coefficients : Fin n → Int) (values : Fin (m + n) → SignedRatio) :
    SignedRatio.Equiv (dot (m + n) (Fin.addCases (fun _ => 0) coefficients) values)
      (dot n coefficients (fun i => values (Fin.natAdd m i))) :=
  SignedRatio.equiv_trans (dot_blocks (fun _ => 0) coefficients values)
    (SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) (dot_zero m _))
      (SignedRatio.add_zero _))

theorem Inequality.leftBlock_iff (n : Nat) (row : Inequality m) (values : Fin (m + n) → SignedRatio) :
    (row.leftBlock n).Holds values ↔ row.Holds (fun i => values (Fin.castAdd n i)) :=
  SignedRatio.le_congr (dot_leftBlock n row.coefficients values) (SignedRatio.equiv_refl _)

theorem Inequality.rightBlock_iff (m : Nat) (row : Inequality n) (values : Fin (m + n) → SignedRatio) :
    (row.rightBlock m).Holds values ↔ row.Holds (fun i => values (Fin.natAdd m i)) :=
  SignedRatio.le_congr (dot_rightBlock m row.coefficients values) (SignedRatio.equiv_refl _)

/-- Equate one linear evaluation of the left block with another of the
right block. The two blocks may have different sizes. -/
def blockEqualityRows (left : Fin m → Int) (right : Fin n → Int) : List (Inequality (m + n)) :=
  [⟨Fin.addCases left (fun i => -(right i)), SignedRatio.zero⟩,
    ⟨Fin.addCases (fun i => -(left i)) right, SignedRatio.zero⟩]

private theorem sub_le_zero_iff (left right : SignedRatio) :
    SignedRatio.LE (SignedRatio.sub left right) SignedRatio.zero ↔ SignedRatio.LE left right := by
  change SignedRatio.LE (SignedRatio.add left (SignedRatio.neg right)) SignedRatio.zero ↔ _
  rw [SignedRatio.add_le_iff_le_sub]
  exact SignedRatio.le_congr (SignedRatio.equiv_refl _)
    (SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) (SignedRatio.neg_neg _))
      (SignedRatio.zero_add _))

theorem blockEqualityRows_iff (leftRow : Fin m → Int) (rightRow : Fin n → Int)
    (values : Fin (m + n) → SignedRatio) :
    Satisfies (blockEqualityRows leftRow rightRow) values ↔
      SignedRatio.Equiv (dot m leftRow (fun i => values (Fin.castAdd n i)))
        (dot n rightRow (fun i => values (Fin.natAdd m i))) := by
  let left := dot m leftRow (fun i => values (Fin.castAdd n i))
  let right := dot n rightRow (fun i => values (Fin.natAdd m i))
  let upper : Inequality (m + n) := ⟨Fin.addCases leftRow (fun i => -(rightRow i)), SignedRatio.zero⟩
  let lower : Inequality (m + n) := ⟨Fin.addCases (fun i => -(leftRow i)) rightRow, SignedRatio.zero⟩
  have upperIff : upper.Holds values ↔ SignedRatio.LE left right := by
    refine (SignedRatio.le_congr ?_ (SignedRatio.equiv_refl _)).trans (sub_le_zero_iff left right)
    exact SignedRatio.equiv_trans (dot_blocks leftRow (fun i => -rightRow i) values)
      (SignedRatio.equiv_trans (SignedRatio.add_congr (dot_neg_coefficients n rightRow _) (SignedRatio.equiv_refl _))
        (SignedRatio.add_comm _ _))
  have lowerIff : lower.Holds values ↔ SignedRatio.LE right left := by
    refine (SignedRatio.le_congr ?_ (SignedRatio.equiv_refl _)).trans (sub_le_zero_iff right left)
    exact SignedRatio.equiv_trans (dot_blocks (fun i => -leftRow i) rightRow values)
      (SignedRatio.add_congr (SignedRatio.equiv_refl _) (dot_neg_coefficients m leftRow _))
  change Satisfies [upper, lower] values ↔ SignedRatio.Equiv left right
  constructor
  · intro fits
    exact SignedRatio.equiv_of_le_of_le (upperIff.mp (fits upper (List.mem_cons_self ..)))
      (lowerIff.mp (fits lower (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · intro same row member
    rcases List.mem_cons.mp member with rfl | tail
    · exact upperIff.mpr ((SignedRatio.le_congr (SignedRatio.equiv_refl _) same).mp (SignedRatio.le_refl _))
    · have sameRow := List.mem_singleton.mp tail
      subst row
      exact lowerIff.mpr ((SignedRatio.le_congr same (SignedRatio.equiv_refl _)).mp (SignedRatio.le_refl _))

def agreementRows (coefficients : Fin n → Int) : List (Inequality (n + n)) :=
  blockEqualityRows coefficients coefficients

theorem agreementRows_iff (coefficients : Fin n → Int) (values : Fin (n + n) → SignedRatio) :
    Satisfies (agreementRows coefficients) values ↔
      SignedRatio.Equiv (dot n coefficients (fun i => values (Fin.castAdd n i)))
        (dot n coefficients (fun i => values (Fin.natAdd n i))) :=
  blockEqualityRows_iff coefficients coefficients values

inductive UpperCheck (rows : List (Inequality n)) (coefficients : Fin n → Int) (threshold : SignedRatio) where
  | bounded (holds : ∀ values, Satisfies rows values → SignedRatio.LE (dot n coefficients values) threshold)
  | violates (values : Fin n → SignedRatio) (fits : Satisfies rows values)
      (above : ¬ SignedRatio.LE (dot n coefficients values) threshold)

/-- Decide a strict violation by the attained rational upper endpoint of
a feasible closed system. Equality with the threshold belongs to the
bounded branch. -/
def checkUpper (rows : List (Inequality n)) (coefficients : Fin n → Int)
    (threshold lo hi : SignedRatio) (seed : Fin n → SignedRatio) (seedFits : Satisfies rows seed)
    (outer : ∀ values, Satisfies rows values →
      SignedRatio.LE lo (dot n coefficients values) ∧ SignedRatio.LE (dot n coefficients values) hi) :
    UpperCheck rows coefficients threshold := by
  let system := (rows.map Inequality.weaken ++ objectiveRows coefficients) ++
    [headRow n (-1) (SignedRatio.neg lo), headRow n 1 hi]
  let extendObjective (values : Fin n → SignedRatio) := prepend (dot n coefficients values) values
  have extendedFits (values : Fin n → SignedRatio) (fits : Satisfies rows values) :
      Satisfies system (extendObjective values) := by
    intro row member
    rcases List.mem_append.mp member with original | ends
    · rcases List.mem_append.mp original with mass | objective
      · obtain ⟨originalRow, listed, rfl⟩ := List.mem_map.mp mass
        apply (originalRow.holds_weaken_iff _).mpr
        simpa only [extendObjective, prepend_succ] using fits originalRow listed
      · apply (objectiveRows_iff _ _).mpr ?_ row objective
        simp only [extendObjective, prepend_zero, prepend_succ]
        exact SignedRatio.equiv_refl _
    · rcases List.mem_cons.mp ends with rfl | last
      · apply (headRow_holds_iff _ _ _ _).mpr
        rw [show extendObjective values 0 = dot n coefficients values from prepend_zero _ _]
        exact (SignedRatio.le_congr (minus_one_scaleInt _) (SignedRatio.equiv_refl _)).mpr
          ((SignedRatio.neg_le_neg_iff _ _).mpr (outer values fits).1)
      · have lastRow := List.mem_singleton.mp last
        subst row
        apply (headRow_holds_iff _ _ _ _).mpr
        rw [show extendObjective values 0 = dot n coefficients values from prepend_zero _ _]
        exact (SignedRatio.le_congr (SignedRatio.one_scaleInt _) (SignedRatio.equiv_refl _)).mpr
          (outer values fits).2
  let endpoints := sharpRange n system (extendObjective seed) (extendedFits seed seedFits) lo hi
    (List.mem_append_right _ (List.mem_cons_self ..))
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  if within : SignedRatio.LE (endpoints.upper 0) threshold then
    exact .bounded (fun values fits =>
      SignedRatio.le_trans (endpoints.bounds _ (extendedFits values fits)).2 within)
  else
    let values : Fin n → SignedRatio := fun i => endpoints.upper i.succ
    have fits : Satisfies rows values := by
      intro row listed
      exact (row.holds_weaken_iff _).mp (endpoints.upper_valid _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem listed))))
    have achieved := (objectiveRows_iff _ _).mp (fun row listed =>
      endpoints.upper_valid row (List.mem_append_left _ (List.mem_append_right _ listed)))
    exact .violates values fits (fun claimed => within
      ((SignedRatio.le_congr (SignedRatio.equiv_symm achieved) (SignedRatio.equiv_refl _)).mp claimed))

end Thesis.Probability.Distros.RationalLinear
