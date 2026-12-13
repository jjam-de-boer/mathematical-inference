import Thesis.Examples.WholeHostPrecision
import Thesis.Probability.Distros.RationalHostReportReduction

/-!
# Remove a redundant paired reading from the worst-case precision search

The six-category benchmark has one Boolean reading and a paired repeat
on the same unit. The diagonal pair categories duplicate the Boolean
ones. The off-diagonals have zero probability, even when valid reports
put positive center mass there. An arbitrary long report restricts
to the single-trial report. To reproduce a short report put its two
coordinates on the diagonal and put zero off it. This preserves the
short report's entire band for every nonnegative radius.
-/

namespace Thesis.Examples.WholeHostRepeatedReport

open Probability Probability.Distros RationalLinear SignedRatio
open Causality.WholeHost
open Thesis.Examples.WholeHostPrecision

private def short : HostPrecisionProblem 2 2 2 4 := design.precision protocol tolerance [tagOne]
private def long : HostPrecisionProblem 6 2 2 4 := mixedDesign.precision protocol tolerance [tagOne]

private def restrictCenter (center : Fin 6 → SignedRatio) : Fin 2 → SignedRatio :=
  fun i => center (i.castAdd 4)

private def repeatCategories (center : Fin 2 → SignedRatio) : Fin 4 → SignedRatio :=
  fun i => if i = 0 then center 0 else if i = 3 then center 1 else zero

private def reproduceCenter (center : Fin 2 → SignedRatio) : Fin 6 → SignedRatio :=
  fun i => Fin.addCases (motive := fun _ => SignedRatio) center (repeatCategories center) i

private theorem restrictReproduce (center : Fin 2 → SignedRatio) : restrictCenter (reproduceCenter center) = center := by
  funext i
  simp only [restrictCenter, reproduceCenter, Fin.addCases_left]

private theorem leftRows_iff (rows : List (Inequality n)) (point : Fin (n + m) → SignedRatio) :
    Satisfies (rows.map (Inequality.leftBlock m)) point ↔ Satisfies rows (fun i => point (i.castAdd m)) := by
  constructor
  · intro all row listed
    exact (row.leftBlock_iff m point).mp (all _ (List.mem_map_of_mem listed))
  · intro all row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (source.leftBlock_iff m point).mpr (all source member)

private theorem rightRows_iff (rows : List (Inequality m)) (point : Fin (n + m) → SignedRatio) :
    Satisfies (rows.map (Inequality.rightBlock n)) point ↔ Satisfies rows (fun i => point (i.natAdd n)) := by
  constructor
  · intro all row listed
    exact (row.rightBlock_iff n point).mp (all _ (List.mem_map_of_mem listed))
  · intro all row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (source.rightBlock_iff n point).mpr (all source member)

private theorem shortDomain (c : Fin 2 → SignedRatio) : Satisfies short.centerRows c ↔ Simplex c := by
  change Satisfies ((simplexRows 2).map (Inequality.leftBlock 0)) c ↔ _
  exact (leftRows_iff (n := 2) (m := 0) (simplexRows 2) c).trans (satisfies_simplex_iff 2 c)

private theorem longDomain (c : Fin 6 → SignedRatio) :
    Satisfies long.centerRows c ↔ Simplex (restrictCenter c) ∧ Simplex (fun i : Fin 4 => c (i.natAdd 2)) := by
  change Satisfies ((simplexRows 2).map (Inequality.leftBlock 4) ++
      ((simplexRows 4).map (Inequality.leftBlock 0)).map (Inequality.rightBlock 2)) c ↔ _
  rw [HostDesignProblem.appendRows_iff, leftRows_iff, rightRows_iff, leftRows_iff,
    satisfies_simplex_iff, satisfies_simplex_iff] <;> rfl

private theorem repeatedSimplex (c : Fin 2 → SignedRatio) (legal : Simplex c) : Simplex (repeatCategories c) := by
  constructor
  · intro i
    unfold repeatCategories
    split
    · exact legal.1 0
    · split
      · exact legal.1 1
      · exact Int.le_refl 0
  · let baseline := add (scaleInt 1 (c 0)) zero
    have drop (x : SignedRatio) : Equiv (add (scaleInt 1 zero) x) x :=
      equiv_trans (add_congr (scaleInt_zero 1) (equiv_refl _)) (zero_add _)
    change Equiv (add (scaleInt 1 (c 1)) (add (scaleInt 1 zero) (add (scaleInt 1 zero) baseline))) one
    exact equiv_trans (add_congr (equiv_refl _) (equiv_trans (drop _) (drop _))) legal.2

private def category (i : Fin 6) : Option (Fin 2) :=
  if i = 0 ∨ i = 2 then some 0 else if i = 1 ∨ i = 5 then some 1 else none

private theorem rowAgreement (i : Fin 6) (j : Fin 2) :
    long.host.readings i j = (category i).elim 0 (fun k => short.host.readings k j) := by
  revert i j
  decide +kernel

private theorem centersAgree (center : Fin 2 → SignedRatio) (i : Fin 6) :
    reproduceCenter center i = (category i).elim zero center := by
  have indices : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases indices i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restricts (center : Fin 6 → SignedRatio) (radius : SignedRatio) (p : Fin 2 → SignedRatio)
    (reads : long.host.InBand center (fun _ => radius) p) :
    short.host.InBand (restrictCenter center) (fun _ => radius) p := by
  intro i
  have select : category (i.castAdd 4) = some i := by
    revert i
    decide +kernel
  have agree : long.host.readings (i.castAdd 4) = short.host.readings i := by
    funext j
    rw [rowAgreement, select]
    rfl
  simpa only [restrictCenter, agree] using reads (i.castAdd 4)

def reduction : HostPrecisionProblem.ReportReduction long short where
  restrict := restrictCenter
  reproduce := reproduceCenter
  originals := rfl
  serves := fun _ _ => Iff.rfl
  validRestriction := fun c fit => (shortDomain _).mpr ((longDomain c).mp fit).1
  validReproduction := fun c fit => by
    have proper := (shortDomain c).mp fit
    apply (longDomain _).mpr
    have later : (fun i : Fin 4 => reproduceCenter c (i.natAdd 2)) = repeatCategories c := by
      funext i
      simp only [reproduceCenter, Fin.addCases_right]
    rw [restrictReproduce, later]
    exact ⟨proper, repeatedSimplex c proper⟩
  restrictsBand := restricts
  reproducesBand := fun c radius p nonnegative => by
    constructor
    · intro reads
      have small := restricts (reproduceCenter c) radius p reads
      exact restrictReproduce c ▸ small
    · intro reads i
      have agrees : long.host.readings i = (category i).elim (fun _ => 0) short.host.readings :=
        funext (fun j => by cases mapped : category i <;> simpa only [mapped] using rowAgreement i j)
      rw [agrees, centersAgree]
      cases mapped : category i with
      | some kept => exact reads kept
      | none =>
        change LE (dot 2 (fun _ => 0) p) (add zero radius) ∧
          LE (neg (dot 2 (fun _ => 0) p)) (add (neg zero) radius)
        have ignored : Equiv (dot 2 (fun _ => 0) p) zero := dot_zero _ _
        have negativeZero : Equiv (neg zero) zero := by decide
        exact ⟨(le_congr ignored (zero_add radius)).mpr nonnegative,
          (le_congr (equiv_trans (neg_congr ignored) negativeZero)
            (equiv_trans (add_congr negativeZero (equiv_refl _)) (zero_add radius))).mpr nonnegative⟩

/-- This is a threshold of the six-category native design, with the
replay proof supplied by the checked duplicate-category reduction. -/
def reducedThreshold : mixedDesign.PrecisionCheck protocol tolerance [tagOne] :=
  mixedDesign.checkPrecisionReduced protocol tolerance [tagOne] design reduction

end Thesis.Examples.WholeHostRepeatedReport
