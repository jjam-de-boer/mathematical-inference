import Thesis.Probability.Distros.RationalLinearFormula
import Thesis.Probability.Distros.RationalFibreUpper

/-!
# Symbolic projection of open rational regions

Introduce a positive shared margin for the strict rows. After ordinary
closed projection of the variable, a margin can be positive exactly
when its closed fiber is feasible and all upper endpoints exceed zero.
Those conditions are themselves finitely many closed and strict rows
in the retained variables. Thus no enumeration of rational results is
needed even when a design has infinitely many exact readings.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private theorem projected_iff (rows : List (Inequality (n + 1))) (point : Fin n → SignedRatio) :
    Satisfies (projectPrefix n 1 rows) point ↔ ∃ last, Satisfies rows (extend point last) := by
  refine (projectPrefix_iff n 1 rows point).trans ?_
  constructor
  · intro ⟨full, holds, keeps⟩
    have same : (fun i : Fin n => full i.castSucc) = point := funext keeps
    refine ⟨full (Fin.last n), ?_⟩
    rw [← same, extend_restrict]
    exact holds
  · rintro ⟨last, holds⟩
    exact ⟨extend point last, holds, extend_castSucc point last⟩

private def weakRegion (rows : List (Inequality n)) : LinearRegion n :=
  rows.map (fun row => ⟨row, false⟩)

private theorem weak_iff (rows : List (Inequality n)) (point : Fin n → SignedRatio) :
    (weakRegion rows).Holds point ↔ Satisfies rows point := by
  constructor
  · intro holds row mem
    exact holds ⟨row, false⟩ (List.mem_map_of_mem mem)
  · intro holds atom mem
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp mem
    exact holds row listed

private def positiveProjection (rows : List (Inequality (n + 1))) : LinearRegion n :=
  weakRegion (projectPrefix n 1 rows) ++
    (upperGuards rows zero).map (fun row => (⟨row, false⟩ : LinearAtom n).complement)

private theorem positive_iff (rows : List (Inequality (n + 1))) (point : Fin n → SignedRatio) :
    (positiveProjection rows).Holds point ↔ ∃ last, Satisfies rows (extend point last) ∧ ¬ LE last zero := by
  rw [positiveProjection, LinearRegion.append_iff, weak_iff, projected_iff]
  constructor
  · rintro ⟨⟨seed, fits⟩, guards⟩
    cases fibreUpper rows point seed fits with
    | unbounded beyond =>
      let large := beyond zero
      exact ⟨large.val, large.property⟩
    | attained maximum admitted _ source =>
      obtain ⟨row, listed, sign, equal⟩ := source
      have member : row.upperGuard zero ∈ upperGuards rows zero :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, decide_eq_true sign⟩)
      have forbidden := (LinearAtom.complement_iff ⟨row.upperGuard zero, false⟩ point).mp
        (guards _ (List.mem_map_of_mem member))
      exact ⟨maximum, admitted, fun small => forbidden ((row.upperGuard_iff zero point sign).mpr (equal ▸ small))⟩
  · rintro ⟨last, valid, positive⟩
    refine ⟨⟨last, valid⟩, fun atom listed => ?_⟩
    obtain ⟨guard, member, rfl⟩ := List.mem_map.mp listed
    apply (LinearAtom.complement_iff ⟨guard, false⟩ point).mpr
    intro bound
    have implies := (fibre_safe_iff rows point last zero valid).mpr ⟨guard, member, bound⟩
    exact positive (implies last valid)

/-- Put the margin last after projecting out the original variable. -/
private def rotateMargin (row : Inequality (n + 1)) : Inequality (n + 1) :=
  ⟨fun i => if h : i.val < n then row.coefficients (⟨i.val, h⟩ : Fin n).succ else row.coefficients 0, row.bound⟩

private theorem rotateMargin_iff (row : Inequality (n + 1)) (point : Fin n → SignedRatio) (margin : SignedRatio) :
    (rotateMargin row).Holds (extend point margin) ↔ row.Holds (prepend margin point) := by
  unfold Inequality.Holds
  rw [dot_extend]
  have pivot : (rotateMargin row).coefficients (Fin.last n) = row.coefficients 0 := by
    simp [rotateMargin]
  have earlier : (fun i : Fin n => (rotateMargin row).coefficients i.castSucc) = (fun i => row.coefficients i.succ) := by
    funext i
    simp [rotateMargin, i.isLt]
    rfl
  rw [pivot, earlier]
  change LE (add (scaleInt (row.coefficients 0) margin) (dot n (fun i => row.coefficients i.succ) point)) row.bound ↔ _
  have expanded := dot_prepend (row.coefficients 0) (fun i => row.coefficients i.succ) (prepend margin point)
  rw [prepend_restrict row.coefficients] at expanded
  simp only [prepend_zero, prepend_succ] at expanded
  exact le_congr (equiv_symm expanded) (equiv_refl _)

private theorem margin_extend (point : Fin n → SignedRatio) (margin last : SignedRatio) :
    prepend margin (extend point last) = extend (prepend margin point) last := by
  let full := prepend margin (extend point last)
  have initial : (fun i : Fin (n + 1) => full i.castSucc) = prepend margin point := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change full j.succ.castSucc = prepend margin point j.succ
      rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
      simp only [full, prepend_succ, extend_castSucc]
  have lastValue : full (Fin.last (n + 1)) = last := by
    rw [show Fin.last (n + 1) = (Fin.last n).succ from Fin.ext rfl]
    simp only [full, prepend_succ, extend_last]
  change full = extend (prepend margin point) last
  rw [← initial, ← lastValue]
  exact (extend_restrict full).symm

private def projectWithMargin (region : LinearRegion (n + 1)) : LinearRegion n :=
  let margin := marginSystem region.closedRows region.strictRows
  positiveProjection ((projectPrefix (n + 1) 1 margin).map rotateMargin)

private theorem projectWithMargin_iff (region : LinearRegion (n + 1)) (point : Fin n → SignedRatio) :
    (projectWithMargin region).Holds point ↔ ∃ last, region.Holds (extend point last) := by
  let system := marginSystem region.closedRows region.strictRows
  let projected := projectPrefix (n + 1) 1 system
  have rotated (margin : SignedRatio) :
      Satisfies (projected.map rotateMargin) (extend point margin) ↔
        Satisfies projected (prepend margin point) := by
    constructor
    · intro holds row mem
      exact (rotateMargin_iff row point margin).mp (holds _ (List.mem_map_of_mem mem))
    · intro holds row mem
      obtain ⟨original, listed, rfl⟩ := List.mem_map.mp mem
      exact (rotateMargin_iff original point margin).mpr (holds original listed)
  change (positiveProjection (projected.map rotateMargin)).Holds point ↔ _
  rw [positive_iff]
  constructor
  · rintro ⟨margin, admitted, positive⟩
    obtain ⟨last, fits⟩ := (projected_iff system (prepend margin point)).mp ((rotated margin).mp admitted)
    rw [← margin_extend] at fits
    have original := (marginSystem_iff _ _ _).mp fits
    simp only [prepend_zero, prepend_succ] at original
    refine ⟨last, (region.rows_iff _).mpr ⟨original.1, ?_⟩⟩
    intro row listed
    change 0 < (row.slack (extend point last)).num
    by_cases strict : 0 < (row.slack (extend point last)).num
    · exact strict
    · exact False.elim (positive (le_trans (original.2.1 row listed)
        ((le_zero_iff_nonpositive (row.slack (extend point last))).mpr (Int.le_of_not_gt strict))))
  · rintro ⟨last, valid⟩
    obtain ⟨weak, strict⟩ := (region.rows_iff _).mp valid
    obtain ⟨margin, fits, positive⟩ := encodeMarginAt _ _ _ weak strict
    rw [margin_extend] at fits
    exact ⟨margin, (rotated margin).mpr ((projected_iff system _).mpr ⟨last, fits⟩), positive⟩

/-- Closed conjunctions use the existing pruned projection, which can
eliminate through equality rows without introducing an extra margin. -/
def LinearRegion.projectLast (region : LinearRegion (n + 1)) : LinearRegion n :=
  if region.strictRows.isEmpty then weakRegion (projectPrefix n 1 region.closedRows)
  else projectWithMargin region

theorem LinearRegion.projectLast_iff (region : LinearRegion (n + 1)) (point : Fin n → SignedRatio) :
    region.projectLast.Holds point ↔ ∃ last, region.Holds (extend point last) := by
  unfold LinearRegion.projectLast
  split
  · rename_i closed
    rw [weak_iff, projected_iff]
    apply exists_congr
    intro last
    refine ⟨fun holds => (region.rows_iff _).mpr ⟨holds, ?_⟩, fun holds => ((region.rows_iff _).mp holds).1⟩
    intro row listed
    have empty := List.isEmpty_iff.mp closed
    exact False.elim (List.not_mem_nil (empty ▸ listed))
  · exact projectWithMargin_iff region point

namespace LinearFormula

private theorem projectLast_iff (formula : LinearFormula (n + 1)) (point : Fin n → SignedRatio) :
    Holds (formula.map LinearRegion.projectLast) point ↔ ∃ last, formula.Holds (extend point last) := by
  constructor
  · rintro ⟨region, listed, valid⟩
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨last, fits⟩ := (source.projectLast_iff point).mp valid
    exact ⟨last, source, member, fits⟩
  · rintro ⟨last, region, listed, valid⟩
    exact ⟨region.projectLast, List.mem_map_of_mem listed, (region.projectLast_iff point).mpr ⟨last, valid⟩⟩

/-- Eliminate a trailing block from a finite union. Each alternative
keeps its own open boundary and any remaining parameter coordinates. -/
def existsSuffix (kept : Nat) : (count : Nat) → LinearFormula (kept + count) → LinearFormula kept
  | 0, formula => formula
  | count + 1, formula => existsSuffix kept count (formula.map LinearRegion.projectLast)

theorem existsSuffix_iff (kept count : Nat) (formula : LinearFormula (kept + count))
    (point : Fin kept → SignedRatio) :
    (existsSuffix kept count formula).Holds point ↔
      ∃ whole, formula.Holds whole ∧ ∀ i, whole (i.castAdd count) = point i := by
  induction count with
  | zero =>
    exact ⟨fun holds => ⟨point, holds, fun _ => rfl⟩, fun ⟨whole, fits, keeps⟩ =>
      (funext keeps : whole = point) ▸ fits⟩
  | succ count ih =>
    rw [existsSuffix, ih]
    constructor
    · rintro ⟨earlier, holds, keeps⟩
      obtain ⟨last, valid⟩ := (projectLast_iff formula earlier).mp holds
      exact ⟨extend earlier last, valid, fun i => (extend_castSucc earlier last (i.castAdd count)).trans (keeps i)⟩
    · rintro ⟨whole, fits, keeps⟩
      let earlier := fun i : Fin (kept + count) => whole i.castSucc
      refine ⟨earlier, (projectLast_iff formula earlier).mpr ⟨whole (Fin.last _), ?_⟩, keeps⟩
      have restores : extend earlier (whole (Fin.last (kept + count))) = whole := extend_restrict whole
      exact restores.symm ▸ fits

theorem existsSuffix_addCases (kept count : Nat) (formula : LinearFormula (kept + count))
    (point : Fin kept → SignedRatio) :
    (existsSuffix kept count formula).Holds point ↔
      ∃ extra : Fin count → SignedRatio, formula.Holds (Fin.addCases point extra) := by
  refine (existsSuffix_iff kept count formula point).trans ?_
  constructor
  · rintro ⟨whole, fits, keeps⟩
    let extra := fun i : Fin count => whole (i.natAdd kept)
    refine ⟨extra, ?_⟩
    have same : Fin.addCases point extra = whole := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, keeps]
      · rw [Fin.addCases_right]
    exact same.symm ▸ fits
  · rintro ⟨extra, fits⟩
    let joined : Fin (kept + count) → SignedRatio := Fin.addCases point extra
    have holds : formula.Holds joined := fits
    refine ⟨joined, holds, fun i => ?_⟩
    change (Fin.addCases (motive := fun _ => SignedRatio) point extra) (i.castAdd count) = point i
    exact Fin.addCases_left (motive := fun _ => SignedRatio) (left := point) (right := extra) i

end LinearFormula

end Thesis.Probability.Distros.RationalLinear
