import Thesis.Probability.Distros.RationalHostDesign
import Thesis.Probability.Distros.RationalToleranceBoundary

/-!
# Bands of readings and exact constraints on a common macro

A macro must serve the entire band-compatible class. An equality forced
by retention or by every admissible coupling can therefore obstruct
synthesis even when every individual original law admits a macro.
-/

namespace Thesis.Probability.Distros.RationalLinear.HostDesignProblem

open SignedRatio

variable {read targetCount old joint : Nat} (host : HostDesignProblem read targetCount old joint)

def InBand (center radii : Fin read → SignedRatio) (population : Fin old → SignedRatio) : Prop :=
  ∀ i, LE (dot old (host.readings i) population) (add (center i) (radii i)) ∧
    LE (neg (dot old (host.readings i) population)) (add (neg (center i)) (radii i))

def bandRows (center radii : Fin read → SignedRatio) : List (Inequality old) :=
  (List.finRange read).flatMap fun i =>
    [⟨host.readings i, add (center i) (radii i)⟩,
      ⟨fun j => -host.readings i j, add (neg (center i)) (radii i)⟩]

theorem bandRows_iff (center radii : Fin read → SignedRatio) (population : Fin old → SignedRatio) :
    Satisfies (host.bandRows center radii) population ↔ host.InBand center radii population := by
  have lower (i : Fin read) := le_congr (dot_neg_coefficients old (host.readings i) population)
    (equiv_refl (add (neg (center i)) (radii i)))
  constructor
  · intro rows i
    let upperRow : Inequality old := ⟨host.readings i, add (center i) (radii i)⟩
    let lowerRow : Inequality old := ⟨fun j => -host.readings i j, add (neg (center i)) (radii i)⟩
    exact ⟨rows upperRow (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_self ..⟩),
      (lower i).mp (rows lowerRow (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by simp [lowerRow]⟩))⟩
  · intro inside row listed
    obtain ⟨i, _, source⟩ := List.mem_flatMap.mp listed
    rcases List.mem_cons.mp source with rfl | later
    · exact (inside i).1
    · cases List.mem_singleton.mp later
      exact (lower i).mpr (inside i).2

theorem inBand_zero (center : Fin read → SignedRatio) (population : Fin old → SignedRatio) :
    host.InBand center (fun _ => zero) population ↔ host.Sees center population := by
  constructor
  · intro h i
    exact equiv_of_le_of_le ((neg_le_neg_iff _ _).mp
      ((le_congr (equiv_refl _) (add_zero _)).mp (h i).2))
      ((le_congr (equiv_refl _) (add_zero _)).mp (h i).1)
  · intro h i
    exact ⟨(le_congr (equiv_refl _) (add_zero _)).mpr
      ((le_congr (equiv_symm (h i)) (equiv_refl _)).mpr (le_refl _)),
      (le_congr (equiv_refl _) (add_zero _)).mpr
      ((le_congr (neg_congr (equiv_symm (h i))) (equiv_refl _)).mpr (le_refl _))⟩

theorem InBand.widen {center small large : Fin read → SignedRatio} {point : Fin old → SignedRatio}
    (fits : host.InBand center small point) (order : ∀ i, LE (small i) (large i)) :
    host.InBand center large point :=
  fun i => ⟨le_trans (fits i).1 (add_le_add (le_refl _) (order i)),
    le_trans (fits i).2 (add_le_add (le_refl _) (order i))⟩

/-- A quantity with a common value on the two margins of any admissible
extension that obeys the retained-law requirements. -/
structure ForcedQuantity where
  original : Fin old → Int
  candidate : Fin targetCount → Int
  agrees : ∀ p m q, host.Retains m p → Satisfies host.installed q →
    host.OldMargin p q → host.NewMargin m q → Equiv (dot old original p) (dot targetCount candidate m)

def ForcedQuantity.ofRetention (row : (Fin targetCount → Int) × (Fin old → Int))
    (listed : row ∈ host.retainedRows) : ForcedQuantity host :=
  ⟨row.2, row.1, fun _ _ _ retained _ _ _ => equiv_symm (retained row listed)⟩

/-- An equality of the margins can be used without a retained-law
premise. The installed rows may enforce additional link constraints. -/
def ForcedQuantity.ofLink (source : Fin old → Int) (target : Fin targetCount → Int)
    (forced : ∀ p m q, Satisfies host.installed q → host.OldMargin p q → host.NewMargin m q →
      Equiv (dot old source p) (dot targetCount target m)) : ForcedQuantity host :=
  ⟨source, target, fun p m q _ => forced p m q⟩

structure BandObstruction (forced : ForcedQuantity host) (center radii : Fin read → SignedRatio) where
  first : Fin old → SignedRatio
  second : Fin old → SignedRatio
  firstFits : Satisfies host.original first
  secondFits : Satisfies host.original second
  firstReads : host.InBand center radii first
  secondReads : host.InBand center radii second
  different : ¬ Equiv (dot old forced.original first) (dot old forced.original second)

theorem BandObstruction.excludes {forced : ForcedQuantity host} {center radii : Fin read → SignedRatio}
    (failure : BandObstruction host forced center radii) (target : Fin targetCount → SignedRatio) :
    ¬ host.ServesOn (host.InBand center radii) target := by
  intro serves
  have atLaw (p : Fin old → SignedRatio) (fits : Satisfies host.original p) (reads : host.InBand center radii p) :
      Equiv (dot old forced.original p) (dot targetCount forced.candidate target) := by
    obtain ⟨retained, ⟨q, admitted, left, right⟩, _⟩ := serves.2 p fits reads
    exact forced.agrees p target q retained admitted left right
  exact failure.different (equiv_trans (atLaw failure.first failure.firstFits failure.firstReads)
    (equiv_symm (atLaw failure.second failure.secondFits failure.secondReads)))

private theorem not_le_add_self (base extra : SignedRatio) (positive : ¬ LE extra zero) :
    ¬ LE (add base extra) base := fun ordering => positive ((add_le_add_right_iff extra zero base).mp
      ((le_congr (add_comm _ _) (equiv_symm (zero_add _))).mp ordering))

private theorem centered_strict (origin : Fin old → SignedRatio) (radii : Fin read → SignedRatio)
    (positive : ∀ i, ¬ LE (radii i) zero) :
    ∀ row ∈ host.bandRows (fun i => dot old (host.readings i) origin) radii, row.Strict origin := by
  intro row listed
  obtain ⟨i, _, source⟩ := List.mem_flatMap.mp listed
  rcases List.mem_cons.mp source with rfl | later
  · exact (Inequality.strict_iff _ _).mpr (not_le_add_self _ _ (positive i))
  · cases List.mem_singleton.mp later
    apply (Inequality.strict_iff _ _).mpr
    intro reverse
    exact not_le_add_self _ _ (positive i)
      ((le_congr (equiv_refl _) (dot_neg_coefficients old (host.readings i) origin)).mp reverse)

private theorem increasing_strict (row : Inequality old) (origin other : Fin old → SignedRatio)
    (first : row.Holds origin) (second : row.Holds other)
    (inc : 0 < (dot old row.coefficients (difference other origin)).num) : row.Strict origin := by
  by_cases strict : row.Strict origin
  · exact strict
  · have tight := row.tight_of_holds_not_strict origin first strict
    have final : row.Holds (advance origin (difference other origin) one) :=
      (le_congr (dot_congr old row.coefficients _ _ (advance_between_one origin other)) (equiv_refl _)).mpr second
    have move := (row.holds_advance_iff origin (difference other origin) one).mp final
    have slack : Equiv (row.slack origin) zero := (sub_equiv_zero_iff _ _).mpr (equiv_symm tight)
    have small := (le_zero_iff_nonpositive _).mp ((le_congr (one_mul _) slack).mp move)
    exact False.elim (Int.not_lt_of_ge small inc)

/-- Two values in the original polyhedron give a local obstruction at
either one. Any exact readings may already be included in the original
rows. The same segment then preserves those readings. -/
def obstructNear (forced : ForcedQuantity host) (origin other : Fin old → SignedRatio)
    (first : Satisfies host.original origin) (second : Satisfies host.original other)
    (different : ¬ Equiv (dot old forced.original origin) (dot old forced.original other))
    (radii : Fin read → SignedRatio) (positive : ∀ i, ¬ LE (radii i) zero) :
    BandObstruction host forced (fun i => dot old (host.readings i) origin) radii := by
  let center := fun i => dot old (host.readings i) origin
  let bands := host.bandRows center radii
  let direction := difference other origin
  have bandStrict := host.centered_strict origin radii positive
  let all := host.original ++ bands
  have fits : Satisfies all origin := fun row mem =>
    (List.mem_append.mp mem).elim (first row) (fun band => row.holds_of_strict _ (bandStrict row band))
  let step := feasibleStep all origin direction fits (fun row mem increasing =>
    (List.mem_append.mp mem).elim (fun oldRow => increasing_strict row origin other
      (first row oldRow) (second row oldRow) increasing) (bandStrict row))
  let near := advance origin direction step.val
  refine ⟨origin, near, first, fun row mem => step.property.2 row (List.mem_append_left _ mem),
    (host.bandRows_iff _ _ _).mp (fun row mem => row.holds_of_strict _ (bandStrict row mem)),
    (host.bandRows_iff _ _ _).mp (fun row mem => step.property.2 row (List.mem_append_right _ mem)), ?_⟩
  intro equal
  have flat := equiv_trans (equiv_symm (dot_advance old forced.original origin direction step.val)) (equiv_symm equal)
  have slopeZero : Equiv (mul step.val (dot old forced.original direction)) zero := by
    exact equiv_trans (equiv_symm (add_sub_cancel_left _ _))
      (equiv_trans (add_congr flat (equiv_refl _)) ((sub_equiv_zero_iff _ _).mpr (equiv_refl _)))
  have stepNonzero : step.val.num ≠ 0 := fun h => step.property.1 ((le_zero_iff_nonpositive _).mpr (by omega))
  have noSlope : (dot old forced.original direction).num = 0 :=
    (Int.mul_eq_zero.mp ((equiv_zero_iff _).mp slopeZero)).resolve_left stepNonzero
  exact different (equiv_symm ((sub_equiv_zero_iff _ _).mp
    (equiv_trans (equiv_symm (dot_difference old forced.original other origin)) ((equiv_zero_iff _).mpr noSlope))))

/-- If the forced quantity varies, every attainable center obstructs any
strictly positive set of radii. The returned nearby law depends on the
supplied law at the center. -/
def obstructAttainable (forced : ForcedQuantity host) (left right origin : Fin old → SignedRatio)
    (leftFits : Satisfies host.original left) (rightFits : Satisfies host.original right)
    (originFits : Satisfies host.original origin)
    (varies : ¬ Equiv (dot old forced.original left) (dot old forced.original right))
    (radii : Fin read → SignedRatio) (positive : ∀ i, ¬ LE (radii i) zero) :
    BandObstruction host forced (fun i => dot old (host.readings i) origin) radii :=
  if equal : Equiv (dot old forced.original origin) (dot old forced.original left) then
    host.obstructNear forced origin right originFits rightFits (fun same => varies (equiv_trans (equiv_symm equal) same)) radii positive
  else host.obstructNear forced origin left originFits leftFits equal radii positive

end Thesis.Probability.Distros.RationalLinear.HostDesignProblem
