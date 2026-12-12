import Thesis.Probability.Distros.RationalLinearOpenProjection

/-!
# On-demand projection of coverage regions

A report is covered when some extension belongs to a candidate region
and to none of the excluded regions. The search walks the candidate
partitions depth first. As soon as a leaf qualifies, its projection
is subtracted from the remaining report domain. An empty remainder
skips the rest of the tree. Each subtraction uses the same strict
boundary semantics as the eager Boolean elimination.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio LinearFormula

variable {read n : Nat}

private theorem singleRegion_iff (region : LinearRegion n) (point : Fin n → SignedRatio) :
    Holds [region] point ↔ region.Holds point := by
  constructor
  · rintro ⟨selected, listed, valid⟩
    rcases List.mem_singleton.mp listed with rfl
    exact valid
  · exact fun valid => ⟨region, List.mem_singleton_self _, valid⟩

/-- Consume alternatives while there are still reports to cover. -/
private def consume (step : LinearFormula read → LinearRegion n → LinearFormula read) :
    LinearFormula read → LinearFormula n → LinearFormula read
  | remaining, [] => remaining
  | remaining, head :: tail =>
    if remaining.isEmpty then [] else consume step (step remaining head) tail

private theorem consume_iff (step : LinearFormula read → LinearRegion n → LinearFormula read)
    (blocks : LinearRegion n → (Fin read → SignedRatio) → Prop)
    (sound : ∀ remaining branch point, (step remaining branch).Holds point ↔
      remaining.Holds point ∧ ¬ blocks branch point)
    (remaining : LinearFormula read) (branches : LinearFormula n) (point : Fin read → SignedRatio) :
    (consume step remaining branches).Holds point ↔
      remaining.Holds point ∧ ¬ ∃ branch ∈ branches, blocks branch point := by
  induction branches generalizing remaining with
  | nil =>
    exact ⟨fun h => ⟨h, fun ⟨_, listed, _⟩ => List.not_mem_nil listed⟩, And.left⟩
  | cons head tail ih =>
    simp only [consume]
    split
    · rename_i empty
      have noReport : ¬ remaining.Holds point := by
        rw [List.isEmpty_iff.mp empty]
        exact fun ⟨_, listed, _⟩ => List.not_mem_nil listed
      exact ⟨fun ⟨_, listed, _⟩ => False.elim (List.not_mem_nil listed),
        fun h => False.elim (noReport h.1)⟩
    · rw [ih, sound]
      constructor
      · rintro ⟨⟨within, noHead⟩, noTail⟩
        refine ⟨within, fun ⟨branch, listed, valid⟩ => ?_⟩
        rcases List.mem_cons.mp listed with rfl | later
        · exact noHead valid
        · exact noTail ⟨branch, later, valid⟩
      · rintro ⟨within, none⟩
        exact ⟨⟨within, fun valid => none ⟨head, List.mem_cons_self .., valid⟩⟩,
          fun ⟨branch, listed, valid⟩ => none ⟨branch, List.mem_cons_of_mem _ listed, valid⟩⟩

private def removeBranch (read extra : Nat) :
    LinearFormula (read + extra) → LinearFormula read → LinearRegion (read + extra) → LinearFormula read
  | [], remaining, candidate => remaining.disjointDifference (existsSuffix read extra [candidate])
  | excluded :: rest, remaining, candidate =>
    consume (removeBranch read extra rest) remaining
      (LinearFormula.disjointDifference [candidate] [excluded])

private theorem removeBranch_iff (read extra : Nat) (excluded : LinearFormula (read + extra))
    (remaining : LinearFormula read) (candidate : LinearRegion (read + extra))
    (point : Fin read → SignedRatio) :
    (removeBranch read extra excluded remaining candidate).Holds point ↔ remaining.Holds point ∧
      ¬ ∃ suffix : Fin extra → SignedRatio,
        candidate.Holds (Fin.addCases point suffix) ∧ ¬ excluded.Holds (Fin.addCases point suffix) := by
  induction excluded generalizing remaining candidate point with
  | nil =>
    rw [removeBranch, disjointDifference_iff, existsSuffix_addCases]
    refine and_congr_right (fun _ => not_congr ?_)
    apply exists_congr
    intro suffix
    rw [singleRegion_iff]
    exact ⟨fun valid => ⟨valid, fun ⟨_, listed, _⟩ => List.not_mem_nil listed⟩, And.left⟩
  | cons head rest ih =>
    let keeps := LinearFormula.disjointDifference [candidate] [head]
    let removes (part : LinearRegion (read + extra)) (report : Fin read → SignedRatio) :=
      ∃ suffix : Fin extra → SignedRatio,
        part.Holds (Fin.addCases report suffix) ∧ ¬ Holds rest (Fin.addCases report suffix)
    change (consume (removeBranch read extra rest) remaining keeps).Holds point ↔ _
    refine (consume_iff (removeBranch read extra rest) removes ih remaining keeps point).trans ?_
    refine and_congr_right (fun _ => not_congr ?_)
    have kept (suffix : Fin extra → SignedRatio) :
        keeps.Holds (Fin.addCases point suffix) ↔
          candidate.Holds (Fin.addCases point suffix) ∧ ¬ head.Holds (Fin.addCases point suffix) :=
      (disjointDifference_iff _ _ _).trans (and_congr (singleRegion_iff _ _) (not_congr (singleRegion_iff _ _)))
    constructor
    · rintro ⟨part, listed, suffix, valid, noRest⟩
      have fits := (kept suffix).mp ⟨part, listed, valid⟩
      refine ⟨suffix, fits.1, fun ⟨region, member, admits⟩ => ?_⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact fits.2 admits
      · exact noRest ⟨region, later, admits⟩
    · rintro ⟨suffix, valid, none⟩
      have fits := (kept suffix).mpr ⟨valid, fun admits => none ⟨head, List.mem_cons_self .., admits⟩⟩
      obtain ⟨part, listed, admits⟩ := fits
      exact ⟨part, listed, suffix, admits, fun ⟨region, member, h⟩ =>
        none ⟨region, List.mem_cons_of_mem _ member, h⟩⟩

/-- Remove covered reports without constructing the union of all projected
qualifying extensions. The excluded regions are shared across branches. -/
def LinearFormula.uncovered (read extra : Nat) (domain : LinearFormula read)
    (candidates excluded : LinearFormula (read + extra)) : LinearFormula read :=
  consume (removeBranch read extra excluded) domain candidates

theorem LinearFormula.uncovered_iff (read extra : Nat) (domain : LinearFormula read)
    (candidates excluded : LinearFormula (read + extra)) (point : Fin read → SignedRatio) :
    (domain.uncovered read extra candidates excluded).Holds point ↔ domain.Holds point ∧
      ¬ ∃ suffix : Fin extra → SignedRatio, candidates.Holds (Fin.addCases point suffix) ∧
        ¬ excluded.Holds (Fin.addCases point suffix) := by
  let removes (part : LinearRegion (read + extra)) (report : Fin read → SignedRatio) :=
    ∃ suffix : Fin extra → SignedRatio,
      part.Holds (Fin.addCases report suffix) ∧ ¬ excluded.Holds (Fin.addCases report suffix)
  change (consume (removeBranch read extra excluded) domain candidates).Holds point ↔ _
  refine (consume_iff (removeBranch read extra excluded) removes
    (removeBranch_iff read extra excluded) domain candidates point).trans ?_
  refine and_congr_right (fun _ => not_congr ?_)
  exact ⟨fun ⟨part, listed, suffix, valid, notExcluded⟩ => ⟨suffix, ⟨part, listed, valid⟩, notExcluded⟩,
    fun ⟨suffix, ⟨part, listed, valid⟩, notExcluded⟩ => ⟨part, listed, suffix, valid, notExcluded⟩⟩

end Thesis.Probability.Distros.RationalLinear
