import Thesis.Probability.Distros.RationalLinearPaths

/-!
# Exact feasibility with a finite list of strict rows

One bounded slack variable is a common positive margin for all strict
rows. Reuse closed elimination to project onto this margin. A positive
upper endpoint gives an attained rational witness. A nonpositive endpoint
excludes every strict assignment because any finite list of positive
slacks has a positive minimum.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private def Inequality.withMargin (row : Inequality n) : Inequality (n + 1) :=
  ⟨prepend 1 row.coefficients, row.bound⟩

private theorem Inequality.margin_iff (row : Inequality n) (values : Fin (n + 1) → SignedRatio) :
    row.withMargin.Holds values ↔ LE (values 0) (row.slack (fun i => values i.succ)) :=
  (le_congr (equiv_trans (dot_prepend 1 row.coefficients values)
    (add_congr (one_scaleInt _) (equiv_refl _))) (equiv_refl _)).trans (add_le_iff_le_sub _ _ _)

/-- Put one shared slack at coordinate zero, keeping all original
coordinates in order. A positive slack enforces every strict row. -/
def marginSystem (closed strict : List (Inequality n)) : List (Inequality (n + 1)) :=
  (closed.map Inequality.weaken ++ strict.map Inequality.withMargin) ++ [headRow n (-1) zero, headRow n 1 one]

theorem marginSystem_iff (closed strict : List (Inequality n)) (values : Fin (n + 1) → SignedRatio) :
    Satisfies (marginSystem closed strict) values ↔
      Satisfies closed (fun i => values i.succ) ∧
      (∀ row ∈ strict, LE (values 0) (row.slack (fun i => values i.succ))) ∧
      LE zero (values 0) ∧ LE (values 0) one := by
  have below : (headRow n (-1) zero).Holds values ↔ LE zero (values 0) :=
    (headRow_holds_iff n (-1) zero values).trans
      ((le_congr (minus_one_scaleInt _) (equiv_refl zero)).trans (neg_le_neg_iff zero _))
  have above : (headRow n 1 one).Holds values ↔ LE (values 0) one :=
    (headRow_holds_iff n 1 one values).trans (le_congr (one_scaleInt _) (equiv_refl _))
  constructor
  · intro holds
    refine ⟨?_, ?_, below.mp (holds _ (List.mem_append_right _ (List.mem_cons_self ..))),
      above.mp (holds _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩
    · intro row member
      exact (row.holds_weaken_iff values).mp (holds _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem member))))
    · intro row member
      exact (row.margin_iff values).mp (holds _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem member))))
  · rintro ⟨fits, ample, lower, upper⟩ row member
    rcases List.mem_append.mp member with regular | caps
    · rcases List.mem_append.mp regular with weak | strengthened
      · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp weak
        exact (original.holds_weaken_iff values).mpr (fits original listed)
      · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp strengthened
        exact (original.margin_iff values).mpr (ample original listed)
    · rcases List.mem_cons.mp caps with lowerRow | last
      · subst row
        exact below.mpr lower
      · have upperRow := List.mem_singleton.mp last
        subst row
        exact above.mpr upper

theorem encodeMarginAt (closed strict : List (Inequality n)) (point : Fin n → SignedRatio)
    (fits : Satisfies closed point) (positive : ∀ row ∈ strict, row.Strict point) :
    ∃ margin, Satisfies (marginSystem closed strict) (prepend margin point) ∧ ¬ LE margin zero := by
  let slacks := strict.map (fun row => row.slack point)
  let margin := selectMin one slacks
  have nonzero : ¬ LE margin zero := by
    intro nonpositive
    rcases List.mem_cons.mp (selectMin_mem one slacks) with equal | listed
    · exact (by decide : ¬ LE one zero) (equal ▸ nonpositive)
    · obtain ⟨row, member, equal⟩ := List.mem_map.mp listed
      have small : LE (row.slack point) zero := equal.symm ▸ nonpositive
      have pos : 0 < (row.slack point).num := positive row member
      have notPos := (le_zero_iff_nonpositive _).mp small
      omega
  refine ⟨margin, (marginSystem_iff _ _ _).mpr ?_, nonzero⟩
  · simp only [prepend_zero, prepend_succ]
    exact ⟨fits, fun row listed => selectMin_bounds one slacks _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem listed)), (le_total zero margin).resolve_right nonzero,
      selectMin_bounds one slacks one (List.mem_cons_self ..)⟩

private theorem encodeMargin (closed strict : List (Inequality n)) (point : Fin n → SignedRatio)
    (fits : Satisfies closed point) (positive : ∀ row ∈ strict, row.Strict point) :
    ∃ values, Satisfies (marginSystem closed strict) values ∧ ¬ LE (values 0) zero := by
  obtain ⟨margin, admitted, nonzero⟩ := encodeMarginAt closed strict point fits positive
  exact ⟨prepend margin point, admitted, by simpa only [prepend_zero] using nonzero⟩

inductive StrictCheck (closed strict : List (Inequality n)) where
  | feasible (point : Fin n → SignedRatio) (fits : Satisfies closed point)
      (positive : ∀ row ∈ strict, row.Strict point)
  | excluded (refutes : ¬ ∃ point, Satisfies closed point ∧ ∀ row ∈ strict, row.Strict point)

private abbrev StrictWitness (closed strict : List (Inequality n)) :=
  {point : Fin n → SignedRatio // Satisfies closed point ∧ ∀ row ∈ strict, row.Strict point}

private inductive StrictSearch (closed strict : List (Inequality n)) where
  | feasible (lift : Unit → StrictWitness closed strict)
  | excluded (refutes : ¬ ∃ point, Satisfies closed point ∧ ∀ row ∈ strict, row.Strict point)

/-- Project onto the shared margin before checking its endpoints. Only
the positive case can lift a full assignment from the upper endpoint.
Branches used only for feasibility need not execute this lift. -/
private def searchStrictPruned (closed strict : List (Inequality n)) : StrictSearch closed strict := by
  let system := marginSystem closed strict
  let projected := projectToOne n system
  have low : headRow 0 (-1) zero ∈ projected :=
    projectToOne_headRow_mem n system _ _ (List.mem_append_right _ (List.mem_cons_self ..))
  have high : headRow 0 1 one ∈ projected :=
    projectToOne_headRow_mem n system _ _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have lowerExists : lowerBounds projected (fun i => Fin.elim0 i) ≠ [] := by
    intro empty
    have member : (headRow 0 (-1) zero).lowerValue (fun i => Fin.elim0 i) ∈
        lowerBounds projected (fun i => Fin.elim0 i) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨low, by decide⟩)
    exact List.not_mem_nil (empty ▸ member)
  have upperExists : upperBounds projected (fun i => Fin.elim0 i) ≠ [] := by
    intro empty
    have member : (headRow 0 1 one).upperValue (fun i => Fin.elim0 i) ∈
        upperBounds projected (fun i => Fin.elim0 i) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨high, by decide⟩)
    exact List.not_mem_nil (empty ▸ member)
  match solvePruned 1 projected with
  | .infeasible excluded =>
    exact .excluded (fun ⟨point, fits, strictPos⟩ => by
      obtain ⟨values, holds, _⟩ := encodeMargin closed strict point fits strictPos
      exact excluded.not_exists ⟨_, projectToOne_sound n system values holds⟩)
  | .feasible seed valid =>
    have starts : Satisfies projected (oneValues (seed 0)) := by
      rw [oneValues_restrict]
      exact valid
    let range := oneRange projected (seed 0) starts lowerExists upperExists
    if atMostZero : LE range.upper zero then
      exact .excluded (fun ⟨point, fits, strictPos⟩ => by
        obtain ⟨values, holds, positive⟩ := encodeMargin closed strict point fits strictPos
        exact positive (le_trans (range.bounds _ (projectToOne_sound n system values holds)).2 atMostZero))
    else
      refine .feasible (fun _ => ?_)
      let lifted := liftFromOne n system range.upper range.upper_valid
      have valid := (marginSystem_iff closed strict lifted.val).mp lifted.property.1
      refine ⟨(fun i => lifted.val i.succ), valid.1, fun row listed => ?_⟩
      change 0 < (row.slack (fun i => lifted.val i.succ)).num
      have atLeastMargin := valid.2.1 row listed
      have positive : ¬ LE (row.slack (fun i => lifted.val i.succ)) zero := fun fails =>
        atMostZero ((le_congr lifted.property.2 (equiv_refl _)).mp (le_trans atLeastMargin fails))
      by_cases strictPos : 0 < (row.slack (fun i => lifted.val i.succ)).num
      · exact strictPos
      · exact False.elim (positive ((le_zero_iff_nonpositive _).mpr (by omega)))

private def searchStrict (closed strict : List (Inequality n)) : StrictSearch closed strict :=
  let reduced := pruneStored closed
  match searchStrictPruned reduced.rows strict with
  | .feasible lift => .feasible (fun _ =>
      let found := lift ()
      ⟨found.val, reduced.restores found.val found.property.1, found.property.2⟩)
  | .excluded refutes => .excluded (fun ⟨values, fits, positive⟩ =>
      refutes ⟨values, fun row listed => fits row (reduced.subset row listed), positive⟩)

/-- Repeated marginal and experiment rows need only be projected once.
The checked pruning proof restores every discarded closed constraint. -/
def checkStrict (closed strict : List (Inequality n)) : StrictCheck closed strict :=
  match searchStrict closed strict with
  | .feasible lift =>
    let found := lift ()
    .feasible found.val found.property.1 found.property.2
  | .excluded refutes => .excluded refutes

/-- Decide a strict conjunction for branch pruning. Back-substitution
occurs only in the erased proof that the region is nonempty. -/
def decideStrictFeasible (closed strict : List (Inequality n)) :
    Decidable (∃ point, Satisfies closed point ∧ ∀ row ∈ strict, row.Strict point) :=
  match searchStrict closed strict with
  | .feasible lift => isTrue ⟨(lift ()).val, (lift ()).property⟩
  | .excluded refutes => isFalse refutes

end Thesis.Probability.Distros.RationalLinear
