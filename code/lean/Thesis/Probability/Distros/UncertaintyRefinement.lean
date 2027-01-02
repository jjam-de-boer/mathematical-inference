import Thesis.Probability.Distros.UncertaintyUniformUniqueness
import Thesis.Probability.Distros.ProbabilityVectorCounts

/-!
Use grouping to derive invariance and uniqueness for finite rational laws.

Grouping a zero-count alternative with a neighbour deletes it in place.
The remaining positive counts split into uniform choices, giving one
uniform refinement with as many entries as the common denominator.
Permuting the original outcomes permutes just the terms of the weighted
internal sum. Separately, uniqueness on uniform laws gives agreement on
the refinement and the conditional choices for any two admissible measures.
-/

namespace Thesis.Probability.UncertaintyMeasure
open ProbabilityVector
open ExactLog

private theorem sameMasses_append {a b c d : List QProb}
    (left : SameMasses a b) (right : SameMasses c d) : SameMasses (a ++ c) (b ++ d) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact right | exact False.elim left
  | cons head tail ih =>
      cases b with
      | nil => exact False.elim left
      | cons other rest => exact ⟨left.1, ih left.2⟩

private def adjacentNull (before after : List Nat) (count : Nat) (leading : Bool) : List Nat :=
  if leading then before ++ 0 :: count :: after else before ++ count :: 0 :: after

/-- Group an impossible alternative with a neighbour. The conditional law
inside that pair is certain, even when the pair itself has zero mass. -/
private theorem adjacent_null (measure : UncertaintyMeasure) (before after : List Nat)
    (count : Nat) (leading : Bool) (den : Nat) (positive : 0 < den)
    (kept : (before ++ count :: after).sum = den)
    (all : (adjacentNull before after count leading).sum = den) :
    Equiv (measure.value (ofCounts (adjacentNull before after count leading) den positive all))
      (measure.value (ofCounts (before ++ count :: after) den positive kept)) := by
  let weight := fun n => (⟨n, den, positive⟩ : QProb)
  let sure := uniform 1 (by decide)
  let singles := fun (counts : List Nat) => counts.map (fun n => (weight n, sure))
  let branches := singles before ++ (weight count, certainWithNull leading) :: singles after
  have outerMasses : branches.map Prod.fst = (before ++ count :: after).map weight := by
    simp only [branches, singles, List.map_append, List.map_cons, List.map_map, Function.comp_def]
  let choice : Compound := ⟨branches, outerMasses ▸ (ofCounts (before ++ count :: after) den positive kept).normalized⟩
  have outer : choice.outer = ofCounts (before ++ count :: after) den positive kept :=
    ProbabilityVector.ext outerMasses
  let cells := fun branch : QProb × ProbabilityVector => branch.2.masses.map (QProb.mul branch.1)
  have singleCells (counts : List Nat) : SameMasses ((singles counts).flatMap cells) (counts.map weight) := by
    induction counts with
    | nil => trivial
    | cons n rest ih =>
        exact ⟨QProb.mul_one (weight n), ih⟩
  have pairCells : SameMasses (cells (weight count, certainWithNull leading))
      ((if leading then [0, count] else [count, 0]).map weight) := by
    have nullMass : QProb.Equiv (QProb.mul (weight count) QProb.zero) (weight 0) := by
      simp only [weight, QProb.Equiv, QProb.mul, QProb.zero, Nat.mul_zero, Nat.zero_mul]
    cases leading
    · exact ⟨QProb.mul_one _, nullMass, trivial⟩
    · exact ⟨nullMass, QProb.mul_one _, trivial⟩
  have refined : SameMasses choice.refined.masses
      (ofCounts (adjacentNull before after count leading) den positive all).masses := by
    have joined := sameMasses_append (singleCells before)
      (sameMasses_append pairCells (singleCells after))
    cases leading <;>
      simpa only [choice, Compound.refined, branches, cells, adjacentNull, ofCounts,
        Bool.false_eq_true, if_false, if_true, List.flatMap_append, List.flatMap_cons,
        List.map_append, List.map_cons, List.map_nil, List.nil_append, weight] using joined
  let contribution := fun branch : QProb × ProbabilityVector => scaleRatio branch.1 (measure.value branch.2)
  have weighted : Equiv (listSum (branches.map contribution)) zero := by
    have allZero : ∀ branch ∈ branches, Equiv (contribution branch) zero := by
      intro branch member
      have inner : Equiv (measure.value branch.2) zero := by
        simp only [branches, List.mem_append, List.mem_cons] at member
        rcases member with left | middle | right
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
          exact measure.uniform_one
        · subst branch
          exact measure.certainWithNull_zero leading
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
          exact measure.uniform_one
      exact equiv_trans (scaleRatio_value_congr branch.1 inner) (scaleRatio_zero_value branch.1)
    have summed := listSum_map_congr branches contribution (fun _ => zero) allZero
    have zeroSum (entries : List (QProb × ProbabilityVector)) :
        listSum (entries.map (fun _ => zero)) = zero := by
      induction entries with
      | nil => rfl
      | cons head tail ih => simp only [List.map_cons, listSum, ih, zero_add]
    rw [zeroSum] at summed
    exact summed
  have grouped := equiv_trans (measure.grouping choice) (add_congr (equiv_refl _) weighted)
  rw [add_zero, outer] at grouped
  exact equiv_trans (equiv_symm (measure.representation _ _ refined)) grouped

private theorem null_at (measure : UncertaintyMeasure) (before after : List Nat)
    (den : Nat) (positive : 0 < den) (all : (before ++ 0 :: after).sum = den)
    (kept : (before ++ after).sum = den) :
    Equiv (measure.value (ofCounts (before ++ 0 :: after) den positive all))
      (measure.value (ofCounts (before ++ after) den positive kept)) := by
  cases after with
  | cons n rest => exact adjacent_null measure before rest n true den positive kept all
  | nil =>
      have existsNeighbour : before ≠ [] := by
        intro empty
        subst before
        simp at all
        exact (Nat.ne_of_gt positive) all.symm
      have split := List.dropLast_concat_getLast existsNeighbour
      have beforeShape : before = before.dropLast ++ [before.getLast existsNeighbour] := split.symm
      have firstShape : before ++ [0] = adjacentNull before.dropLast [] (before.getLast existsNeighbour) false := by
        calc
          _ = (before.dropLast ++ [before.getLast existsNeighbour]) ++ [0] :=
            congrArg (· ++ [0]) beforeShape
          _ = _ := by simp only [List.append_assoc, List.singleton_append, adjacentNull, Bool.false_eq_true, if_false]
      have secondShape : before ++ [] = before.dropLast ++ before.getLast existsNeighbour :: [] := by
        simpa only [List.append_nil] using beforeShape
      have firstEq := ProbabilityVector.ext (first := ofCounts (before ++ [0]) den positive all)
        (second := ofCounts _ den positive (firstShape ▸ all))
        (congrArg (List.map fun n => (⟨n, den, positive⟩ : QProb)) firstShape)
      have secondEq := ProbabilityVector.ext (first := ofCounts (before ++ []) den positive kept)
        (second := ofCounts _ den positive (secondShape ▸ kept))
        (congrArg (List.map fun n => (⟨n, den, positive⟩ : QProb)) secondShape)
      rw [firstEq, secondEq]
      exact adjacent_null measure _ _ _ false den positive _ _

private theorem sum_positive_counts (counts : List Nat) :
    (counts.filter (fun n => decide (0 < n))).sum = counts.sum := by
  induction counts with
  | nil => rfl
  | cons n rest ih =>
      cases n with
      | zero => simpa only [List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false,
          List.sum_cons, Nat.zero_add] using ih
      | succ n => simp only [List.filter_cons, Nat.succ_pos, decide_true, if_true, List.sum_cons, ih]

/-- Zero-count labels can be deleted at any position without permuting the
vector. The order of all other labels is preserved. -/
theorem counts_filter_positive (measure : UncertaintyMeasure) (counts : List Nat)
    (den : Nat) (positive : 0 < den) (mass : counts.sum = den) :
    Equiv (measure.value (ofCounts counts den positive mass))
      (measure.value (ofCounts (counts.filter (fun n => decide (0 < n))) den positive
        ((sum_positive_counts counts).trans mass))) := by
  have insert (tail before : List Nat) (total : (before ++ tail).sum = den)
      (remaining : (before ++ tail.filter (fun n => decide (0 < n))).sum = den) :
      Equiv (measure.value (ofCounts (before ++ tail) den positive total))
        (measure.value (ofCounts (before ++ tail.filter (fun n => decide (0 < n))) den positive remaining)) := by
    induction tail generalizing before with
    | nil => exact equiv_refl _
    | cons n tail ih =>
        cases n with
        | zero =>
            have smaller : (before ++ tail).sum = den := by
              simpa only [List.sum_append_nat, List.sum_cons, Nat.zero_add] using total
            have step := null_at measure before tail den positive total smaller
            exact equiv_trans step (ih before smaller remaining)
        | succ n =>
            have first : ((before ++ [n + 1]) ++ tail).sum = den := by
              simpa only [List.append_assoc, List.singleton_append] using total
            have second : ((before ++ [n + 1]) ++ tail.filter (fun n => decide (0 < n))).sum = den := by
              simpa only [List.append_assoc, List.singleton_append, List.filter_cons, Nat.succ_pos,
                decide_true, if_true] using remaining
            -- The prefix extension changes list bracketing only.
            have sameLeft := ProbabilityVector.ext
              (first := ofCounts ((before ++ [n + 1]) ++ tail) den positive first)
              (second := ofCounts (before ++ ((n + 1) :: tail)) den positive total)
              (by simp only [ofCounts, List.append_assoc, List.singleton_append])
            have sameRight := ProbabilityVector.ext
              (first := ofCounts ((before ++ [n + 1]) ++ tail.filter (fun n => decide (0 < n))) den positive second)
              (second := ofCounts (before ++ ((n + 1) :: tail).filter (fun n => decide (0 < n))) den positive remaining)
              (by simp only [ofCounts, List.append_assoc, List.singleton_append, List.filter_cons,
                Nat.succ_pos, decide_true, if_true])
            have deduced := ih (before ++ [n + 1]) first second
            rwa [sameLeft, sameRight] at deduced
  exact insert counts [] mass ((sum_positive_counts counts).trans mass)

private def countRefinement (counts : List Nat) (den : Nat) (positive : 0 < den) (mass : counts.sum = den)
    (nonzero : ∀ count ∈ counts, 0 < count) : Compound where
  branches := counts.attach.map (fun entry => (⟨entry.val, den, positive⟩,
    uniform entry.val (nonzero entry.val entry.property)))
  normalized := by
    simp only [List.map_map, Function.comp_def]
    rw [List.attach_map_val (f := fun count : Nat => (⟨count, den, positive⟩ : QProb))]
    exact (ofCounts counts den positive mass).normalized

private theorem countRefinement_outer (counts : List Nat) (den : Nat) (positive : 0 < den) (mass : counts.sum = den)
    (nonzero : ∀ count ∈ counts, 0 < count) :
    (countRefinement counts den positive mass nonzero).outer = ofCounts counts den positive mass := by
  apply ProbabilityVector.ext
  simp only [Compound.outer, countRefinement, ofCounts, List.map_map, Function.comp_def]
  exact List.attach_map_val (f := fun count : Nat => (⟨count, den, positive⟩ : QProb))

private theorem countRefinement_length (counts : List Nat) (den : Nat) (positive : 0 < den) (mass : counts.sum = den)
    (nonzero : ∀ count ∈ counts, 0 < count) :
    (countRefinement counts den positive mass nonzero).refined.masses.length = den := by
  simp only [Compound.refined, countRefinement, uniform, List.length_flatMap, List.map_map,
    List.length_map, List.length_replicate, Function.comp_def]
  rw [List.attach_map_val (f := fun count : Nat => count), List.map_id']
  exact mass

private theorem countRefinement_uniform (counts : List Nat) (den : Nat) (positive : 0 < den) (mass : counts.sum = den)
    (nonzero : ∀ count ∈ counts, 0 < count) :
    SameMasses (countRefinement counts den positive mass nonzero).refined.masses (uniform den positive).masses := by
  have same := sameMasses_replicate (countRefinement counts den positive mass nonzero).refined.masses
    (⟨1, den, positive⟩ : QProb) (by
      intro probability member
      rcases List.mem_flatMap.mp member with ⟨branch, listed, inside⟩
      rcases List.mem_map.mp listed with ⟨entry, _, rfl⟩
      simp only [uniform, List.map_replicate] at inside
      have equal := List.eq_of_mem_replicate inside
      subst probability
      simp only [QProb.Equiv, QProb.mul, Nat.mul_one, Nat.one_mul]
      ac_rfl)
  rw [countRefinement_length counts den positive mass nonzero] at same
  exact same

private def withinCount (measure : UncertaintyMeasure) (den : Nat) (positive : 0 < den) (n : Nat) : ExactLog :=
  if live : 0 < n then scaleRatio ⟨n, den, positive⟩ (measure.value (uniform n live)) else zero

private theorem grouped_uniform (measure : UncertaintyMeasure) (counts : List Nat)
    (den : Nat) (positive : 0 < den) (mass : counts.sum = den)
    (nonzero : ∀ count ∈ counts, 0 < count) :
    Equiv (add (measure.value (ofCounts counts den positive mass))
      (listSum (counts.map (withinCount measure den positive))))
      (measure.value (uniform den positive)) := by
  let choice := countRefinement counts den positive mass nonzero
  have refined := measure.representation choice.refined (uniform den positive)
    (countRefinement_uniform counts den positive mass nonzero)
  have outer := countRefinement_outer counts den positive mass nonzero
  have split := measure.grouping choice
  change choice.outer = ofCounts counts den positive mass at outer
  rw [outer] at split
  have terms : Equiv (listSum (choice.branches.map
      (fun branch => scaleRatio branch.1 (measure.value branch.2))))
      (listSum (counts.map (withinCount measure den positive))) := by
    simp only [choice, countRefinement, List.map_map, Function.comp_def]
    rw [← List.attach_map_val (f := withinCount measure den positive) (l := counts)]
    apply listSum_map_congr
    intro entry _
    simp only [withinCount, dif_pos (nonzero entry.val entry.property)]
    exact equiv_refl _
  exact equiv_trans (add_congr (equiv_refl _) (equiv_symm terms)) (equiv_trans (equiv_symm split) refined)

private theorem common_den_perm {first second : List QProb} (same : first.Perm second) :
    (QProb.listSum first).den = (QProb.listSum second).den := by
  induction same with
  | nil => rfl
  | cons head _ ih => simp only [QProb.listSum, QProb.add, ih]
  | swap first second rest => simp only [QProb.listSum, QProb.add]; ac_rfl
  | trans _ _ left right => exact left.trans right

private theorem rational_counts_perm {first second : List QProb} (same : first.Perm second) :
    (Distros.rationalUrnWeights first).Perm (Distros.rationalUrnWeights second) := by
  induction same with
  | nil => exact List.Perm.nil
  | cons head same ih =>
      simp only [Distros.rationalUrnWeights, common_den_perm same]
      exact List.Perm.cons _ (ih.map (fun count => head.den * count))
  | swap first second rest =>
      simp only [Distros.rationalUrnWeights, List.map_cons, List.map_map, Function.comp_def,
        QProb.listSum, QProb.add]
      have tail : (fun count : Nat => second.den * (first.den * count)) =
          (fun count : Nat => first.den * (second.den * count)) := by funext count; ac_rfl
      rw [tail]
      rw [Nat.mul_left_comm first.num second.den, Nat.mul_left_comm second.num first.den]
      exact List.Perm.swap _ _ _
  | trans _ _ left right => exact left.trans right

/-- Grouping and representation invariance force permutation invariance.
After deleting null labels in place, refine the two presentations to the
same uniform law. Their internal contributions are permutations of the
same list of terms, and hence cancel. No order or bit calibration is used. -/
theorem permutation (measure : UncertaintyMeasure) (first second : ProbabilityVector)
    (same : first.masses.Perm second.masses) : Equiv (measure.value first) (measure.value second) := by
  let left := first.countPresentation
  let right := second.countPresentation
  have sameDen : left.den = right.den := common_den_perm same
  let den := left.den
  have positive : 0 < den := left.den_pos
  have rightMass : right.counts.sum = den := right.mass.trans sameDen.symm
  have permuted : left.counts.Perm right.counts := rational_counts_perm same
  let keep := fun n : Nat => decide (0 < n)
  let firstCounts := left.counts.filter keep
  let secondCounts := right.counts.filter keep
  have firstMass : firstCounts.sum = den := (sum_positive_counts _).trans left.mass
  have secondMass : secondCounts.sum = den := (sum_positive_counts _).trans rightMass
  have firstPositive : ∀ count ∈ firstCounts, 0 < count := fun _ member =>
    of_decide_eq_true (List.mem_filter.mp member).2
  have secondPositive : ∀ count ∈ secondCounts, 0 < count := fun _ member =>
    of_decide_eq_true (List.mem_filter.mp member).2
  have firstGrouped := grouped_uniform measure firstCounts den positive firstMass firstPositive
  have secondGrouped := grouped_uniform measure secondCounts den positive secondMass secondPositive
  have inner := listSum_perm ((permuted.filter keep).map (withinCount measure den positive))
  have compares := equiv_trans firstGrouped (equiv_symm secondGrouped)
  have aligned := equiv_trans compares (add_congr (equiv_refl _) (equiv_symm inner))
  have bounds := (equiv_iff_le _ _).mp aligned
  have filteredSame := (equiv_iff_le _ _).mpr
    ⟨(add_le_add_right_iff _ _ _).mp bounds.1, (add_le_add_right_iff _ _ _).mp bounds.2⟩
  have rightShape : ofCounts right.counts den positive rightMass =
      ofCounts right.counts right.den right.den_pos right.mass :=
    ProbabilityVector.ext (by
      change right.counts.map (fun n => (⟨n, left.den, left.den_pos⟩ : QProb)) =
        right.counts.map (fun n => (⟨n, right.den, right.den_pos⟩ : QProb))
      apply List.map_congr_left
      intro n _
      simp only [sameDen])
  have keepFirst := measure.counts_filter_positive left.counts den positive left.mass
  have keepSecond := measure.counts_filter_positive right.counts den positive rightMass
  rw [rightShape] at keepSecond
  exact equiv_trans (equiv_symm (measure.representation _ _ left.represents))
    (equiv_trans keepFirst (equiv_trans filteredSame
      (equiv_trans (equiv_symm keepSecond) (measure.representation _ _ right.represents))))

/-- Grouping a uniform refinement forces agreement at every strictly
positive count presentation, for any two admissible uncertainty measures. -/
theorem positive_counts_unique (first second : UncertaintyMeasure) (counts : List Nat)
    (den : Nat) (positive : 0 < den) (mass : counts.sum = den) (nonzero : ∀ count ∈ counts, 0 < count) :
    ExactLog.Equiv (first.value (ofCounts counts den positive mass)) (second.value (ofCounts counts den positive mass)) := by
  have firstGrouped := grouped_uniform first counts den positive mass nonzero
  have secondGrouped := grouped_uniform second counts den positive mass nonzero
  have grouped := equiv_trans firstGrouped
    (equiv_trans (first.uniform_unique second den positive) (equiv_symm secondGrouped))
  have conditional : Equiv (listSum (counts.map (withinCount first den positive)))
      (listSum (counts.map (withinCount second den positive))) := by
    apply ExactLog.listSum_map_congr
    intro count member
    have live := nonzero count member
    simpa only [withinCount, dif_pos live] using
      scaleRatio_value_congr ⟨count, den, positive⟩ (first.uniform_unique second count live)
  have aligned := equiv_trans grouped (add_congr (equiv_refl _) (equiv_symm conditional))
  have bounds := (equiv_iff_le _ _).mp aligned
  exact (equiv_iff_le _ _).mpr
    ⟨(add_le_add_right_iff _ _ _).mp bounds.1, (add_le_add_right_iff _ _ _).mp bounds.2⟩

/-- Refinement uniqueness for every nonnegative count presentation. The
null labels are deleted in place in both measures before comparison. -/
theorem counts_unique (first second : UncertaintyMeasure) (counts : List Nat)
    (den : Nat) (positive : 0 < den) (mass : counts.sum = den) :
    Equiv (first.value (ofCounts counts den positive mass)) (second.value (ofCounts counts den positive mass)) := by
  have agreement := positive_counts_unique first second (counts.filter (fun n => decide (0 < n)))
    den positive ((sum_positive_counts counts).trans mass)
    (fun _ member => of_decide_eq_true (List.mem_filter.mp member).2)
  exact equiv_trans (first.counts_filter_positive counts den positive mass)
    (equiv_trans agreement (equiv_symm (second.counts_filter_positive counts den positive mass)))

end Thesis.Probability.UncertaintyMeasure
