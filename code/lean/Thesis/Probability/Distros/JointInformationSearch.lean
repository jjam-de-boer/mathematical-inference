import Thesis.Probability.Distros.TargetLearnability
import Thesis.Probability.Distros.ProjectedEntropyBoxes

/-!
# Certified information gain over finite rational joint-law constraints

The finite joint law contains a target and a transcript. Linear evidence
can express fixed sampling rows and prior constraints, or can declare
a different family of allowed couplings. The search boxes the two
marginals and the joint simultaneously. Each box needs only a rational
feasibility test and every returned witness satisfies the original
linear evidence exactly. Tightening entropy tolerance therefore yields
rational lower witnesses and upper bounds without assuming that a
rational law attains the supremum.
-/

namespace Thesis.Probability.Distros.StochasticStudy.TargetGrid

open Distro ExactLog PartialMomentProblem FiniteProbRecord

variable {C : Type u} {Y : Type v} [DecidableEq C] [DecidableEq Y]
    (grid : StochasticStudy.TargetGrid C Y)

private structure Cells (size : Nat) where
  target : Fin grid.target.cells.length → Fin (size + 1)
  outcomes : Fin grid.outcomes.cells.length → Fin (size + 1)
  joint : Fin grid.pairs.cells.length → Fin (size + 1)

private def boxes (problem : PartialMomentProblem (C × Y)) {size : Nat}
    (positive : 0 < size) (cells : grid.Cells size) : PartialMomentProblem (C × Y) :=
  let withTarget := problem.withReadoutBox Prod.fst grid.target size positive cells.target
  let withOutcomes := withTarget.withReadoutBox Prod.snd grid.outcomes size positive cells.outcomes
  withOutcomes.withReadoutBox id grid.pairs size positive cells.joint

private def enumerate (size : Nat) : List (grid.Cells size) :=
  (ProbabilityBoxes.enumerate grid.target.cells.length size).flatMap fun a =>
    (ProbabilityBoxes.enumerate grid.outcomes.cells.length size).flatMap fun b =>
      (ProbabilityBoxes.enumerate grid.pairs.cells.length size).map fun c => ⟨a, b, c⟩

omit [DecidableEq C] [DecidableEq Y] in
private theorem enumerate_complete {size : Nat} (cells : grid.Cells size) : cells ∈ grid.enumerate size := by
  obtain ⟨a, b, c⟩ := cells
  apply List.mem_flatMap.mpr
  refine ⟨a, ProbabilityBoxes.enumerate_complete _ _ a, List.mem_flatMap.mpr ?_⟩
  exact ⟨b, ProbabilityBoxes.enumerate_complete _ _ b, List.mem_map.mpr ⟨c, ProbabilityBoxes.enumerate_complete _ _ c, rfl⟩⟩

private def InBox {A : Type w} [DecidableEq A] (axis : EntropyGrid A) {size : Nat}
    (positive : 0 < size) (indices : Fin axis.cells.length → Fin (size + 1)) (law : Distro A) : Prop :=
  ∀ i, QProb.LE (ProbabilityBoxes.lower (indices i) positive) (law.pmf (axis.cells.get i)) ∧
    QProb.LE (law.pmf (axis.cells.get i)) (ProbabilityBoxes.upper (indices i) positive)

private theorem boxes_iff {size : Nat} (problem : PartialMomentProblem (C × Y)) (positive : 0 < size)
    (cells : grid.Cells size) (law : Distro (C × Y)) :
    (grid.boxes problem positive cells).Admissible law ↔
      ((problem.Admissible law ∧ InBox grid.target positive cells.target (law.map Prod.fst)) ∧
        InBox grid.outcomes positive cells.outcomes (law.map Prod.snd)) ∧
      InBox grid.pairs positive cells.joint (law.map id) := by
  simp only [boxes, admissible_withReadoutBox_iff, InBox]

private def locate {A : Type w} [DecidableEq A] (axis : EntropyGrid A) (law : Distro A) (size : Nat) :
    Fin axis.cells.length → Fin (size + 1) :=
  fun i => ProbabilityBoxes.locate (law.pmf (axis.cells.get i))
    (by simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using
      law.record.probVal_le_one (singletonEvent (axis.cells.get i))) size

private theorem locate_valid {A : Type w} [DecidableEq A] (axis : EntropyGrid A) (law : Distro A)
    {size : Nat} (positive : 0 < size) :
    InBox axis positive (locate axis law size) law :=
  fun _ => ProbabilityBoxes.locate_bounds _ _ _ positive

private theorem entropy_close {A : Type w} [DecidableEq A] (axis : EntropyGrid A) (complete : ∀ a, a ∈ axis.cells)
    (p q : Distro A) {tolerance : QProb} (positive : 0 < tolerance.num)
    (size : Nat) (sizePositive : 0 < size) (enough : (axis.continuityThreshold tolerance).den ≤ size)
    (index : Fin axis.cells.length → Fin (size + 1))
    (left : InBox axis sizePositive index p) (right : InBox axis sizePositive index q) :
    let a := p.entropy axis (fun atom _ _ => complete atom.1)
    let b := q.entropy axis (fun atom _ _ => complete atom.1)
    LE a (add b (ofQProb tolerance)) ∧ LE b (add a (ofQProb tolerance)) := by
  have width : QProb.LE (ProbabilityBoxes.width size sizePositive) (axis.continuityThreshold tolerance) := by
    change 1 * (axis.continuityThreshold tolerance).den ≤ 1 * size
    simpa only [Nat.one_mul] using enough
  have close (cell : A) (member : cell ∈ axis.cells) :
      QProb.LE (p.pmf cell) (QProb.add (q.pmf cell) (axis.continuityThreshold tolerance)) ∧
      QProb.LE (q.pmf cell) (QProb.add (p.pmf cell) (axis.continuityThreshold tolerance)) := by
    obtain ⟨i, within, same⟩ := List.getElem_of_mem member
    have pair := ProbabilityBoxes.same_box_close (index ⟨i, within⟩) sizePositive _ _
      (left ⟨i, within⟩) (right ⟨i, within⟩)
    simp only [List.get_eq_getElem, same] at pair
    exact ⟨QProb.le_trans pair.1 (QProb.add_le_add (QProb.le_refl _) width),
      QProb.le_trans pair.2 (QProb.add_le_add (QProb.le_refl _) width)⟩
  exact p.entropy_uniform_continuity q axis (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
    tolerance positive (fun cell member => (close cell member).1) (fun cell member => (close cell member).2)

private theorem neg_le_with_slack {a b e : ExactLog} (order : LE b (add a e)) :
    LE (neg a) (add (neg b) e) := by
  have negative := (neg_le_neg_iff _ _).mpr order
  rw [neg_add] at negative
  have lifted := (add_le_add_right_iff _ _ e).mpr negative
  have cancel : Equiv (add (add (neg a) (neg e)) e) (neg a) := by
    rw [add_assoc]
    exact equiv_trans (add_congr (equiv_refl _) (equiv_trans (add_comm _ _) (add_neg _)))
      (by rw [add_zero]; exact equiv_refl _)
  exact (le_congr cancel (equiv_refl _)).mp lifted

private theorem information_upper {p q : Distro (C × Y)} {tolerance : QProb} (positive : 0 < tolerance.num)
    {size : Nat} (sizePositive : 0 < size) (cells : grid.Cells size)
    (problem : PartialMomentProblem (C × Y)) (left : (grid.boxes problem sizePositive cells).Admissible p)
    (right : (grid.boxes problem sizePositive cells).Admissible q)
    (roomTarget : (grid.target.continuityThreshold tolerance).den ≤ size)
    (roomOutcomes : (grid.outcomes.continuityThreshold tolerance).den ≤ size)
    (roomPairs : (grid.pairs.continuityThreshold tolerance).den ≤ size) :
    let e := ofQProb tolerance
    LE (grid.information p) (add (grid.information q) (add (add e e) e)) := by
  have lp := (grid.boxes_iff problem sizePositive cells p).mp left
  have rp := (grid.boxes_iff problem sizePositive cells q).mp right
  have target := entropy_close grid.target grid.targetComplete _ _ positive size sizePositive roomTarget cells.target lp.1.1.2 rp.1.1.2
  have transcript := entropy_close grid.outcomes grid.outcomesComplete _ _ positive size sizePositive roomOutcomes cells.outcomes lp.1.2 rp.1.2
  rw [Distro.map_id] at lp rp
  have joint := entropy_close grid.pairs grid.pairsComplete _ _ positive size sizePositive roomPairs cells.joint lp.2 rp.2
  have pairBound := add_le_add target.1 transcript.1
  have all := add_le_add ((le_congr (equiv_refl _) (add_four _ _ _ _)).mp pairBound) (neg_le_with_slack joint.2)
  exact (le_congr (equiv_refl _) (add_four _ _ _ _)).mp all

/-- An admissible rational approximation and a certified global upper
bound at three times the entropy-box tolerance. -/
structure InformationApproximation (problem : PartialMomentProblem (C × Y)) (tolerance : QProb) where
  witness : {law : Distro (C × Y) // problem.Admissible law}
  upper : ∀ law, problem.Admissible law →
    let e := ofQProb tolerance
    LE (grid.information law) (add (grid.information witness.val) (add (add e e) e))

/-- Enumerate exact rational feasible boxes. An initial feasible law can
come from the existing moment solver and also handles a degenerate grid. -/
def approximateInformation (problem : PartialMomentProblem (C × Y))
    (initial : problem.CompatibleLaw) (tolerance : QProb) (positive : 0 < tolerance.num) :
    grid.InformationApproximation problem tolerance := by
  let ta := (grid.target.continuityThreshold tolerance).den
  let tb := (grid.outcomes.continuityThreshold tolerance).den
  let tc := (grid.pairs.continuityThreshold tolerance).den
  let size := ta + tb + tc
  have validSize : 0 < size := Nat.add_pos_left (Nat.add_pos_left (grid.target.continuityThreshold tolerance).den_pos _) _
  let inspect := fun cells : grid.Cells size =>
    match (grid.boxes problem validSize cells).solve with
    | .feasible fits => some (⟨fits.distro,
        ((grid.boxes_iff problem validSize cells fits.distro).mp ⟨fits.support, fits.moments⟩).1.1.1⟩ :
          {law : Distro (C × Y) // problem.Admissible law})
    | .infeasible _ => none
  let candidates := (grid.enumerate size).filterMap inspect
  let score := fun law : {law : Distro (C × Y) // problem.Admissible law} => grid.information law.val
  let start : {law : Distro (C × Y) // problem.Admissible law} := ⟨initial.distro, initial.support, initial.moments⟩
  let winner := selectScoreMaximum score start candidates
  refine ⟨winner, ?_⟩
  intro law valid
  let label : grid.Cells size := ⟨locate grid.target (law.map Prod.fst) size,
    locate grid.outcomes (law.map Prod.snd) size, locate grid.pairs (law.map id) size⟩
  have inside := (grid.boxes_iff problem validSize label law).mpr
    ⟨⟨⟨valid, locate_valid _ _ validSize⟩, locate_valid _ _ validSize⟩, locate_valid _ _ validSize⟩
  cases result : (grid.boxes problem validSize label).solve with
  | infeasible refutation =>
    exact False.elim ((grid.boxes problem validSize label).refutation_not_realizable refutation ⟨law, inside.1, inside.2⟩)
  | feasible fitted =>
    let point : {law : Distro (C × Y) // problem.Admissible law} :=
      ⟨fitted.distro, ((grid.boxes_iff problem validSize label fitted.distro).mp ⟨fitted.support, fitted.moments⟩).1.1.1⟩
    have member : point ∈ candidates := by
      apply List.mem_filterMap.mpr
      refine ⟨label, grid.enumerate_complete label, ?_⟩
      simp only [inspect, result, point]
    have close := grid.information_upper positive validSize label problem inside ⟨fitted.support, fitted.moments⟩
      (Nat.le_trans (Nat.le_add_right ta tb) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_add_left tb ta) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
    have rank := (selectScoreMaximum_bounds score start candidates).2 point member
    exact le_trans close ((add_le_add_right_iff _ _ _).mpr rank)

/-- The joint evidence can itself be inconsistent. No numerical bound
or prior witness is returned in that branch. -/
inductive InformationResult (problem : PartialMomentProblem (C × Y)) (tolerance : QProb) where
  | infeasible (refute : ∀ law, problem.Admissible law → False)
  | approximate (certificate : grid.InformationApproximation problem tolerance)

/-- Solve the rational evidence and, if feasible, return a certified
information approximation with its original joint-law witness. -/
def solveInformation (problem : PartialMomentProblem (C × Y)) (tolerance : QProb)
    (positive : 0 < tolerance.num) : grid.InformationResult problem tolerance :=
  match problem.solve with
  | .infeasible refutation => .infeasible (fun law admitted =>
      problem.refutation_not_realizable refutation ⟨law, admitted.1, admitted.2⟩)
  | .feasible initial => .approximate (grid.approximateInformation problem initial tolerance positive)

end Thesis.Probability.Distros.StochasticStudy.TargetGrid
