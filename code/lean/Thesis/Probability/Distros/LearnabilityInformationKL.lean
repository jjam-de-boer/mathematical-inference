import Thesis.Probability.Distros.TargetLearnability
import Thesis.Probability.Distros.RelativeEntropyReferenceLift
import Thesis.Probability.FiniteRecordOverlap
import Thesis.Probability.ExactLogPositiveEnclosure

/-!
Mutual information of a target and a transcript is the KL divergence
from their joint law to the product of their marginals. A transcript
relabelling applies to both laws by the same map. Finite KL grouping
then proves that retaining a readout of the transcript cannot increase
information about the target.
-/

namespace Thesis.Probability.Distros.StochasticStudy.TargetGrid

open ExactLog FiniteProbRecord

variable {C : Type u} {Y : Type v} [DecidableEq C] [DecidableEq Y]

private theorem regroup_sum (targets : List B) (family : B → List A) (weights : A → ExactLog) :
    listSum ((targets.flatMap family).map weights) =
      listSum (targets.map fun b => listSum ((family b).map weights)) := by
  induction targets with
  | nil => rfl
  | cons b rest ih => simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

private theorem grid_mean_map {A : Type a} {B : Type b} [DecidableEq A] [DecidableEq B]
    (p : Distro A) (source : EntropyGrid A) (target : EntropyGrid B) (f : A → B)
    (sourceSupport : p.AlmostSurely (fun a => a ∈ source.cells))
    (covers : ∀ a ∈ source.cells, f a ∈ target.cells) (cost : B → ExactLog) :
    Equiv (p.gridLogExpectation source (cost ∘ f)) ((p.map f).gridLogExpectation target cost) := by
  let term := fun a => scaleRatio (p.pmf a) (cost (f a))
  have order := source.fiber_partition target f covers
  refine equiv_trans (listSum_perm (order.map term)) ?_
  rw [regroup_sum]
  apply listSum_map_congr
  intro b _
  have same := listSum_map_congr (source.fiber f b) term (fun a => scaleRatio (p.pmf a) (cost b)) (fun a included => by
    have fibre : f a = b := of_decide_eq_true (List.mem_filter.mp included).2
    rw [show term a = scaleRatio (p.pmf a) (cost (f a)) from rfl, fibre]
    exact equiv_refl _)
  have combined := listSum_scaleRatio_weights ((source.fiber f b).map p.pmf) (cost b)
  rw [List.map_map] at combined
  exact equiv_trans same <| equiv_trans combined <|
    scaleRatio_weight_congr (QProb.equiv_symm (p.map_pmf_fiber_supported f source sourceSupport b)) _

private theorem product_mass (p : Distro C) (q : Distro Y) (a : C × Y) :
    QProb.Equiv ((p.product q).pmf a) (QProb.mul (p.pmf a.1) (q.pmf a.2)) := by
  have event : singletonEvent a = (fun z => singletonEvent a.1 z.1 && singletonEvent a.2 z.2) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩,
      fun eq => Prod.ext eq.1 eq.2⟩
  change QProb.Equiv ((p.product q).record.probVal (singletonEvent a)) _
  rw [event]
  exact p.record.product_probVal q.record _ _

private theorem map_live {A : Type a} {B : Type b} [DecidableEq A] [DecidableEq B]
    (p : Distro A) (f : A → B) (a : A) (live : 0 < (p.pmf a).num) : 0 < ((p.map f).pmf (f a)).num := by
  let event := fun x => singletonEvent (f a) (f x)
  have monotone := p.record.probVal_mono (singletonEvent a) event (fun x seen => by
    have equal : x = a := of_decide_eq_true seen
    rw [equal]
    exact decide_eq_true rfl)
  exact (QProb.equiv_num_pos_iff (p.map_pmf f (f a))).mpr
    (Nat.lt_of_lt_of_le live (Nat.le_of_mul_le_mul_right monotone p.record.den_pos))

private theorem ref_log_mul {a b : QProb} (la : 0 < a.num) (lb : 0 < b.num) :
    Equiv (referenceLogScore (QProb.mul a b)) (add (referenceLogScore a) (referenceLogScore b)) := by
  have live : 0 < (QProb.mul a b).num := Nat.mul_pos la lb
  simp only [referenceLogScore, dif_pos live, dif_pos la, dif_pos lb, crossEntropyTerm, scaleRatio_one]
  rw [log_mul]
  exact (log_equiv_log_iff _ _).mpr (by simp only [PositiveRatio.Equiv, PositiveRatio.toQProb,
    QProb.Equiv, PositiveRatio.mul, PositiveRatio.inv, QProb.mul])

/-- The expected score of a product reference depends only on the two
observed marginal laws. Null observed cells carry zero weight. -/
theorem product_reference_score (grid : TargetGrid C Y) (joint : Distro (C × Y))
    (p : Distro C) (q : Distro Y)
    (dominated : joint.GridAbsolutelyContinuous (p.product q) grid.pairs) :
    Equiv (joint.gridLogExpectation grid.pairs (referenceLogScore ∘ (p.product q).pmf))
      (add ((joint.map Prod.fst).gridLogExpectation grid.target (referenceLogScore ∘ p.pmf))
        ((joint.map Prod.snd).gridLogExpectation grid.outcomes (referenceLogScore ∘ q.pmf))) := by
  let scoreA := referenceLogScore ∘ p.pmf
  let scoreB := referenceLogScore ∘ q.pmf
  have split : Equiv (joint.gridLogExpectation grid.pairs (referenceLogScore ∘ (p.product q).pmf))
      (add (joint.gridLogExpectation grid.pairs (scoreA ∘ Prod.fst))
        (joint.gridLogExpectation grid.pairs (scoreB ∘ Prod.snd))) := by
    refine equiv_trans ?_ (listSum_map_add _ _ _)
    apply listSum_map_congr
    intro cell included
    by_cases live : 0 < (joint.pmf cell).num
    · have factor := product_mass p q cell
      have positive := (QProb.equiv_num_pos_iff factor).mp (dominated cell included live)
      have terms := ref_log_mul (Nat.pos_of_mul_pos_right positive) (Nat.pos_of_mul_pos_left positive)
      exact equiv_trans (scaleRatio_value_congr _ (equiv_trans (referenceLogScore_congr factor) terms))
        (scaleRatio_add_value _ _ _)
    · have vanishes (v : ExactLog) : Equiv (scaleRatio (joint.pmf cell) v) zero := by
        have null := Nat.eq_zero_of_not_pos live
        have zeroMass : QProb.Equiv (joint.pmf cell) QProb.zero := by
          simp only [QProb.Equiv, QProb.zero, null, Nat.zero_mul]
        exact equiv_trans (scaleRatio_weight_congr zeroMass v) (scaleRatio_zero_weight v)
      exact equiv_trans (vanishes _) (equiv_symm (equiv_trans (add_congr (vanishes _) (vanishes _))
        (by rw [zero_add]; exact equiv_refl _)))
  exact equiv_trans split
    (add_congr (grid_mean_map joint grid.pairs grid.target Prod.fst
      (fun atom _ _ => grid.pairsComplete atom.1) (fun cell _ => grid.targetComplete cell.1) scoreA)
      (grid_mean_map joint grid.pairs grid.outcomes Prod.snd
        (fun atom _ _ => grid.pairsComplete atom.1) (fun cell _ => grid.outcomesComplete cell.2) scoreB))

/-- A strictly positive marginal reference in each coordinate yields
strictly positive reference probabilities on the full product grid. -/
theorem product_reference_positive (grid : TargetGrid C Y) (p : Distro C) (q : Distro Y)
    (left : p.GridPositive grid.target) (right : q.GridPositive grid.outcomes) :
    (p.product q).GridPositive grid.pairs :=
  fun cell _ => (QProb.equiv_num_pos_iff (product_mass p q cell)).mpr
    (Nat.mul_pos (left cell.1 (grid.targetComplete cell.1)) (right cell.2 (grid.outcomesComplete cell.2)))

private theorem entropy_is_self_score (p : Distro C) (grid : EntropyGrid C)
    (support : p.AlmostSurely (fun a => a ∈ grid.cells)) :
    Equiv (p.gridLogExpectation grid (referenceLogScore ∘ p.pmf)) (p.entropy grid support) := by
  apply listSum_map_congr
  intro a _
  by_cases live : 0 < (p.pmf a).num
  · simp only [Function.comp_def, referenceLogScore, entropyTerm, dif_pos live, crossEntropyTerm, scaleRatio_one]
    exact equiv_refl _
  · simp only [Function.comp_def, referenceLogScore, entropyTerm, dif_neg live]
    exact scaleRatio_zero_value _

def independentMarginals (joint : Distro (C × Y)) : Distro (C × Y) :=
  (joint.map Prod.fst).product (joint.map Prod.snd)

theorem independentMarginals_dominated (grid : TargetGrid C Y) (joint : Distro (C × Y)) :
    joint.GridAbsolutelyContinuous (independentMarginals joint) grid.pairs := by
  intro cell _ live
  exact (QProb.equiv_num_pos_iff (product_mass (joint.map Prod.fst) (joint.map Prod.snd) cell)).mpr
    (Nat.mul_pos (map_live joint Prod.fst cell live) (map_live joint Prod.snd cell live))

theorem information_eq_kl (grid : TargetGrid C Y) (joint : Distro (C × Y)) :
    Equiv (grid.information joint)
      (joint.relativeEntropyOnSupport (independentMarginals joint) grid.pairs
        (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
        (grid.independentMarginals_dominated joint)) := by
  let a := joint.map Prod.fst
  let b := joint.map Prod.snd
  have common := grid.product_reference_score joint a b (grid.independentMarginals_dominated joint)
  have left := entropy_is_self_score a grid.target (fun atom _ _ => grid.targetComplete atom.1)
  have right := entropy_is_self_score b grid.outcomes (fun atom _ _ => grid.outcomesComplete atom.1)
  exact equiv_symm (equiv_trans (joint.relativeEntropyOnSupport_score_sub (independentMarginals joint) grid.pairs
    (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.pairsComplete atom.1)
    (grid.independentMarginals_dominated joint))
    (add_congr (equiv_trans common (add_congr left right)) (equiv_refl _)))

/-- Any deterministic processing of the transcript can only lose
information about the original target. -/
theorem information_readout_le {Z : Type w} [DecidableEq Z] (source : TargetGrid C Y) (target : TargetGrid C Z)
    (joint : Distro (C × Y)) (readout : Y → Z) :
    let mapped := joint.map (fun x => (x.1, readout x.2))
    LE (target.information mapped) (source.information joint) := by
  let f := fun x : C × Y => (x.1, readout x.2)
  let mapped := joint.map f
  let base : ReferenceRefinement (C × Y) (C × Z) := {
    source := source.pairs
    target := target.pairs
    meaning := f
    covers := fun cell _ => target.pairsComplete (f cell)
    reference := independentMarginals joint
    supported := fun atom _ _ => source.pairsComplete atom.1 }
  let fine : base.Fine := ⟨joint, (fun atom _ _ => source.pairsComplete atom.1),
    source.independentMarginals_dominated joint⟩
  let coarse := base.project fine
  have reference : base.coarseReference.SameLaw (independentMarginals mapped) := by
    intro event
    have fst : mapped.map Prod.fst = joint.map Prod.fst := joint.map_comp f Prod.fst
    have snd : mapped.map Prod.snd = (joint.map Prod.snd).map readout :=
      (joint.map_comp f Prod.snd).trans (joint.map_comp Prod.snd readout).symm
    change QProb.Equiv (((independentMarginals joint).map f).record.probVal event)
      ((independentMarginals mapped).record.probVal event)
    unfold independentMarginals
    rw [fst, snd]
    exact QProb.equiv_trans (Distro.map_probVal _ _ _) (QProb.equiv_symm
      ((joint.map Prod.fst).record.product_map_right_probVal (joint.map Prod.snd).record readout event))
  have coarseForm := coarse.val.relativeEntropyOnSupport_eq_gridSum base.coarseReference target.pairs
    coarse.property.1 (fun atom _ _ => target.pairsComplete atom.1) coarse.property.2
  have targetForm := mapped.relativeEntropyOnSupport_eq_gridSum (independentMarginals mapped) target.pairs
    (fun atom _ _ => target.pairsComplete atom.1) (fun atom _ _ => target.pairsComplete atom.1)
    (target.independentMarginals_dominated mapped)
  have terms : Equiv (finiteKLSum (target.pairs.cells.map fun x => (mapped.pmf x, base.coarseReference.pmf x)))
      (finiteKLSum (target.pairs.cells.map fun x => (mapped.pmf x, (independentMarginals mapped).pmf x))) := by
    unfold finiteKLSum
    rw [List.map_map, List.map_map]
    exact listSum_map_congr _ _ _ (fun cell _ => finiteKLTerm_congr (QProb.equiv_refl _) (reference (singletonEvent cell)))
  have joined := equiv_trans coarseForm (equiv_trans terms (equiv_symm targetForm))
  exact (le_congr (equiv_trans joined (equiv_symm (target.information_eq_kl mapped)))
    (equiv_symm (source.information_eq_kl joint))).mp (base.coarse_le_fine fine)

private theorem prob_le_union (law : Distro A) (first second : Event A) :
    QProb.LE (law.record.probVal (union first second))
      (QProb.add (law.record.probVal first) (law.record.probVal second)) := by
  let c := eventMass law.record.atoms (union first second)
  let a := eventMass law.record.atoms first
  let b := eventMass law.record.atoms second
  have split := eventMass_union_add_inter law.record.atoms first second
  have count : c ≤ a + b := by
    change c + eventMass law.record.atoms (inter first second) = a + b at split
    rw [← split]
    exact Nat.le_add_right _ _
  change c * (law.record.den * law.record.den) ≤ (a * law.record.den + b * law.record.den) * law.record.den
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ count

private theorem readout_event_close {A : Type a} {B : Type b}
    (law : Distro A) (f g : A → B) (error : Event A) (agrees : ∀ a, error a = false → f a = g a)
    (event : Event B) (budget : QProb) (bounded : QProb.LE (law.record.probVal error) budget) :
    QProb.LE ((law.map f).record.probVal event) (QProb.add ((law.map g).record.probVal event) budget) := by
  let left : Event A := fun a => event (f a)
  let right : Event A := fun a => event (g a)
  have incl (a : A) (hit : left a = true) : union right error a = true := by
    cases checked : error a
    · have kept : right a = true := by simpa only [left, right, agrees a checked] using hit
      simp only [union, kept, Bool.true_or]
    · simp only [union, checked, Bool.or_true]
  have followed := QProb.le_trans (law.record.probVal_mono left (union right error) incl) (prob_le_union law right error)
  exact QProb.le_trans
    (QProb.le_congr (QProb.equiv_symm (law.map_probVal f event))
      (QProb.add_congr (QProb.equiv_symm (law.map_probVal g event)) (QProb.equiv_refl _)) followed)
    (QProb.add_le_add (QProb.le_refl _) bounded)

private theorem entropy_diagonal (law : Distro C) (classes : EntropyGrid C)
    (complete : ∀ c, c ∈ classes.cells) (grid : EntropyGrid (C × C)) (pairsComplete : ∀ xy, xy ∈ grid.cells) :
    Equiv ((law.map (fun x => (x,x))).entropy grid (fun atom _ _ => pairsComplete atom.1))
      (law.entropy classes (fun atom _ _ => complete atom.1)) := by
  let f := fun x : C => (x,x)
  let diagonal := law.map f
  let score := referenceLogScore ∘ diagonal.pmf
  have sameMass (c : C) : QProb.Equiv (diagonal.pmf (c,c)) (law.pmf c) := by
    have event : (fun x => singletonEvent (c,c) (f x)) = singletonEvent c := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [singletonEvent, decide_eq_true_eq, f, Prod.mk.injEq, and_self]
    have mapped := law.map_pmf f (c,c)
    rw [event] at mapped
    exact mapped
  have improved : Equiv (law.gridLogExpectation classes (score ∘ f))
      (law.gridLogExpectation classes (referenceLogScore ∘ law.pmf)) := by
    exact listSum_map_congr classes.cells _ _ (fun cell _ =>
      scaleRatio_value_congr _ (referenceLogScore_congr (sameMass cell)))
  exact equiv_trans (equiv_symm (entropy_is_self_score diagonal grid (fun atom _ _ => pairsComplete atom.1))) <|
    equiv_trans (equiv_symm (grid_mean_map law classes grid f (fun atom _ _ => complete atom.1)
      (fun cell _ => pairsComplete (f cell)) score)) <|
    equiv_trans improved (entropy_is_self_score law classes _)

/-- A finite decoder witnesses an information guarantee. Its actual
misclassification probability must meet both coordinate tolerances.
Any sequence of independent experiments proved to have vanishing
decoder error can therefore use arbitrarily small information gaps. -/
theorem information_of_decoder (source : TargetGrid C Y) (joint : Distro (C × Y)) (readout : Y → C)
    (pairs : EntropyGrid (C × C)) (pairsComplete : ∀ xy, xy ∈ pairs.cells)
    (tolerance : QProb) (positive : 0 < tolerance.num)
    (smallMarginal : QProb.LE (joint.record.probVal (fun x => decide (x.1 ≠ readout x.2)))
      (source.target.continuityThreshold tolerance))
    (smallJoint : QProb.LE (joint.record.probVal (fun x => decide (x.1 ≠ readout x.2)))
      (pairs.continuityThreshold tolerance)) :
    LE ((joint.map Prod.fst).entropy source.target (fun atom _ _ => source.targetComplete atom.1))
      (add (source.information joint) (add (ofQProb tolerance) (ofQProb tolerance))) := by
  let err : Event (C × Y) := fun x => decide (x.1 ≠ readout x.2)
  let f := fun x : C × Y => (x.1, readout x.2)
  let g := fun x : C × Y => (x.1, x.1)
  let observed := joint.map f
  let diag := joint.map g
  let prior := joint.map Prod.fst
  let e := ofQProb tolerance
  let target : TargetGrid C C := ⟨source.target, source.target, pairs,
    source.targetComplete, source.targetComplete, pairsComplete⟩
  have agrees (x : C × Y) (none : err x = false) : f x = g x := by
    have equal : x.1 = readout x.2 := Decidable.byContradiction (of_decide_eq_false none)
    exact Prod.ext rfl equal.symm
  have sameLeft : observed.map Prod.fst = prior := joint.map_comp f Prod.fst
  have sameRight : observed.map Prod.snd = joint.map (readout ∘ Prod.snd) := joint.map_comp f Prod.snd
  have sameDiag : diag = prior.map (fun c => (c,c)) := (joint.map_comp Prod.fst (fun c => (c,c))).symm
  have marginal (c : C) (_ : c ∈ source.target.cells) :
      QProb.LE (prior.pmf c) (QProb.add ((observed.map Prod.snd).pmf c) (source.target.continuityThreshold tolerance)) ∧
      QProb.LE ((observed.map Prod.snd).pmf c) (QProb.add (prior.pmf c) (source.target.continuityThreshold tolerance)) := by
    rw [sameRight]
    exact ⟨readout_event_close joint Prod.fst (readout ∘ Prod.snd) err
        (fun x none => (congrArg Prod.snd (agrees x none)).symm) (singletonEvent c) _ smallMarginal,
      readout_event_close joint (readout ∘ Prod.snd) Prod.fst err
        (fun x none => congrArg Prod.snd (agrees x none)) (singletonEvent c) _ smallMarginal⟩
  have jointClose (c : C × C) (_ : c ∈ pairs.cells) :
      QProb.LE (observed.pmf c) (QProb.add (diag.pmf c) (pairs.continuityThreshold tolerance)) ∧
      QProb.LE (diag.pmf c) (QProb.add (observed.pmf c) (pairs.continuityThreshold tolerance)) :=
    ⟨readout_event_close joint f g err agrees (singletonEvent c) _ smallJoint,
      readout_event_close joint g f err (fun x no => (agrees x no).symm) (singletonEvent c) _ smallJoint⟩
  have nearM := prior.entropy_uniform_continuity (observed.map Prod.snd) source.target
    (fun atom _ _ => source.targetComplete atom.1) (fun atom _ _ => source.targetComplete atom.1)
    tolerance positive (fun c seen => (marginal c seen).1) (fun c seen => (marginal c seen).2)
  have nearJ := observed.entropy_uniform_continuity diag pairs
    (fun atom _ _ => pairsComplete atom.1) (fun atom _ _ => pairsComplete atom.1)
    tolerance positive (fun c seen => (jointClose c seen).1) (fun c seen => (jointClose c seen).2)
  have diagEntropy : Equiv (diag.entropy pairs (fun atom _ _ => pairsComplete atom.1))
      (prior.entropy source.target (fun atom _ _ => source.targetComplete atom.1)) := by
    rw [sameDiag]
    exact entropy_diagonal prior source.target source.targetComplete pairs pairsComplete
  have jointBelow := (le_congr (equiv_refl _) (add_congr diagEntropy (equiv_refl _))).mp nearJ.1
  have next := le_trans jointBelow ((add_le_add_right_iff _ _ e).mpr nearM.1)
  rw [add_assoc] at next
  have enough := (zero_le_sub_iff _ _).mpr next
  let h := prior.entropy source.target (fun atom _ _ => source.targetComplete atom.1)
  have improved := (add_le_add_left_iff _ _ h).mpr enough
  rw [add_zero] at improved
  let hd := (observed.map Prod.snd).entropy target.outcomes (fun atom _ _ => target.outcomesComplete atom.1)
  let hj := observed.entropy target.pairs (fun atom _ _ => target.pairsComplete atom.1)
  let delta := add e e
  have before : LE h (add (target.information observed) delta) := by
    refine (le_congr (equiv_refl _) ?_).mp improved
    change Equiv (add h (add (add hd delta) (neg hj)))
      (add (add (add ((observed.map Prod.fst).entropy target.target
        (fun atom _ _ => target.targetComplete atom.1)) hd) (neg hj)) delta)
    rw [sameLeft]
    change Equiv (add h (add (add hd delta) (neg hj))) (add (add (add h hd) (neg hj)) delta)
    rw [add_assoc hd delta (neg hj), add_assoc (add h hd) (neg hj) delta, add_assoc h hd]
    exact add_congr (equiv_refl _) (add_congr (equiv_refl _) (add_comm _ _))

  exact le_trans before ((add_le_add_right_iff _ _ (add e e)).mpr (source.information_readout_le target joint readout))

/-- The information functional depends only on the joint law. -/
theorem information_sameLaw (grid : TargetGrid C Y) {left right : Distro (C × Y)} (same : left.SameLaw right) :
    Equiv (grid.information left) (grid.information right) := by
  unfold TargetGrid.information mutualInformation sub
  exact add_congr (add_congr (Distro.entropy_sameLaw (same.map Prod.fst) _ _ _)
    (Distro.entropy_sameLaw (same.map Prod.snd) _ _ _)) (neg_congr (Distro.entropy_sameLaw same _ _ _))

end Thesis.Probability.Distros.StochasticStudy.TargetGrid
