import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.Distros.EntropyContinuity
import Thesis.Probability.FiniteRationalMoment

/-!
# Expected information for finite stochastic experiments

Each hypothesis supplies a certified finite transcript law. A prior
induces the transcript mixture. The information objective is the
entropy of that mixture less mean entropy of the sampling rows. The
calculation works with exact logs, including zero probabilities.

A candidate list gives an exact maximizing rational witness on that
list. If a checked cover controls the output masses and average
conditional entropy across a larger admissible class, the same search
certifies an error bound on that entire class.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

/-- All experiments in the class have the same finite transcript grid,
which is allowed to include unused transcripts. -/
structure StochasticStudy (H : Type u) (Y : Type v) where
  grid : EntropyGrid Y
  row : H → Distro Y
  supports : ∀ h, (row h).AlmostSurely (fun y => y ∈ grid.cells)

namespace StochasticStudy

variable {H : Type u} {Y : Type v} (study : StochasticStudy H Y)

def output (prior : Distro H) : Distro Y :=
  ⟨(RecordMixture.ofSelector prior.record (fun h => (study.row h).record)).law⟩

private theorem leaf_support (tree : RecordMixture Y)
    (supported : ∀ r ∈ tree.leaves, (⟨r⟩ : Distro Y).AlmostSurely (fun y => y ∈ study.grid.cells)) :
    (⟨tree.law⟩ : Distro Y).AlmostSurely (fun y => y ∈ study.grid.cells) := by
  induction tree with
  | leaf record => exact supported record (List.mem_cons_self ..)
  | mix first second w₁ w₂ total ih₁ ih₂ =>
      exact (⟨first.law⟩ : Distro Y).mixture_support ⟨second.law⟩ w₁ w₂ total _
        (ih₁ (fun r member => supported r (List.mem_append_left _ member)))
        (ih₂ (fun r member => supported r (List.mem_append_right _ member)))

theorem output_support (prior : Distro H) :
    (study.output prior).AlmostSurely (fun y => y ∈ study.grid.cells) := by
  apply study.leaf_support
  intro record member
  obtain ⟨entry, _, same⟩ := RecordMixture.ofSelector_leaf prior.record
    (fun h => (study.row h).record) record member
  rw [← same]
  exact study.supports entry.1

variable [DecidableEq Y]

def conditionalEntropy (prior : Distro H) : ExactLog :=
  ExactLog.listSum (prior.record.atoms.map fun row =>
    ExactLog.scaleRatio ⟨row.2, prior.record.den, prior.record.den_pos⟩
      ((study.row row.1).entropy study.grid (study.supports row.1)))

def gain (prior : Distro H) : ExactLog :=
  ExactLog.sub ((study.output prior).entropy study.grid (study.output_support prior))
    (study.conditionalEntropy prior)

private theorem expectation_congr (prior : Distro H) (f g : H → SignedRatio)
    (same : ∀ h, SignedRatio.Equiv (f h) (g h)) :
    SignedRatio.Equiv (prior.record.rationalMean f) (prior.record.rationalMean g) := by
  refine SignedRatio.divideNat_congr ?_ prior.record.den prior.record.den_pos
  change SignedRatio.Equiv (rationalAtomSum prior.record.atoms f) (rationalAtomSum prior.record.atoms g)
  induction prior.record.atoms with
  | nil => exact SignedRatio.equiv_refl _
  | cons head tail ih =>
      exact SignedRatio.add_congr (SignedRatio.scaleNat_congr _ (same head.1)) ih

/-- A classifier is valid when the full transcript row is constant in
each class. Gain for any fine prior depends only on its class law.
No same-prior or pointwise representation assumption is imposed on
otherwise equivalent rows. -/
theorem gain_factor {C : Type w} (coarse : StochasticStudy C Y) (classify : H → C)
    (sameGrid : study.grid = coarse.grid)
    (constant : ∀ h, (study.row h).SameLaw (coarse.row (classify h))) (prior : Distro H) :
    ExactLog.Equiv (study.gain prior) (coarse.gain (prior.map classify)) := by
  cases study with
  | mk grid row supports =>
    change grid = coarse.grid at sameGrid
    subst grid
    let fine : StochasticStudy H Y := ⟨coarse.grid, row, supports⟩
    have sameOutput : (fine.output prior).SameLaw (coarse.output (prior.map classify)) := by
      intro event
      apply (QProb.toSignedRatio_equiv_iff _ _).mp
      refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event _ _ event) <|
        SignedRatio.equiv_trans (expectation_congr prior _ _ (fun h => QProb.toSignedRatio_congr (constant h event))) <|
        SignedRatio.equiv_trans (SignedRatio.equiv_symm (by
          change SignedRatio.Equiv ((prior.record.map classify).rationalMean _) _
          rw [prior.record.rationalMean_map classify]
          exact SignedRatio.equiv_refl _)) <|
        SignedRatio.equiv_symm (RecordMixture.ofSelector_event _ _ event)
    have sameConditional : ExactLog.Equiv (fine.conditionalEntropy prior)
        (coarse.conditionalEntropy (prior.map classify)) := by
      unfold conditionalEntropy
      change ExactLog.Equiv _ (ExactLog.listSum (((prior.record.atoms.map
        (fun entry => (classify entry.1, entry.2))).map _)))
      rw [List.map_map]
      apply ExactLog.listSum_map_congr
      intro entry _
      apply ExactLog.scaleRatio_value_congr
      exact Distro.entropy_sameLaw (constant entry.1) coarse.grid _ _
    exact ExactLog.add_congr (Distro.entropy_sameLaw sameOutput _ _ _) (ExactLog.neg_congr sameConditional)

/-- For finite catalogues, checking exact objective comparison needs
only comparisons of positive rational powers. Ties keep the earlier
candidate. -/
def best (study : StochasticStudy H Y) (incumbent : Distro H) : List (Distro H) → Distro H
  | [] => incumbent
  | candidate :: remaining =>
      best study (if ExactLog.LE (study.gain candidate) (study.gain incumbent) then incumbent else candidate) remaining

theorem best_spec (incumbent : Distro H) (candidates : List (Distro H)) :
    study.best incumbent candidates ∈ incumbent :: candidates ∧
      ∀ p ∈ incumbent :: candidates, ExactLog.LE (study.gain p) (study.gain (study.best incumbent candidates)) := by
  induction candidates generalizing incumbent with
  | nil =>
      exact ⟨List.mem_cons_self .., fun p byMem => by
        have equal : p = incumbent := List.mem_singleton.mp byMem
        subst p
        exact ExactLog.le_refl _⟩
  | cons candidate tail ih =>
      simp only [best]
      split
      · rename_i earlier
        obtain ⟨whereBest, all⟩ := ih incumbent
        have keep : ∀ p ∈ incumbent :: tail, p ∈ incumbent :: candidate :: tail := by
          intro p occurs
          rcases List.mem_cons.mp occurs with rfl | inTail
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTail)
        refine ⟨keep _ whereBest, fun p occurs => ?_⟩
        rcases List.mem_cons.mp occurs with rfl | later
        · exact all _ (List.mem_cons_self ..)
        · rcases List.mem_cons.mp later with rfl | inTail
          · exact ExactLog.le_trans earlier (all _ (List.mem_cons_self ..))
          · exact all _ (List.mem_cons_of_mem _ inTail)
      · rename_i laterBetter
        obtain ⟨whereBest, all⟩ := ih candidate
        refine ⟨List.mem_cons_of_mem _ whereBest, fun p occurs => ?_⟩
        rcases List.mem_cons.mp occurs with rfl | later
        · have ordered := (ExactLog.le_total (study.gain candidate) (study.gain p)).resolve_left laterBetter
          exact ExactLog.le_trans ordered (all _ (List.mem_cons_self ..))
        · exact all _ later

/-- Cover certificate for the relevant class of priors. For each prior
it gives a candidate whose mixture coordinates are sufficiently close
and whose mean row entropy is suitable for the upper estimate. -/
structure Cover (admitted : Distro H → Prop) (incumbent : Distro H) (candidates : List (Distro H))
    (entropyTolerance : QProb) (costTolerance : ExactLog) where
  positive : 0 < entropyTolerance.num
  feasible : ∀ p ∈ incumbent :: candidates, admitted p
  covers : ∀ p, admitted p → ∃ q ∈ incumbent :: candidates,
    (∀ y ∈ study.grid.cells,
      QProb.LE ((study.output p).pmf y)
        (QProb.add ((study.output q).pmf y) (study.grid.continuityThreshold entropyTolerance))) ∧
    (∀ y ∈ study.grid.cells,
      QProb.LE ((study.output q).pmf y)
        (QProb.add ((study.output p).pmf y) (study.grid.continuityThreshold entropyTolerance))) ∧
    ExactLog.LE (study.conditionalEntropy q) (ExactLog.add (study.conditionalEntropy p) costTolerance)

/-- The certified approximation keeps an admissible rational witness
and entails a bound on the supremum, even when no rational optimizer
attains it. -/
theorem best_cover {admitted : Distro H → Prop} {incumbent : Distro H} {candidates : List (Distro H)}
    {tolerance : QProb} {costTolerance : ExactLog}
    (checked : study.Cover admitted incumbent candidates tolerance costTolerance) :
    let witness := study.best incumbent candidates
    admitted witness ∧ ∀ p, admitted p →
      ExactLog.LE (study.gain p) (ExactLog.add (study.gain witness)
        (ExactLog.add (ExactLog.ofSignedRatio tolerance.toSignedRatio) costTolerance)) := by
  let witness := study.best incumbent candidates
  obtain ⟨member, maximal⟩ := study.best_spec incumbent candidates
  refine ⟨checked.feasible witness member, fun p admittedP => ?_⟩
  obtain ⟨q, inList, close, reverse, cost⟩ := checked.covers p admittedP
  let ep := (study.output p).entropy study.grid (study.output_support p)
  let eq := (study.output q).entropy study.grid (study.output_support q)
  let cp := study.conditionalEntropy p
  let cq := study.conditionalEntropy q
  let e := ExactLog.ofSignedRatio tolerance.toSignedRatio
  have entropy : ExactLog.LE ep (ExactLog.add eq e) := ((study.output p).entropy_uniform_continuity
    (study.output q) study.grid (study.output_support p) (study.output_support q) tolerance checked.positive close reverse).1
  have costNeg : ExactLog.LE (ExactLog.neg cp) (ExactLog.add (ExactLog.neg cq) costTolerance) := by
    have negative := (ExactLog.neg_le_neg_iff _ _).mpr cost
    rw [ExactLog.neg_add] at negative
    have ordered := (ExactLog.add_le_add_right_iff _ _ costTolerance).mpr negative
    have remove := ExactLog.equiv_trans (show ExactLog.Equiv
        (ExactLog.add (ExactLog.add (ExactLog.neg cp) (ExactLog.neg costTolerance)) costTolerance)
        (ExactLog.add (ExactLog.neg cp) (ExactLog.add (ExactLog.neg costTolerance) costTolerance)) from
          by rw [ExactLog.add_assoc]; exact ExactLog.equiv_refl _)
      (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans
        (ExactLog.add_comm _ _) (ExactLog.add_neg costTolerance)))
    rw [ExactLog.add_zero] at remove
    exact (ExactLog.le_congr remove (ExactLog.equiv_refl _)).mp ordered
  have bounded := ExactLog.add_le_add entropy costNeg
  have regrouped := (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.add_four eq e (ExactLog.neg cq) costTolerance)).mp bounded
  exact ExactLog.le_trans regrouped (ExactLog.add_le_add (maximal q inList) (ExactLog.le_refl _))

end StochasticStudy
end Thesis.Probability.Distros
