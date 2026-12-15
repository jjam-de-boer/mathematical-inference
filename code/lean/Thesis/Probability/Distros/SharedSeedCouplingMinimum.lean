import Thesis.Probability.Distros.SharedSeedCouplingFibres
import Thesis.Probability.Distros.MomentCatalogueEntropyMinimum

/-!
# Attained rational minima for invariant-coordinate couplings

The two marginal laws are a finite set of exact event-moment equations.
One further equation requires agreement of the declared coordinates
with probability one. The complete finite pair grid and the exact
moment catalogue then give rational entropy minimizers in every
supported fibre. The optimum is their weighted sum plus the readout
entropy, with no conditioning or optimization at a null readout.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.CertainParity

open FiniteProbRecord FiniteProduct

local instance couplingMinimumWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def eventMoment (event : Event A) (target : QProb) : MomentInterval A :=
  MomentInterval.exact (fun a => if event a then 1 else 0) target.toSignedRatio

private theorem eventMoment_iff (law : Distro A) (event : Event A) (target : QProb) :
    (eventMoment event target).LawHolds law ↔ QProb.Equiv (law.record.probVal event) target := by
  have rescaled : SignedRatio.Equiv ((eventMoment event target).mean law) (law.record.probVal event).toSignedRatio :=
    SignedRatio.equiv_trans (law.rationalExpectation_congr _ _ (fun a => by
      change SignedRatio.Equiv ⟨(if event a then 1 else 0),1,Nat.zero_lt_one⟩
        (if event a then SignedRatio.one else SignedRatio.zero)
      cases event a <;> exact SignedRatio.equiv_refl _)) (law.rationalExpectation_indicator event)
  constructor
  · intro fit
    apply (QProb.toSignedRatio_equiv_iff _ _).mp
    apply SignedRatio.equiv_of_le_of_le
    · exact (SignedRatio.le_congr rescaled (SignedRatio.equiv_refl _)).mp fit.2
    · exact (SignedRatio.le_congr (SignedRatio.equiv_refl _) rescaled).mp fit.1
  · intro equality
    have same := SignedRatio.equiv_trans rescaled (QProb.toSignedRatio_congr equality)
    exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) same).mpr (SignedRatio.le_refl _),
      (SignedRatio.le_congr same (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _)⟩

private def badAgreement (access : Fin n → Bool) : Event (Word n × Word n) :=
  fun p => decide (pairRead access p ≠ invariantRead access p.2)

private theorem badAgreement_false (access : Fin n → Bool) (p : Word n × Word n)
    (agreement : ∀ i, access i = false → p.1 i = p.2 i) : badAgreement access p = false := by
  have same : pairRead access p = invariantRead access p.2 := by
    funext i
    change (if access i then false else p.1 i) = (if access i then false else p.2 i)
    cases active : access i
    · simpa only [active,Bool.false_eq_true,if_false] using agreement i active
    · rfl
  exact decide_eq_false (fun different => different same)

private theorem agreement_of_zero (law : Distro (Word n × Word n)) (access : Fin n → Bool)
    (null : QProb.Equiv (law.record.probVal (badAgreement access)) QProb.zero) :
    law.AlmostSurely (fun p => ∀ i, access i = false → p.1 i = p.2 i) := by
  intro atom seen live i fixed
  by_cases same : atom.1.1 i = atom.1.2 i
  · exact same
  · have different : pairRead access atom.1 ≠ invariantRead access atom.1.2 := by
      intro equality
      have atCoordinate := congrFun equality i
      exact same (by simpa only [pairRead,invariantRead,fixed,Bool.false_eq_true,if_false] using atCoordinate)
    have supported : law.record.EventPositive (badAgreement access) :=
      (eventMass_pos_iff_exists_atom _ _).mpr ⟨atom,seen,live,decide_eq_true different⟩
    exact False.elim (Nat.not_lt_zero _ ((QProb.equiv_num_pos_iff null).mp supported))

private def marginalMoment (targets : Bool → Distro (Word n)) (s : Bool) (word : Word n) :
    MomentInterval (Word n × Word n) :=
  eventMoment (fun p => singletonEvent word (pick p s)) ((targets s).pmf word)

private def couplingProblem (access : Fin n → Bool) (targets : Bool → Distro (Word n)) :
    PartialMomentProblem (Word n × Word n) where
  cells := (pairGrid n).cells
  distinct := (pairGrid n).distinct
  default := (fun _ => false,fun _ => false)
  nonempty := List.length_pos_of_mem (pairGrid_complete (fun _ => false,fun _ => false))
  intervals := eventMoment (badAgreement access) QProb.zero ::
    ([false,true].flatMap (fun s => (ExchangeableCountEntropy.binaryGrid n).cells.map (marginalMoment targets s)))

private theorem couplingProblem_exact (access : Fin n → Bool) (targets : Bool → Distro (Word n)) :
    (couplingProblem access targets).HasExactMoments := by
  intro moment listed
  rcases List.mem_cons.mp listed with rfl | marginal
  · exact SignedRatio.equiv_refl _
  · obtain ⟨s,_,rows⟩ := List.mem_flatMap.mp marginal
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp rows
    exact SignedRatio.equiv_refl _

private theorem coupling_fits {access : Fin n → Bool} {targets : Bool → Distro (Word n)}
    (coupling : InvariantCoupling access targets) :
    (couplingProblem access targets).Admissible coupling.law := by
  refine ⟨fun atom _ _ => pairGrid_complete atom.1,fun moment listed => ?_⟩
  rcases List.mem_cons.mp listed with rfl | marginal
  · apply (eventMoment_iff _ _ _).mpr
    exact QProb.equiv_trans (coupling.law.probVal_congr_positive _ (fun _ => false)
      (fun atom seen live => badAgreement_false access atom.1 (coupling.agreement atom seen live)))
      coupling.law.record.probVal_false
  · obtain ⟨s,_,rows⟩ := List.mem_flatMap.mp marginal
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp rows
    apply (eventMoment_iff _ _ _).mpr
    exact QProb.equiv_trans (QProb.equiv_symm (coupling.law.record.map_probVal (fun p => pick p s) (singletonEvent word)))
      (coupling.same s (singletonEvent word))

private def fromProblem {access : Fin n → Bool} {targets : Bool → Distro (Word n)}
    (candidate : (couplingProblem access targets).CompatibleLaw) : InvariantCoupling access targets where
  law := candidate.distro
  grid := pairGrid n
  support := candidate.support
  same s := by
    apply Distro.sameLaw_of_pmf
    intro word
    have arm : s ∈ [false,true] := by cases s <;> decide
    have listed : marginalMoment targets s word ∈ (couplingProblem access targets).intervals :=
      .tail _ (List.mem_flatMap.mpr ⟨s,arm,List.mem_map_of_mem (ExchangeableCountEntropy.binaryGrid_complete _ word)⟩)
    exact QProb.equiv_trans (candidate.distro.record.map_probVal (fun p => pick p s) (singletonEvent word))
      ((eventMoment_iff _ _ _).mp (candidate.moments _ listed))
  agreement := agreement_of_zero candidate.distro access
    ((eventMoment_iff _ _ _).mp (candidate.moments _ List.mem_cons_self))

/-- Given any feasible anchor, construct an actual minimum-entropy
coupling over all rational laws with those marginals and invariance.
The finite exact-moment search compares laws on the full pair alphabet. -/
def InvariantCoupling.minimum {access : Fin n → Bool} {targets : Bool → Distro (Word n)}
    (anchor : InvariantCoupling access targets) :
    {best : InvariantCoupling access targets // ∀ alternative : InvariantCoupling access targets,
      ExactLog.LE best.cost alternative.cost} := by
  let request := couplingProblem access targets
  let best := request.minimumEntropy (couplingProblem_exact access targets) (pairGrid n)
    pairGrid_complete anchor.law (coupling_fits anchor)
  refine ⟨fromProblem best.val,fun alternative => ?_⟩
  apply (ExactLog.le_congr (ExactLog.equiv_refl _) (alternative.law.entropy_complete_grid
    alternative.grid (pairGrid n) alternative.support pairGrid_complete)).mpr
  exact best.property alternative.law (coupling_fits alternative)

variable {access : Fin n → Bool} {targets : Bool → Distro (Word n)}

/-- The exact optimum at every supported readout of the common law. -/
def selectedFibreMinima (anchor : InvariantCoupling access targets) (b : Word n)
    (live : 0 < ((sharedReadLaw access targets).pmf b).num) :
    InvariantCoupling access (fibreTargets anchor b live) :=
  (anchor.conditionFibre anchor b live).minimum.val

/-- An attaining optimum for certain parity proposals decomposes into
the shared-readout entropy plus the average of these computed minimum
coupling costs. -/
def certainFibreOptimum (anchor : InvariantCoupling access targets) :=
  fibreFamilyCost anchor (selectedFibreMinima anchor)

theorem certainFibreOptimum_lower [DecidableEq Z] (model : Model Z n)
    (anchor : InvariantCoupling model.canRead targets) (fit : Fits model targets) :
    ExactLog.LE (certainFibreOptimum anchor) model.cost :=
  seed_cost_ge_fibre_minima model anchor (selectedFibreMinima anchor)
    (fun b live => (anchor.conditionFibre anchor b live).minimum.property) fit

theorem certainFibreOptimum_attained (anchor : InvariantCoupling access targets)
    (even : ∀ s, QProb.Equiv ((targets s).record.probVal Parity.odd) QProb.zero) :
    let witness := toModel (joinCouplings anchor (selectedFibreMinima anchor))
    Fits witness targets ∧ ExactLog.Equiv witness.cost (certainFibreOptimum anchor) :=
  seed_cost_fibre_witness anchor (selectedFibreMinima anchor) even

end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.CertainParity
