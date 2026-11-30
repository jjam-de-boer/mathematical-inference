import Thesis.Causality.FiniteSymmetryAverage
import Thesis.Probability.ExactLogConvex

/-!
# Shannon entropy and the invariant part of a law

An invariant reference has an invariant negative log score on its
positive support. Absolute continuity certifies that every occupied
orbit lies in that support. Averaging leaves the score expectation
unchanged, including for a reference that puts mass on additional
orbits. Taking the reference to be the average itself gives the exact
entropy gain. For a general invariant reference it gives the KL
decomposition and uniqueness of the minimizer in the reference slot.

All identities are in bits, using exact logs of rational masses. A law's
atom presentation does not enter the mathematical claims.
-/

namespace Thesis.Causality.FiniteSymmetry.Action

open Probability Probability.Distros ExactLog

variable {G : Group} {A : Type u} [DecidableEq A]

/-- The identity action carries each original positive state into the
support of the average. -/
theorem absoluteContinuous_average (action : Action G A) (law : Distro A) (grid : EntropyGrid A) :
    law.GridAbsolutelyContinuous (action.average law) grid := by
  intro value _ positive
  apply (action.average_pmf_pos_iff law value).mpr
  have identity : action.act (G.inv G.one) value = value := by
    simpa only [action.one_act] using action.inv_act G.one value
  exact ⟨G.one, by rwa [identity]⟩

/-- An invariant reference that dominates the original law still dominates
the average, since its positive support is a union of orbits. -/
theorem average_absoluteContinuous (action : Action G A) {law reference : Distro A} {grid : EntropyGrid A}
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (invariant : action.Invariant reference) (dominated : law.GridAbsolutelyContinuous reference grid) :
    (action.average law).GridAbsolutelyContinuous reference grid := by
  intro value listed positive
  obtain ⟨g, original⟩ := (action.average_pmf_pos_iff law value).mp positive
  have movedInGrid := stable (G.inv g) value listed
  have referencePositive := dominated _ movedInGrid original
  exact (QProb.equiv_num_pos_iff (action.invariant_pmf invariant (G.inv g) value)).mp referencePositive

private theorem average_referenceScore (action : Action G A) (law reference : Distro A) (grid : EntropyGrid A)
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (invariant : action.Invariant reference) :
    Equiv ((action.average law).gridLogExpectation grid (referenceLogScore ∘ reference.pmf))
      (law.gridLogExpectation grid (referenceLogScore ∘ reference.pmf)) :=
  action.average_logExpectation law grid stable _ (fun g value =>
    referenceLogScore_congr (action.invariant_pmf invariant g value))

/-- The exact gain in Shannon entropy is the KL divergence of the original
law from its average. No full-support hypothesis on the original law or
the averaged law is required. -/
theorem entropy_gain (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) :
    Equiv (sub ((action.average law).entropy grid (action.average_support law grid support stable))
      (law.entropy grid support))
      (law.relativeEntropyOnSupport (action.average law) grid support (action.average_support law grid support stable)
        (action.absoluteContinuous_average law grid)) := by
  let averaged := action.average law
  have averagedSupport : averaged.AlmostSurely (fun value => value ∈ grid.cells) :=
    action.average_support law grid support stable
  have self := averaged.relativeEntropyOnSupport_score_sub averaged grid averagedSupport averagedSupport
    (Distro.GridAbsolutelyContinuous.refl averaged grid)
  have selfZero := (averaged.relativeEntropyOnSupport_zero_iff averaged grid averagedSupport averagedSupport
    (Distro.GridAbsolutelyContinuous.refl averaged grid)).mpr (Distro.SameLaw.refl averaged)
  have scoreSelf := (sub_equiv_zero_iff _ _).mp (equiv_trans (equiv_symm self) selfZero)
  have scoreSame := action.average_referenceScore law averaged grid stable (action.average_invariant law)
  have scoreEntropy := equiv_trans (equiv_symm scoreSame) scoreSelf
  apply equiv_symm
  refine equiv_trans (law.relativeEntropyOnSupport_score_sub averaged grid support averagedSupport
    (action.absoluteContinuous_average law grid)) ?_
  exact add_congr scoreEntropy (equiv_refl _)

theorem entropy_le_average (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) :
    LE (law.entropy grid support) ((action.average law).entropy grid (action.average_support law grid support stable)) := by
  apply (zero_le_sub_iff _ _).mp
  exact (le_congr (equiv_refl _) (action.entropy_gain law grid support stable)).mpr
    (law.relativeEntropyOnSupport_nonnegative _ grid support _ (action.absoluteContinuous_average law grid))

/-- Equality of the original and averaged entropy characterizes exact
invariance, including zero-mass orbits. -/
theorem entropy_average_eq_iff (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) :
    Equiv ((action.average law).entropy grid (action.average_support law grid support stable))
      (law.entropy grid support) ↔ action.Invariant law := by
  rw [← sub_equiv_zero_iff, ← action.average_sameLaw_iff law]
  have criterion := law.relativeEntropyOnSupport_zero_iff (action.average law) grid support
    (action.average_support law grid support stable) (action.absoluteContinuous_average law grid)
  exact ⟨fun equal => (criterion.mp (equiv_trans (equiv_symm (action.entropy_gain law grid support stable)) equal)).symm,
    fun same => equiv_trans (action.entropy_gain law grid support stable) (criterion.mpr same.symm)⟩

private theorem add_entropy_differences (before after score : ExactLog) :
    Equiv (add (sub after before) (sub score after)) (sub score before) := by
  unfold sub
  refine equiv_trans (add_congr (equiv_refl _) (add_comm score (neg after))) ?_
  refine equiv_trans (add_four after (neg before) (neg after) score) ?_
  refine equiv_trans (add_congr (add_neg after) (equiv_refl _)) ?_
  rw [zero_add]
  exact add_comm _ _

/-- For an invariant reference, the cost of changing that reference splits
exactly into the entropy gained by symmetrization and the remaining KL
from the symmetric law. Extra reference mass on unoccupied orbits is
retained by the finite relative entropy on both sides. -/
theorem relativeEntropy_decompose (action : Action G A) (law reference : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (invariant : action.Invariant reference) (dominated : law.GridAbsolutelyContinuous reference grid) :
    Equiv (law.relativeEntropyOnSupport reference grid support referenceSupport dominated)
      (add (law.relativeEntropyOnSupport (action.average law) grid support (action.average_support law grid support stable)
        (action.absoluteContinuous_average law grid))
       ((action.average law).relativeEntropyOnSupport reference grid (action.average_support law grid support stable)
         referenceSupport (action.average_absoluteContinuous stable invariant dominated))) := by
  have first := law.relativeEntropyOnSupport_score_sub reference grid support referenceSupport dominated
  have second := (action.average law).relativeEntropyOnSupport_score_sub reference grid
    (action.average_support law grid support stable) referenceSupport
    (action.average_absoluteContinuous stable invariant dominated)
  apply equiv_symm
  refine equiv_trans (add_congr (equiv_symm (action.entropy_gain law grid support stable)) second) ?_
  refine equiv_trans (add_entropy_differences _ _ _) ?_
  exact equiv_trans (add_congr (action.average_referenceScore law reference grid stable invariant) (equiv_refl _))
    (equiv_symm first)

/-- Among invariant references of finite KL, the average is optimal.
Equality in this bound holds exactly for the averaged law up to event-law
equality. The checked support-mismatch case has infinite KL. -/
theorem relativeEntropy_invariant_minimum (action : Action G A) (law reference : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (invariant : action.Invariant reference) (dominated : law.GridAbsolutelyContinuous reference grid) :
    let best := law.relativeEntropyOnSupport (action.average law) grid support
      (action.average_support law grid support stable) (action.absoluteContinuous_average law grid)
    let compared := law.relativeEntropyOnSupport reference grid support referenceSupport dominated
    LE best compared ∧ (Equiv compared best ↔ (action.average law).SameLaw reference) := by
  dsimp only
  let best := law.relativeEntropyOnSupport (action.average law) grid support
    (action.average_support law grid support stable) (action.absoluteContinuous_average law grid)
  have split := action.relativeEntropy_decompose law reference grid support referenceSupport stable invariant dominated
  have nonnegative := (action.average law).relativeEntropyOnSupport_nonnegative reference grid
    (action.average_support law grid support stable) referenceSupport
    (action.average_absoluteContinuous stable invariant dominated)
  have zeroExactly := (action.average law).relativeEntropyOnSupport_zero_iff reference grid
    (action.average_support law grid support stable) referenceSupport
    (action.average_absoluteContinuous stable invariant dominated)
  constructor
  · have compared := (add_le_add_left_iff _ _ best).mpr nonnegative
    rw [add_zero] at compared
    exact (le_congr (equiv_refl _) split).mpr compared
  · constructor
    · intro equal
      exact zeroExactly.mp (equiv_trans (equiv_symm (sub_eq_of_add split)) ((sub_equiv_zero_iff _ _).mpr equal))
    · intro same
      have collapsed := add_congr (equiv_refl best) (zeroExactly.mpr same)
      rw [add_zero] at collapsed
      exact equiv_trans split collapsed

end Thesis.Causality.FiniteSymmetry.Action
