import Thesis.Probability.Distros.DeterministicLearnability

/-!
Learning the complete hypothesis distinguishes three models. Learning the
causal target distinguishes only two values, because two of the models
agree on it. The uniform prior over the full hypotheses fails to
maximize information gain about that target.
-/

namespace Thesis.Examples.LearnabilityPrior

open Probability Probability.Distros

private def fullStudy : DeterministicStudy (Fin 3) (Fin 3) where
  output := ⟨[0, 1, 2], by decide⟩
  nonempty := by decide
  readout := id
  covered := by
    change ∀ i : Fin 3, i ∈ ([0, 1, 2] : List (Fin 3))
    decide +kernel
  representative := id
  realizes _ _ := rfl

private def targetStudy : DeterministicStudy (Fin 3) Bool where
  output := ⟨[false, true], by decide⟩
  nonempty := by decide
  readout := fun i => i.val != 0
  covered i := by
    have every (b : Bool) : b ∈ [false, true] := by cases b <;> decide
    exact every (i.val != 0)
  representative := fun b => if b then 1 else 0
  realizes b _ := by cases b <;> decide

theorem full_reference_maximizes_full_readout (prior : Distro (Fin 3)) :
    ExactLog.LE (fullStudy.gain prior) (fullStudy.gain fullStudy.referencePrior) :=
  fullStudy.maximizes_gain prior

theorem full_reference_fails_target_uniformity :
    ¬ (fullStudy.referencePrior.map targetStudy.readout).SameLaw targetStudy.classReference := by
  intro agrees
  have mismatch : ¬ QProb.Equiv
      ((fullStudy.referencePrior.map targetStudy.readout).record.probVal id)
      (targetStudy.classReference.record.probVal id) := by
    decide +kernel
  exact mismatch (agrees id)

theorem full_reference_does_not_maximize_target :
    ¬ ∀ prior, ExactLog.LE (targetStudy.gain prior) (targetStudy.gain fullStudy.referencePrior) :=
  fun optimum => full_reference_fails_target_uniformity (targetStudy.maximizer_classes _ optimum)

end Thesis.Examples.LearnabilityPrior
