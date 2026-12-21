import Thesis.Examples.FinitePrior
import Thesis.Causality.BinaryBowModel

/-!
Native finite SCMs for the fresh and paired catalogue. The common root
stores a fair treatment bit and a separate fair response seed. Its
mechanisms retain treatment under observation and obey a hard setting
under intervention. The paired transcript evaluates both settings at
the same latent assignment.
-/

namespace Thesis.Examples.FinitePrior

open Probability Probability.Distros Causality
open BinaryBow (signature x y root)

private def latentTickets : FiniteProbRecord signature.Assignment :=
  (ofWeightedAtoms
    ([(false, false), (false,true), (true,false), (true,true)].map fun (t, u) =>
      ((fun node => if node.val = 0 then t else u), 1)) (by decide) : Distro signature.Assignment).record

/-- Both models use the same common root law and the same treatment
mechanism. The second model complements only the treated response. -/
def nativePriorTrial (index : Fin 2) : ExactModel signature :=
  { BinaryBow.model latentTickets false with
    mechanism := fun child parents inputs =>
      let assignment := inputs root rfl
      if treatment : child.val = 0 then assignment x
      else
        let childY : child.val = 1 := by
          have bound : child.val < 2 := child.isLt
          omega
        if index == 1 && parents x (by simp [signature, x, childY]) then !(assignment y) else assignment y }

private def doTreatment (setting : Bool) : (node : Fin signature.count) → Option (signature.Value node) :=
  fun node => if node == x then some setting else none

private def nativeFresh (i : Fin 2) : Distro (Bool × Bool) :=
  ⟨(nativePriorTrial i).observationalDist.map (fun values => (values x, values y))⟩

private def nativePaired (i : Fin 2) : Distro (Bool × Bool) :=
  let model := nativePriorTrial i
  ⟨model.prior.map (fun unit => (model.evalUnder (doTreatment false) unit y, model.evalUnder (doTreatment true) unit y))⟩

private theorem fresh_equality : ∀ i (cell : Bool × Bool),
    QProb.Equiv ((nativeFresh i).pmf cell) (@Distro.pmf (Bool × Bool) inferInstance (fresh.law i) cell) := by
  intro i ⟨a,b⟩
  have variants : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases variants i with rfl | rfl <;> cases a <;> cases b <;> decide +kernel

private theorem paired_equality : ∀ i (cell : Bool × Bool),
    QProb.Equiv ((nativePaired i).pmf cell) (@Distro.pmf (Bool × Bool) inferInstance (paired.law i) cell) := by
  intro i ⟨a,b⟩
  have variants : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases variants i with rfl | rfl <;> cases a <;> cases b <;> decide +kernel

/-- The asserted likelihood is the actual full observation law on an
independent unit with randomized treatment. -/
theorem fresh_from_native_SCM (i : Fin 2) : (nativeFresh i).SameLaw (fresh.law i) := by
  apply Distro.sameLaw_of_pmf
  exact fresh_equality i

/-- The asserted paired likelihood reads the same native latent unit
twice. This operation is available only in the declared paired protocol. -/
theorem paired_from_native_SCM (i : Fin 2) : (nativePaired i).SameLaw (paired.law i) := by
  apply Distro.sameLaw_of_pmf
  exact paired_equality i

end Thesis.Examples.FinitePrior
