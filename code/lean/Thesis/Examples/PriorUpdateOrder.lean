import Thesis.Probability.Distros.RelativeEntropyReferenceLift
import Thesis.Probability.Distros.EntropyUniform

/-!
# A moment update and ordinary conditioning can disagree in order

Start with uniform tickets on three possibilities. The moment asks for
probability one half on the first possibility and the evidence excludes
the last. The moment-only refit uses the proved class reference lift.
The moment is applied to the current domain of the update, so both
orders are supported and the two answers can be computed exactly.
-/

namespace Thesis.Examples.PriorUpdateOrder

open Probability Probability.Distros
open FiniteProbRecord

private def three : EntropyGrid (Fin 3) := ⟨[0, 1, 2], by decide⟩
private def two : EntropyGrid Bool := ⟨[false, true], by decide⟩
private def base : Distro (Fin 3) := three.uniform (by decide)
private def classify (i : Fin 3) : Bool := i.val != 0
private def evidence : Event (Fin 3) := fun i => decide (i.val < 2)
private def query : Event (Fin 3) := singletonEvent 0

private def context (reference : Distro (Fin 3)) : ReferenceRefinement (Fin 3) Bool where
  source := three
  target := two
  meaning := classify
  covers i _ := by
    have every (b : Bool) : b ∈ two.cells := by cases b <;> decide
    exact every (classify i)
  reference := reference
  supported := by
    have every : ∀ i : Fin 3, i ∈ three.cells := by decide +kernel
    exact fun atom _ _ => every atom.1

private def halfMoment (reference : Distro (Fin 3))
    (available : ∀ b, 0 < ((reference.map classify).pmf b).num) : Distro (Fin 3) :=
  ((context reference).lift
    ⟨two.uniform (by decide), two.uniform_support (by decide), fun b _ _ => available b⟩).val

private def momentFirst : Distro (Fin 3) := halfMoment base (by decide +kernel)

private def evidenceFirst : Distro (Fin 3) := base.conditionOn evidence (by decide)

theorem moment_then_evidence :
    QProb.Equiv ((momentFirst.conditionOn evidence (by decide)).record.probVal query) ⟨2, 3, by decide⟩ := by
  decide +kernel

theorem evidence_then_moment :
    QProb.Equiv ((halfMoment evidenceFirst (by decide +kernel)).record.probVal query) ⟨1, 2, by decide⟩ := by
  decide +kernel

end Thesis.Examples.PriorUpdateOrder
