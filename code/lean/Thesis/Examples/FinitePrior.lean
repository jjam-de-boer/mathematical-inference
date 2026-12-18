import Thesis.CausalTransport.CatalogueDesign
import Thesis.Probability.Distros.EntropyUniform
import Thesis.Probability.Distros.Reweight
import Thesis.Probability.Distros.RelativeEntropyReferenceLift

/-!
# A quotient obstruction and a target-specific design example

Uniform mass on elementary descriptions changes under a many-to-one
forgetting map. In the trial example, the two models use the same fair
seed and disagree on whether a unit's outcome responds to treatment.
Fresh draws in each treatment arm cannot reveal the coupling between a
unit's two potential outcomes. The paired protocol explicitly reads both
entries of the same stable response table.
-/

namespace Thesis.Examples.FinitePrior
open Probability Probability.Distros
open Causality.CatalogueDesign

private def descriptions : EntropyGrid (Fin 3) :=
  ⟨[0, 1, 2], by decide⟩

private def meanings : EntropyGrid Bool :=
  ⟨[false, true], by decide⟩

private def forgetName (description : Fin 3) : Bool := description.val != 0

/-- Both laws are uniform at their own resolution. Duplicating the
description of one class gives that class two of the three fine tickets. -/
theorem uniform_merge_changes_law :
    ¬ ((descriptions.uniform (by decide)).map forgetName).SameLaw (meanings.uniform (by decide)) := by
  intro same
  have mismatch : ¬ QProb.Equiv (((descriptions.uniform (by decide)).map forgetName).pmf true)
      ((meanings.uniform (by decide)).pmf true) := by decide +kernel
  exact mismatch (same (FiniteProbRecord.singletonEvent true))

/-- Description one has three times the reference mass of description two.
The semantic class of both descriptions retains that 3:1 ratio in the lift. -/
private def weightedNames : Distro (Fin 3) :=
  ofWeightedAtoms [(0, 2), (1, 3), (2, 1)] (by decide)

private def refinement : ReferenceRefinement (Fin 3) Bool where
  source := descriptions
  target := meanings
  meaning := forgetName
  covers cell _ := by cases forgetName cell <;> decide
  reference := weightedNames
  supported atom listed _ := by
    change atom ∈ [(0, 2), (1, 3), (2, 1)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl <;> decide

private def fittedClass : Distro Bool := ofWeightedAtoms [(false, 1), (true, 3)] (by decide)

private def fitted : refinement.Coarse :=
  ⟨fittedClass, (fun atom _ _ => by cases atom.1 <;> decide), (fun value _ _ => by cases value <;> decide +kernel)⟩

theorem lifted_class_retains_reference_proportions :
    QProb.Equiv ((refinement.lift fitted).val.pmf 0) ⟨1, 4, by decide⟩ ∧
    QProb.Equiv ((refinement.lift fitted).val.pmf 1) ⟨9, 16, by decide⟩ ∧
    QProb.Equiv ((refinement.lift fitted).val.pmf 2) ⟨3, 16, by decide⟩ := by
  decide +kernel

private def pairs : EntropyGrid (Bool × Bool) :=
  ⟨[(false, false), (false, true), (true, false), (true, true)], by decide⟩

private def pairComplete (pair : Bool × Bool) : pair ∈ pairs.cells := by
  rcases pair with ⟨left, right⟩
  cases left <;> cases right <;> decide

private def fair : Distro Bool := meanings.uniform (by decide)

private def response (model : Fin 2) (seed : Bool) (treatment : Bool) : Bool :=
  if model == 1 && treatment then !seed else seed

/-- The assigned treatment is independently randomized. Every invocation
uses a new unit seed. The law records the treatment and the one outcome. -/
def fresh : Protocol 2 where
  Transcript := Bool × Bool
  decidableEq := inferInstance
  grid := pairs
  law model := (fair.product fair).map (fun (treatment, seed) => (treatment, response model seed treatment))
  covered _ atom _ _ := pairComplete atom.1

/-- The paired protocol assumes the same seed is retained and both hard
settings can be read on one unit without changing its response table. -/
def paired : Protocol 2 where
  Transcript := Bool × Bool
  decidableEq := inferInstance
  grid := pairs
  law model := fair.map (fun seed => (response model seed false, response model seed true))
  covered _ atom _ _ := pairComplete atom.1

private def changeRisk (model : Fin 2) : SignedRatio :=
  if model == 1 then SignedRatio.one else SignedRatio.zero

private def chosenSize {models : Nat} {relevant : Fin models → Bool} {target : Fin models → SignedRatio}
    {tests : List (Protocol models)} : Result relevant target tests → Option Nat
  | .obstructed _ => none
  | .design used _ _ => some used.length

theorem fresh_has_obstruction : chosenSize (check (fun _ => true) changeRisk [fresh]) = none := by
  decide +kernel

theorem one_permitted_paired_readout_suffices :
    chosenSize (check (fun _ => true) changeRisk [fresh, paired]) = some 1 := by
  decide +kernel

/-- The fresh experiment agrees at the level of complete transcript laws.
Repeating it on independent units retains equality by the product law. -/
theorem fresh_laws_agree : (fresh.law 0).SameLaw (fresh.law 1) :=
  (fresh.agrees_iff 0 1).mp (by decide +kernel)

/-- The displayed paired laws can also be distinguished by a single
transcript: their outcome pairs are equal or unequal, respectively. -/
theorem paired_changes_only_for_responsive :
    QProb.Equiv ((paired.law 0).record.probVal fun (left, right) => left != right) QProb.zero ∧
    QProb.Equiv ((paired.law 1).record.probVal fun (left, right) => left != right) QProb.one := by
  constructor <;> decide +kernel

end Thesis.Examples.FinitePrior
