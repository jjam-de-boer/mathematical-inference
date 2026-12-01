import Thesis.Probability.FiniteRationalMoment
import Thesis.Probability.SignedRatioAlgebra

namespace Thesis.Probability.FiniteProbRecord

open SignedRatio

/-!
# Iterated rational means of finite product records

A signed readout of a pair may depend jointly on both coordinates.
Integrating over an actual Cartesian product of finite records agrees
with first averaging over the right record for each left label, then
averaging those coefficients over the left record. Repeated labels and
zero weights contribute exactly as stored. The proof uses normalized
atom weights and division only by the two positive record denominators.
-/

private def atomProbability (record : FiniteProbRecord A) (weight : Nat) : SignedRatio :=
  ⟨(weight : Int), record.den, record.den_pos⟩

private theorem rationalMean_atomProbabilities (record : FiniteProbRecord A) (response : A → SignedRatio) :
    Equiv (record.rationalMean response)
      (listSum (record.atoms.map fun atom => mul (atomProbability record atom.2) (response atom.1))) := by
  let scale : SignedRatio := ⟨1, record.den, record.den_pos⟩
  let weighted := fun atom : A × Nat => scaleNat atom.2 (response atom.1)
  have distributed :
      Equiv (mul scale (listSum (record.atoms.map weighted)))
        (listSum (record.atoms.map fun atom => mul scale (weighted atom))) := by
    simpa only [List.map_map, Function.comp_def] using (mul_listSum scale (record.atoms.map weighted))
  have asProduct : Equiv (record.rationalMean response) (mul scale (listSum (record.atoms.map weighted))) := by
    simp only [rationalMean, rationalAtomSum, divideNat, Equiv, scale, weighted, mul, Int.one_mul, Int.natCast_mul]
    ac_rfl
  refine equiv_trans asProduct (equiv_trans distributed (listSum_map_congr _ _ _ ?_))
  intro atom
  simp only [Equiv, mul, atomProbability, scale, weighted, scaleNat, Int.one_mul]

theorem rationalMean_product_iterated (left : FiniteProbRecord A) (right : FiniteProbRecord B)
    (response : A × B → SignedRatio) :
    Equiv ((left.product right).rationalMean response)
      (left.rationalMean (fun a => right.rationalMean (fun b => response (a, b)))) := by
  refine equiv_trans (rationalMean_atomProbabilities _ _) ?_
  refine equiv_trans ?_ (equiv_symm (rationalMean_atomProbabilities _ _))
  change Equiv (listSum ((weightedCartesian left.atoms right.atoms).map
      fun atom => mul (atomProbability (left.product right) atom.2) (response atom.1))) _
  rw [weightedCartesian, List.map_flatMap]
  refine equiv_trans (listSum_flatMap _ _) (listSum_map_congr _ _ _ ?_)
  intro leftAtom
  let weight := atomProbability left leftAtom.2
  let terms := fun rightAtom : B × Nat => mul (atomProbability right rightAtom.2) (response (leftAtom.1, rightAtom.1))
  have termEquiv : ∀ rightAtom : B × Nat,
      Equiv (mul (atomProbability (left.product right) (leftAtom.2 * rightAtom.2))
        (response (leftAtom.1, rightAtom.1))) (mul weight (terms rightAtom)) := by
    intro rightAtom
    have mass : Equiv (atomProbability (left.product right) (leftAtom.2 * rightAtom.2))
        (mul weight (atomProbability right rightAtom.2)) := by
      simp only [atomProbability, weight, Equiv, FiniteProbRecord.product, mul, Int.natCast_mul]
    exact equiv_trans (mul_congr mass (equiv_refl _)) (mul_assoc _ _ _)
  simp only [List.map_map, Function.comp_def]
  refine equiv_trans (listSum_map_congr _ _ _ termEquiv) ?_
  have distributed : Equiv (mul weight (listSum (right.atoms.map terms)))
      (listSum (right.atoms.map fun atom => mul weight (terms atom))) := by
    simpa only [List.map_map, Function.comp_def] using (mul_listSum weight (right.atoms.map terms))
  exact equiv_trans (equiv_symm distributed)
    (mul_congr (equiv_refl _) (equiv_symm (rationalMean_atomProbabilities right _)))

end Thesis.Probability.FiniteProbRecord
