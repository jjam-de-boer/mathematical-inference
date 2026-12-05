import Thesis.Probability.Distros.RationalLinearOpenProjection
import Thesis.Probability.Distros.TwoCopyLinearRows

/-!
# Exact specialization of a rational linear formula

Substitute a fixed prefix, keeping strict boundaries strict. A solver
on the resulting formula returns the suffix alone, with no search over
encodings of the supplied prefix.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

def Inequality.fibre (row : Inequality (a + b)) (parameters : Fin a → SignedRatio) : Inequality b :=
  ⟨fun i => row.coefficients (i.natAdd a),
    sub row.bound (dot a (fun i => row.coefficients (i.castAdd b)) parameters)⟩

theorem Inequality.fibre_iff (row : Inequality (a + b))
    (parameters : Fin a → SignedRatio) (suffix : Fin b → SignedRatio) :
    (row.fibre parameters).Holds suffix ↔ row.Holds (Fin.addCases parameters suffix) := by
  have splitDot := dot_split a b row.coefficients (Fin.addCases parameters suffix)
  simp only [Fin.addCases_left, Fin.addCases_right] at splitDot
  exact (add_le_iff_le_sub _ _ _).symm.trans (le_congr splitDot (equiv_refl _)).symm

theorem Inequality.fibre_strict_iff (row : Inequality (a + b))
    (parameters : Fin a → SignedRatio) (suffix : Fin b → SignedRatio) :
    (row.fibre parameters).Strict suffix ↔ row.Strict (Fin.addCases parameters suffix) := by
  have splitDot := dot_split a b row.coefficients (Fin.addCases parameters suffix)
  simp only [Fin.addCases_left, Fin.addCases_right] at splitDot
  rw [Inequality.strict_iff, Inequality.strict_iff]
  apply not_congr
  exact (sub_le_iff_le_add _ _ _).trans (le_congr (equiv_refl _) (equiv_symm splitDot))

def LinearAtom.fibre (atom : LinearAtom (a + b)) (parameters : Fin a → SignedRatio) : LinearAtom b :=
  ⟨atom.row.fibre parameters, atom.strict⟩

theorem LinearAtom.fibre_iff (atom : LinearAtom (a + b))
    (parameters : Fin a → SignedRatio) (suffix : Fin b → SignedRatio) :
    (atom.fibre parameters).Holds suffix ↔ atom.Holds (Fin.addCases parameters suffix) := by
  unfold LinearAtom.Holds LinearAtom.fibre
  split
  · exact atom.row.fibre_strict_iff _ _
  · exact atom.row.fibre_iff _ _

def LinearRegion.fibre (region : LinearRegion (a + b)) (parameters : Fin a → SignedRatio) : LinearRegion b :=
  region.map (fun atom => atom.fibre parameters)

theorem LinearRegion.fibre_iff (region : LinearRegion (a + b))
    (parameters : Fin a → SignedRatio) (suffix : Fin b → SignedRatio) :
    (region.fibre parameters).Holds suffix ↔ region.Holds (Fin.addCases parameters suffix) := by
  constructor
  · intro holds atom listed
    exact (atom.fibre_iff _ _).mp (holds _ (List.mem_map_of_mem listed))
  · intro holds atom listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (source.fibre_iff _ _).mpr (holds _ member)

def LinearFormula.fibre (formula : LinearFormula (a + b)) (parameters : Fin a → SignedRatio) : LinearFormula b :=
  formula.map (fun region => region.fibre parameters)

theorem LinearFormula.fibre_iff (formula : LinearFormula (a + b))
    (parameters : Fin a → SignedRatio) (suffix : Fin b → SignedRatio) :
    (formula.fibre parameters).Holds suffix ↔ formula.Holds (Fin.addCases parameters suffix) := by
  constructor
  · rintro ⟨region, listed, valid⟩
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨source, member, (source.fibre_iff _ _).mp valid⟩
  · rintro ⟨region, listed, valid⟩
    exact ⟨region.fibre parameters, List.mem_map_of_mem listed, (region.fibre_iff _ _).mpr valid⟩

end Thesis.Probability.Distros.RationalLinear
