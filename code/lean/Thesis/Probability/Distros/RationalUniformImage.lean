import Thesis.Probability.Distros.RationalLinearImage
import Thesis.Probability.Distros.RationalFibreUpper

/-!
# Uniform containment of the old block in a parametric image

For each projected inequality, optimize its old block over the original
class. The attained maximum gives the exact remaining inequality in
the macro coordinates. Feasibility of the old class is a premise here.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

inductive MaximumDot (rows : List (Inequality n)) (coefficients : Fin n → Int) where
  | attained (maximum : SignedRatio) (point : Fin n → SignedRatio) (fits : Satisfies rows point)
      (equal : Equiv (dot n coefficients point) maximum)
      (bound : ∀ other, Satisfies rows other → LE (dot n coefficients other) maximum)
  | unbounded (beyond : ∀ threshold, {point : Fin n → SignedRatio //
      Satisfies rows point ∧ ¬ LE (dot n coefficients point) threshold})

def maximizeDot (rows : List (Inequality n)) (coefficients : Fin n → Int)
    (seed : Fin n → SignedRatio) (fits : Satisfies rows seed) : MaximumDot rows coefficients := by
  let summary := imageRows rows (fun _ : Fin 1 => coefficients)
  have project (point : Fin n → SignedRatio) (valid : Satisfies rows point) :
      Satisfies summary (oneValues (dot n coefficients point)) := by
    apply imageRows_sound rows (fun _ : Fin 1 => coefficients) _ point valid
    intro i
    have same : i = 0 := Fin.ext (by have bound := i.isLt; omega)
    rw [same, oneValues_zero]
    exact equiv_refl _
  have attain (value : SignedRatio) (valid : Satisfies summary (oneValues value)) :
      {point : Fin n → SignedRatio // Satisfies rows point ∧ Equiv (dot n coefficients point) value} := by
    let lifted := liftImage rows (fun _ : Fin 1 => coefficients) (oneValues value) valid
    refine ⟨lifted.val, lifted.property.1, ?_⟩
    have equality := equiv_symm (lifted.property.2 0)
    rwa [oneValues_zero] at equality
  match fibreUpper summary (fun i => Fin.elim0 i) (dot n coefficients seed) (project seed fits) with
  | .attained bound valid below _ =>
    let point := attain bound valid
    exact .attained bound point.val point.property.1 point.property.2 (fun other otherFits =>
      below _ (project other otherFits))
  | .unbounded beyond =>
    apply MaximumDot.unbounded
    intro threshold
    let candidate := beyond threshold
    let point := attain candidate.val candidate.property.1
    exact ⟨point.val, point.property.1, fun le =>
      candidate.property.2 ((le_congr point.property.2 (equiv_refl _)).mp le)⟩

def Inequality.originalCoefficients (row : Inequality (old + coarse)) : Fin old → Int :=
  fun i => row.coefficients (i.castAdd coarse)

def Inequality.macroGuard (row : Inequality (old + coarse)) (maximum : SignedRatio) : Inequality coarse :=
  ⟨fun i => row.coefficients (i.natAdd old), sub row.bound maximum⟩

private theorem blockValue (row : Inequality (old + coarse)) (p : Fin old → SignedRatio)
    (m : Fin coarse → SignedRatio) :
    Equiv (dot _ row.coefficients (Fin.addCases p m))
      (add (dot coarse (fun i => row.coefficients (i.natAdd old)) m) (dot old row.originalCoefficients p)) := by
  simpa only [Fin.addCases_left, Fin.addCases_right, Inequality.originalCoefficients] using
    (dot_split old coarse row.coefficients (Fin.addCases p m))

private theorem macroGuard_iff (baseline : List (Inequality old)) (row : Inequality (old + coarse))
    (maximum : SignedRatio) (witness : Fin old → SignedRatio) (fits : Satisfies baseline witness)
    (attains : Equiv (dot old row.originalCoefficients witness) maximum)
    (bound : ∀ p, Satisfies baseline p → LE (dot old row.originalCoefficients p) maximum)
    (m : Fin coarse → SignedRatio) :
    (row.macroGuard maximum).Holds m ↔
      ∀ p, Satisfies baseline p → row.Holds (Fin.addCases p m) := by
  constructor
  · intro guard p valid
    apply (le_congr (blockValue row p m) (equiv_refl _)).mpr
    apply le_trans (add_le_add (le_refl _) (bound p valid))
    exact (add_le_iff_le_sub _ _ _).mpr guard
  · intro universal
    apply (add_le_iff_le_sub _ _ _).mp
    exact (le_congr (equiv_trans (blockValue row witness m) (add_congr (equiv_refl _) attains))
      (equiv_refl _)).mp (universal witness fits)

inductive UniformImage (baseline : List (Inequality old)) (image : List (Inequality (old + coarse))) where
  | impossible (refutes : ∀ m : Fin coarse → SignedRatio,
      ¬ ∀ p, Satisfies baseline p → Satisfies image (Fin.addCases p m))
  | rows (constraints : List (Inequality coarse)) (exact : ∀ m,
      Satisfies constraints m ↔ ∀ p, Satisfies baseline p → Satisfies image (Fin.addCases p m))

/-- Eliminate a universal old-law block by exact maximization for every
projected row. No single original law is privileged by the computation. -/
def uniformImage (baseline : List (Inequality old)) (seed : Fin old → SignedRatio)
    (seedFits : Satisfies baseline seed) :
    (image : List (Inequality (old + coarse))) → UniformImage baseline image
  | [] => .rows [] (fun _ =>
      ⟨fun _ _ _ _ listed => False.elim (List.not_mem_nil listed),
        fun _ _ listed => False.elim (List.not_mem_nil listed)⟩)
  | row :: rest =>
    match maximizeDot baseline row.originalCoefficients seed seedFits with
    | .unbounded beyond => .impossible (fun m universal => by
        let point := beyond (sub row.bound (dot coarse (fun i => row.coefficients (i.natAdd old)) m))
        apply point.property.2
        apply (add_le_iff_le_sub _ _ _).mp
        exact (le_congr (equiv_trans (blockValue row point.val m) (add_comm _ _)) (equiv_refl _)).mp
          (universal point.val point.property.1 row (List.mem_cons_self ..)))
    | .attained maximum point fits equality bound =>
      match uniformImage baseline seed seedFits rest with
      | .impossible refutes =>
        .impossible (fun m universal => refutes m (fun p valid row listed =>
          universal p valid row (List.mem_cons_of_mem _ listed)))
      | .rows later exactLater =>
        .rows (row.macroGuard maximum :: later) (fun m => by
          have head := macroGuard_iff baseline row maximum point fits equality bound m
          constructor
          · intro holds p valid test member
            rcases List.mem_cons.mp member with rfl | inTail
            · exact head.mp (holds _ (List.mem_cons_self ..)) p valid
            · exact (exactLater m).mp (fun guard inLater => holds guard (List.mem_cons_of_mem _ inLater))
                p valid test inTail
          · intro all test member
            rcases List.mem_cons.mp member with rfl | inTail
            · exact head.mpr (fun p valid => all p valid _ (List.mem_cons_self ..))
            · exact (exactLater m).mpr (fun p valid row inner =>
                all p valid row (List.mem_cons_of_mem _ inner)) test inTail)

end Thesis.Probability.Distros.RationalLinear
