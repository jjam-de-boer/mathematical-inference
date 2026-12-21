import Thesis.Probability.Distros.SharedSeedDistanceBaseline
import Thesis.Probability.Distros.SharedSeedNonuniformWitness

/-!
# Exact one-flip reference cost at nearby acceptance rates

The off-centre masses have slopes equal to their target masses.
The centre mass is one minus acceptance times the complement of
the centre's target mass. Thus all coordinates contract acceptance
changes. The existing finite entropy continuity bound then
controls the unexpanded reference cost at the promised rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance referenceContinuityWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem add_reject_eq_otherMass (a q : QProb) (aUnit : QProb.LE a QProb.one) (qUnit : QProb.LE q QProb.one) :
    QProb.Equiv (QProb.add (QProb.mul a q) (otherMass a)) (otherMass (QProb.mul a (otherMass q))) := by
  let den := a.den*q.den
  let live := Nat.mul_pos a.den_pos q.den_pos
  let u := a.num*q.num
  let v := (a.den-a.num)*q.den
  let w := a.num*(q.den-q.num)
  have inflate : QProb.Equiv (otherMass a) ⟨v,den,live⟩ := by
    change (a.den-a.num)*(a.den*q.den) = ((a.den-a.num)*q.den)*a.den
    ac_rfl
  refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) inflate) ?_
  refine QProb.equiv_trans (QProb.add_mk_same_den den live u v) ?_
  have split : u+v+w = den := calc
    _ = a.num*(q.num+(q.den-q.num))+(a.den-a.num)*q.den := by
      simp only [u,v,w,Nat.mul_add]
      ac_rfl
    _ = _ := by
      rw [Nat.add_comm q.num (q.den-q.num),Nat.sub_add_cancel (num_le_den qUnit),
        Nat.add_comm (a.num*q.den),← Nat.add_mul,Nat.sub_add_cancel (num_le_den aUnit)]
  change (u+v)*den = (den-w)*den
  exact congrArg (·*den) (by omega)

/-- Two exact nonuniform reference costs are within the prescribed
entropy tolerance if their acceptance rates obey both rational
coordinate-precision tests. -/
theorem target_one_flip_cost_continuity {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells)) (center : Word n)
    (listed : center ∈ code.grid.cells) (centerLive : 0 < (target.pmf center).num) (pivot : Fin n)
    (a b tolerance : QProb) (aLive : 0 < a.num) (bLive : 0 < b.num)
    (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (toleranceLive : 0 < tolerance.num)
    (first : QProb.LE a (QProb.add b (code.grid.continuityThreshold tolerance)))
    (second : QProb.LE b (QProb.add a (code.grid.continuityThreshold tolerance))) :
    let A := code.nonuniformOneFlip center a aLive aUnit target targetSupport centerLive listed pivot
    let B := code.nonuniformOneFlip center b bLive bUnit target targetSupport centerLive listed pivot
    let error := ExactLog.ofSignedRatio tolerance.toSignedRatio
    ExactLog.LE A.cost (ExactLog.add B.cost error) ∧ ExactLog.LE B.cost (ExactLog.add A.cost error) := by
  intro A B error
  let t := code.grid.continuityThreshold tolerance
  have asupp : A.seed.AlmostSurely (fun w => w ∈ code.grid.cells) := A.support
  have bsupp : B.seed.AlmostSurely (fun w => w ∈ code.grid.cells) := B.support
  have each (w : Word n) :
      QProb.LE (A.seed.pmf w) (QProb.add (B.seed.pmf w) t) ∧
        QProb.LE (B.seed.pmf w) (QProb.add (A.seed.pmf w) t) := by
    have readA := code.nonuniformOneFlip_seed_pmf center a aLive aUnit target targetSupport centerLive listed pivot w
    have readB := code.nonuniformOneFlip_seed_pmf center b bLive bUnit target targetSupport centerLive listed pivot w
    have wUnit := target.record.probVal_le_one (singletonEvent w)
    have transport {x y : QProb} (Aform : QProb.Equiv (A.seed.pmf w) x) (Bform : QProb.Equiv (B.seed.pmf w) y)
        (bound : QProb.LE x (QProb.add y t) ∧ QProb.LE y (QProb.add x t)) :
        QProb.LE (A.seed.pmf w) (QProb.add (B.seed.pmf w) t) ∧
          QProb.LE (B.seed.pmf w) (QProb.add (A.seed.pmf w) t) :=
      ⟨QProb.le_congr (QProb.equiv_symm Aform) (QProb.add_congr (QProb.equiv_symm Bform) (QProb.equiv_refl _)) bound.1,
        QProb.le_congr (QProb.equiv_symm Bform) (QProb.add_congr (QProb.equiv_symm Aform) (QProb.equiv_refl _)) bound.2⟩
    by_cases same : w = center
    · rw [if_pos same] at readA readB
      let k := otherMass (target.pmf w)
      have unit := otherMass_bounded (target.pmf w)
      have productUnit (x : QProb) (xUnit : QProb.LE x QProb.one) : QProb.LE (QProb.mul x k) QProb.one :=
        QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul xUnit unit)
      exact transport (QProb.equiv_trans readA (add_reject_eq_otherMass a _ aUnit wUnit))
        (QProb.equiv_trans readB (add_reject_eq_otherMass b _ bUnit wUnit))
        ⟨Code.otherMass_le_add_of_reverse (productUnit a aUnit) (productUnit b bUnit) (Code.scale_subunit unit second),
          Code.otherMass_le_add_of_reverse (productUnit b bUnit) (productUnit a aUnit) (Code.scale_subunit unit first)⟩
    · rw [if_neg same] at readA readB
      exact transport (QProb.equiv_trans readA (QProb.add_zero _)) (QProb.equiv_trans readB (QProb.add_zero _))
        ⟨Code.scale_subunit wUnit first,Code.scale_subunit wUnit second⟩
  exact A.seed.entropy_uniform_continuity B.seed code.grid asupp bsupp tolerance toleranceLive
    (fun w _ => (each w).1) (fun w _ => (each w).2)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
