import Thesis.Probability.Distros.SharedSeedCorrectedProduct
import Thesis.Probability.Distros.SharedSeedFixedRateOdds

/-!
# Certifying exact-rate product witnesses

A distinguished seed runs a rational product; the deterministic labels
fill the deficits at each accepted word. The existing corrected-product
constructor chooses the literal ticket denominator. This interface checks
its acceptance rate and seed masses against a prescribed weight and a
uniform unconditional cell cap. It also exposes each nonnegative residual
needed for the entropy comparison.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct

local instance repairWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (center : Word n) (seen : center ∈ code.grid.cells)
variable (chance : Fin n → QProb) (bounded : ∀ i, QProb.LE (chance i) QProb.one)
variable (heavy cap : QProb)

private abbrev raw := Code.productProposal chance bounded

/-- The expected rational masses of the corrected witness. The header
records exact acceptance, the selected product's weight, and the total
contribution of each deterministic correction and the product. -/
structure RepairCertified (witness : Protocol (Word n) n) : Prop where
  fit : code.Feasible witness rate
  actual : QProb.Equiv (witness.proposal.probVal code.accept) rate
  mass : QProb.Equiv (witness.seed.pmf center) heavy
  residual : ∀ w ∈ code.grid.cells, w ≠ center →
    QProb.Equiv (QProb.add (witness.seed.pmf w)
      (QProb.mul heavy ((raw chance bounded).probVal (singletonEvent w)))) cap

private theorem productCount_monotone
    (live : 0 < heavy.num) (maximal : ∀ w ∈ code.grid.cells,
      QProb.LE (QProb.mul heavy ((raw chance bounded).probVal (singletonEvent w))) cap)
    (centerEq : QProb.Equiv (QProb.mul heavy ((raw chance bounded).probVal (singletonEvent center))) cap) :
    ∀ w ∈ code.grid.cells, Code.productCount chance bounded w ≤ Code.productCount chance bounded center := by
  intro w listed
  let R := raw chance bounded
  let x := Code.productCount chance bounded w
  let y := Code.productCount chance bounded center
  have cmp := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm centerEq) (maximal w listed)
  change (heavy.num*x)*(heavy.den*R.den) ≤ (heavy.num*y)*(heavy.den*R.den) at cmp
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right cmp (Nat.mul_pos heavy.den_pos R.den_pos)) live

/-- If the heavy component spends exactly one third on rejection and
its largest cell receives the desired cap, the residual ticket weights
fix the accepted law and preserve the declared heavy weight. -/
theorem corrected_at_fixed_rate
    (live : 0 < heavy.num) (capLive : 0 < cap.num)
    (maximal : ∀ w ∈ code.grid.cells,
      QProb.LE (QProb.mul heavy ((raw chance bounded).probVal (singletonEvent w))) cap)
    (centerEq : QProb.Equiv (QProb.mul heavy ((raw chance bounded).probVal (singletonEvent center))) cap)
    (totalCap : QProb.Equiv (QProb.scale code.grid.cells.length cap) rate)
    (rejected : QProb.Equiv (QProb.mul heavy ((raw chance bounded).probVal (complement code.accept)))
      ⟨1,3,by decide⟩) :
    RepairCertified code center chance bounded heavy cap (code.correctedProduct center chance bounded seen) := by
  let R := raw chance bounded
  let rawCount := Code.productCount chance bounded
  let rej := code.productRejected chance bounded
  let total := code.correctedDen center chance bounded
  let k := code.grid.cells.length
  let adjusted := code.correctedProduct center chance bounded seen
  let positive := adjusted.seed.record.den_pos
  have good := productCount_monotone code center chance bounded heavy cap live maximal centerEq
  have rawLive : 0 < rawCount center :=
    Nat.pos_of_ne_zero (fun zero => by
      have actual := (QProb.equiv_num_pos_iff centerEq).mpr capLive
      change 0 < heavy.num*rawCount center at actual
      rw [zero,Nat.mul_zero] at actual
      exact Nat.not_lt_zero _ actual)
  have size := code.correctedDen_closed center chance bounded good
  change total = k*rawCount center+rej at size
  have normalization : QProb.Equiv ⟨R.den,total,positive⟩ heavy := by
    have combined := QProb.add_congr (QProb.equiv_trans (QProb.scale_congr k centerEq) totalCap) rejected
    have normalized := QProb.equiv_trans combined (by decide : QProb.Equiv (QProb.add rate ⟨1,3,by decide⟩) QProb.one)
    have scaled := QProb.add_mk_same_den (heavy.den*R.den) (Nat.mul_pos heavy.den_pos R.den_pos)
      (k*(heavy.num*rawCount center)) (heavy.num*rej)
    have both := QProb.equiv_trans (QProb.equiv_symm scaled) normalized
    change (k*(heavy.num*rawCount center)+heavy.num*rej)*1 = 1*(heavy.den*R.den) at both
    change R.den*heavy.den = heavy.num*total
    rw [size,Nat.mul_add]
    rw [← Nat.mul_assoc k heavy.num,Nat.mul_comm k heavy.num,Nat.mul_assoc] at both
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm R.den heavy.den] using both.symm
  have contribution (w : Word n) :
      QProb.Equiv (⟨rawCount w,total,positive⟩ : QProb)
        (QProb.mul heavy (R.probVal (singletonEvent w))) := by
    change rawCount w*(heavy.den*R.den) = (heavy.num*rawCount w)*total
    change R.den*heavy.den = heavy.num*total at normalization
    calc
      _ = rawCount w*(R.den*heavy.den) := by ac_rfl
      _ = _ := by rw [normalization]; ac_rfl
  have capEq := QProb.equiv_trans (contribution center) centerEq
  have rateEq : QProb.Equiv (code.correctedRate center chance bounded) rate :=
    QProb.equiv_trans (QProb.scale_congr k capEq) totalCap
  have actual := QProb.equiv_trans (code.correctedProduct_rate center chance bounded seen good) rateEq
  have fit := code.correctedProduct_feasible center chance bounded seen good rawLive
  refine ⟨⟨fit.supported,Nat.le_of_eq actual.symm,fit.uniform⟩,actual,?_,?_⟩
  · have pmf := code.correctedProduct_seed_pmf center chance bounded seen center seen
    change adjusted.seed.pmf center = ⟨(if center = center then R.den else 0)+
      (rawCount center-rawCount center),total,positive⟩ at pmf
    rw [pmf,if_pos rfl,Nat.sub_self,Nat.add_zero]
    exact normalization
  · intro w listed different
    have pmf := code.correctedProduct_seed_pmf center chance bounded seen w listed
    change adjusted.seed.pmf w = ⟨(if w = center then R.den else 0)+
      (rawCount center-rawCount w),total,positive⟩ at pmf
    rw [pmf,if_neg different,Nat.zero_add]
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (contribution w))) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den total positive _ _) ?_
    rw [Nat.sub_add_cancel (good w listed)]
    exact capEq

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
