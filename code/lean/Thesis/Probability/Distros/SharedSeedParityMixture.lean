import Thesis.Probability.Distros.SharedSeedParityEntropy
import Thesis.Probability.Distros.SharedSeedParityFair

/-!
# A rational sampler at every parity acceptance rate above one half

A flagged seed selects either independent fair bits or a deterministic
accepted word. The flag is part of the seed and its entropy is charged.
The two branches are disjoint on the seed alphabet, but both contribute
exactly uniform selected laws. Neither requires positive branch weight.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def grid (n : Nat) : EntropyGrid (Option (Word (n+1))) :=
  ⟨none :: (code n).grid.cells.map some, List.nodup_cons.mpr ⟨(fun listed => by obtain ⟨_,_,absurd⟩ := List.mem_map.mp listed; cases absurd),
    ConstructivePermutation.nodup_map_of_injective_on _ _ (fun _ _ _ _ h => Option.some.inj h) (code n).grid.distinct⟩⟩

private def leftLaw (n : Nat) : Distro (Option (Word (n+1))) := (fair (n+1)).seed.map (fun _ => none)
private def rightLaw (n : Nat) : Distro (Option (Word (n+1))) := ((code n).grid.uniform (code n).positive).map some

private theorem leftSupport (n : Nat) : (leftLaw n).AlmostSurely (fun z => z ∈ (grid n).cells) := by
  intro atom seen _
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp seen
  exact List.mem_cons_self

private theorem rightSupport (n : Nat) : (rightLaw n).AlmostSurely (fun z => z ∈ (grid n).cells) := by
  intro atom seen live
  obtain ⟨tail,listed,rfl⟩ := List.mem_map.mp seen
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((code n).grid.uniform_support (code n).positive tail listed live))

/-- The extra seed label means “run the fair product”. Every other
label copies its associated even-parity word. -/
def mix (n l r : Nat) (positive : 0 < l+r) : Protocol (Option (Word (n+1))) (n+1) where
  seed := (leftLaw n).mixture (rightLaw n) l r positive
  grid := grid n
  support := (leftLaw n).mixture_support (rightLaw n) l r positive _ (leftSupport n) (rightSupport n)
  chance label i := match label with
    | none => half
    | some word => if word i then QProb.one else QProb.zero
  bounded := by
    intro label i
    cases label with
    | none => exact (by decide : QProb.LE half QProb.one)
    | some word => cases b : word i <;> simp only [b,Bool.false_eq_true,if_false,if_true] <;> decide

private theorem mix_proposal (n l r : Nat) (positive : 0 < l+r) (event : Event (Word (n+1))) :
    QProb.Equiv ((mix n l r positive).proposal.probVal event)
      (QProb.weightedPair l r positive ((fair (n+1)).proposal.probVal event) ((code n).certainWitness.proposal.probVal event)) := by
  let model := mix n l r positive
  let u := leftLaw n
  let v := rightLaw n
  let f := fun z => ((model.component z).probVal event).toSignedRatio
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  change SignedRatio.Equiv ((model.proposal.probVal event).toSignedRatio) _
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event _ _ _) ?_
  refine SignedRatio.equiv_trans (u.rationalExpectation_mixture_grid v (grid n) (leftSupport n) (rightSupport n) l r positive f) ?_
  have left : SignedRatio.Equiv (u.rationalExpectation f) (((fair (n+1)).proposal.probVal event).toSignedRatio) := by
    have mapped := (fair (n+1)).seed.rationalExpectation_map (fun _ => none) f
    change u.rationalExpectation f = _ at mapped
    rw [mapped]
    refine SignedRatio.equiv_trans ((fair (n+1)).seed.rationalExpectation_constant (f none)) ?_
    exact QProb.toSignedRatio_congr (QProb.equiv_symm (fair_proposal (n+1) event))
  have right : SignedRatio.Equiv (v.rationalExpectation f) (((code n).certainWitness.proposal.probVal event).toSignedRatio) := by
    let sorted := (code n).grid.uniform (code n).positive
    have mapped := sorted.rationalExpectation_map some f
    change v.rationalExpectation f = _ at mapped
    rw [mapped]
    exact SignedRatio.equiv_symm (RecordMixture.ofSelector_event _ _ _)
  refine SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.mul_congr (SignedRatio.equiv_refl _) left)
    (SignedRatio.mul_congr (SignedRatio.equiv_refl _) right)) ?_
  rw [← QProb.toSignedRatio_mul,← QProb.toSignedRatio_mul,← QProb.toSignedRatio_add]
  exact QProb.toSignedRatio_congr (QProb.equiv_symm (QProb.weightedPair_eq_sum _ _ _ _ _))

/-- Actual acceptance is `(l + 2r)/(2(l+r))` in the literal mixture.
The declared lower threshold can be any smaller positive rational. -/
def mixRate (l r : Nat) (positive : 0 < l+r) : QProb := ⟨l+2*r,2*(l+r),Nat.mul_pos (by decide) positive⟩

theorem mix_acceptance (n l r : Nat) (positive : 0 < l+r) :
    QProb.Equiv ((mix n l r positive).proposal.probVal (code n).accept) (mixRate l r positive) := by
  refine QProb.equiv_trans (mix_proposal n l r positive _) ?_
  refine QProb.equiv_trans (QProb.weightedPair_congr _ _ _ (fair_acceptance n) ((code n).certainWitness_acceptance)) ?_
  simp only [QProb.weightedPair,QProb.one,half,QProb.Equiv,mixRate,Nat.one_mul,Nat.mul_one]
  ac_rfl

/-- Every mixed sampler has the requested conditional uniform law.
The identity is proved at the actual acceptance probability. -/
theorem mix_fit (n l r : Nat) (positive : 0 < l+r) (a : QProb) (within : QProb.LE a (mixRate l r positive)) :
    (code n).Feasible (mix n l r positive) a := by
  let model := mix n l r positive
  have live : 0 < (mixRate l r positive).num := by
    change 0 < l+2*r
    omega
  have supported := (QProb.equiv_num_pos_iff (mix_acceptance n l r positive)).mpr live
  refine ⟨supported,QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (mix_acceptance n l r positive)) within,?_⟩
  apply ((code n).conditionOn_uniform model supported).mp
  intro word present
  let card := QProb.ofNat (code n).grid.cells.length
  let u := fun event => ((fair (n+1)).proposal.probVal event)
  let v := fun event => ((code n).certainWitness.proposal.probVal event)
  let site := singletonEvent word
  let ev := (code n).accept
  have left := ((code n).conditionOn_uniform (fair (n+1)) ((fair_fit n half (QProb.le_refl _)).supported)).mpr
    (fair_fit n half (QProb.le_refl _)).uniform word present
  have right := ((code n).conditionOn_uniform (code n).certainWitness ((code n).certainWitness_fit QProb.one (QProb.le_refl _)).supported).mpr
    ((code n).certainWitness_fit QProb.one (QProb.le_refl _)).uniform word present
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl card) (mix_proposal n l r positive site)) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (mix_proposal n l r positive ev))
  exact QProb.equiv_trans (QProb.weightedPair_mul_left _ _ _ _ _ _) (QProb.weightedPair_congr _ _ _ left right)


private theorem mul_zero (p : QProb) : QProb.Equiv (QProb.mul p QProb.zero) QProb.zero := by
  simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]

private theorem left_none (n : Nat) : QProb.Equiv ((leftLaw n).pmf none) QProb.one := by
  refine QProb.equiv_trans ((fair (n+1)).seed.record.map_probVal (fun _ => none) (singletonEvent none)) ?_
  exact (fair (n+1)).seed.record.normalization

private theorem left_some (n : Nat) (w : Word (n+1)) : QProb.Equiv ((leftLaw n).pmf (some w)) QProb.zero := by
  refine QProb.equiv_trans ((fair (n+1)).seed.record.map_probVal (fun _ => none) (singletonEvent (some w))) ?_
  exact (fair (n+1)).seed.record.probVal_false

private theorem right_none (n : Nat) : QProb.Equiv ((rightLaw n).pmf none) QProb.zero := by
  let ν := (code n).grid.uniform (code n).positive
  refine QProb.equiv_trans (ν.record.map_probVal some (singletonEvent none)) ?_
  refine QProb.equiv_trans (ν.record.probVal_congr _ bottomEvent (fun w => ?_)) ν.record.probVal_false
  change decide (some w = (none : Option (Word (n+1)))) = false
  exact decide_eq_false (by intro h; cases h)

private theorem right_some (n : Nat) (w : Word (n+1)) :
    QProb.Equiv ((rightLaw n).pmf (some w)) (((code n).grid.uniform (code n).positive).pmf w) := by
  let ν := (code n).grid.uniform (code n).positive
  refine QProb.equiv_trans (ν.record.map_probVal some (singletonEvent (some w))) ?_
  apply ν.record.probVal_congr
  intro v
  apply Bool.eq_iff_iff.mpr
  simp only [singletonEvent,decide_eq_true_eq,Option.some.injEq]

private theorem tail_once (n : Nat) : ExactLog.Equiv (code n).logSize
    (ExactLog.scaleNat n (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))) := by
  rw [← ExactLog.log_pow]
  unfold Code.logSize
  apply (ExactLog.log_equiv_log_iff _ _).mpr
  change (code n).grid.cells.length * 1^n = 2^n*1
  rw [code_size,Nat.one_pow]

/-- The branch label contributes binary entropy and the accepting branch
adds the uniform-code entropy weighted by its seed mass. Both endpoints
of the branch-weight interval use the exact zero-weight convention. -/
theorem mix_cost (n l r : Nat) (positive : 0 < l+r) :
    let weight : QProb := ⟨r,l+r,positive⟩
    ExactLog.Equiv (mix n l r positive).cost
      (ExactLog.add (binaryEntropy weight)
        (ExactLog.scaleRatio weight (ExactLog.scaleNat n (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))))) := by
  let model := mix n l r positive
  let u := leftLaw n
  let v := rightLaw n
  let W : QProb := ⟨r,l+r,positive⟩
  let L : QProb := ⟨l,l+r,positive⟩
  let ν := (code n).grid.uniform (code n).positive
  have noneMass : QProb.Equiv (model.seed.pmf none) L := by
    refine QProb.equiv_trans (u.mixture_pmf v l r positive none) ?_
    refine QProb.equiv_trans (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl L) (left_none n))
      (QProb.mul_congr (QProb.equiv_refl W) (right_none n))) ?_
    exact QProb.equiv_trans (QProb.add_congr (QProb.mul_one L) (mul_zero W)) (QProb.add_zero _)
  have tailMass (w : Word (n+1)) : QProb.Equiv (model.seed.pmf (some w)) (QProb.mul W (ν.pmf w)) := by
    refine QProb.equiv_trans (u.mixture_pmf v l r positive (some w)) ?_
    refine QProb.equiv_trans (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl L) (left_some n w))
      (QProb.mul_congr (QProb.equiv_refl W) (right_some n w))) ?_
    exact QProb.equiv_trans (QProb.add_congr (mul_zero L) (QProb.equiv_refl _)) (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))
  let masses := (code n).grid.cells.map ν.pmf
  have scaled := entropySum_scale_normalized W masses (ν.pmf_grid_normalization (code n).grid ((code n).grid.uniform_support _))
  have compare := entropySum_map_congr (code n).grid.cells (fun word => model.seed.pmf (some word))
    (fun word => QProb.mul W (ν.pmf word)) (fun w _ => tailMass w)
  simp only [masses,List.map_map,Function.comp_def] at scaled
  have tailLog : ExactLog.Equiv (entropySum masses) (ExactLog.scaleNat n (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))) :=
    ExactLog.equiv_trans (by simpa only [masses,entropySum,Distro.entropy,List.map_map,Function.comp_def] using
      (code n).grid.uniform_entropy (code n).positive) (tail_once n)
  have left : L = otherMass W := by
    change (⟨l,l+r,positive⟩ : QProb) = ⟨l+r-r,l+r,positive⟩
    rw [Nat.add_sub_cancel]
  have all := ExactLog.add_congr (entropyTerm_congr noneMass)
    (ExactLog.equiv_trans compare (ExactLog.equiv_trans scaled (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.scaleRatio_value_congr W tailLog))))
  rw [left] at all
  refine ExactLog.equiv_trans ?_ (ExactLog.equiv_trans all ?_)
  · simp only [mix,Protocol.cost,grid,Distro.entropy,entropySum,List.map_cons,List.map_map,ExactLog.listSum,model]
    exact ExactLog.equiv_refl _
  · rw [← ExactLog.add_assoc]
    exact ExactLog.add_congr (ExactLog.add_comm _ _) (ExactLog.equiv_refl _)


/-- At threshold `a ≥ 1/2` use the deterministic branch with
probability `2*a-1`. The constructed proposal accepts with exactly
probability `a` and has the displayed unconditional entropy. -/
theorem frontier_upper (n : Nat) (a : QProb) (above : QProb.LE half a) (below : QProb.LE a QProb.one) :
    ∃ model : Protocol (Option (Word (n+1))) (n+1), (code n).Feasible model a ∧
      QProb.Equiv (model.proposal.probVal (code n).accept) a ∧
      ExactLog.Equiv model.cost
        (ExactLog.add (binaryEntropy (excess a)) (ExactLog.scaleRatio (excess a)
          (ExactLog.scaleNat n (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))))) := by
  let r := 2*a.num-a.den
  let l := a.den-r
  have within : a.num ≤ a.den := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using below
  have positiveBranch : a.den ≤ 2*a.num := by simpa only [QProb.LE,half,Nat.one_mul,Nat.mul_one,Nat.mul_comm] using above
  have rLe : r ≤ a.den := by unfold r; omega
  have exactTotal : l+r = a.den := Nat.sub_add_cancel rLe
  have pos : 0 < l+r := exactTotal.symm ▸ a.den_pos
  have actual : QProb.Equiv (mixRate l r pos) a := by
    change (l+2*r)*a.den = a.num*(2*(l+r))
    have numerator : l+2*r = 2*a.num := by unfold l r; omega
    rw [numerator,exactTotal]
    ac_rfl
  let weight : QProb := ⟨r,l+r,pos⟩
  have same : QProb.Equiv weight (excess a) := by change r*a.den = r*(l+r); rw [exactTotal]
  have good : QProb.LE weight QProb.one := by
    change r*1 ≤ 1*(l+r)
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_add_left r l
  have okay : QProb.LE (excess a) QProb.one := QProb.le_congr same (QProb.equiv_refl _) good
  have compare := ExactLog.add_congr (binaryEntropy_congr weight (excess a) good okay same)
    (ExactLog.scaleRatio_weight_congr same (ExactLog.scaleNat n (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))))
  exact ⟨mix n l r pos,mix_fit n l r pos a (Nat.le_of_eq actual.symm),
    QProb.equiv_trans (mix_acceptance n l r pos) actual,ExactLog.equiv_trans (mix_cost n l r pos) compare⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
