import Thesis.Probability.Distros.SharedSeedCodeOneFlip

/-!
## A nonuniform target law

The acceptance constraint here uses the actual conditional law. The
witness keeps every positive accepted cell in exactly the stipulated
proportions. It sends all rejection to the one private flip at a chosen
positive cell and charges the full seed entropy before selection.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance nonuniformWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (favoured : Word n)
    (rate : QProb) (positive : 0 < rate.num) (bounded : QProb.LE rate QProb.one)

variable (target : Distro (Word n)) (targetSupport : target.AlmostSurely (fun z => z ∈ code.grid.cells))

/-- Feasibility for a declared target law on the actual conditioned
proposal. Null acceptance cannot satisfy this interface. -/
structure TargetFeasible {Seed : Type u} [DecidableEq Seed]
    (model : Protocol Seed n) (target : Distro (Word n)) (threshold : QProb) : Prop where
  supported : model.proposal.EventPositive code.accept
  rate : QProb.LE threshold (model.proposal.probVal code.accept)
  same : (⟨model.proposal.conditionOn code.accept supported⟩ : Distro (Word n)).SameLaw target

private def deposit : Nat := (rate.den-rate.num)*target.record.den
private def retainedCount (z : Word n) : Nat := rate.num*(target.pmf z).num

private def nonuniformSeed : Distro (Word n) :=
  ⟨{
    atoms := (favoured,deposit rate target) :: target.record.atoms.map (fun entry => (entry.1,rate.num*entry.2))
    den := rate.den*target.record.den
    den_pos := Nat.mul_pos rate.den_pos target.record.den_pos
    total_mass := by
      change deposit rate target + totalMass (target.record.atoms.map (fun entry => (entry.1,rate.num*entry.2))) = _
      have scaled := totalMass_map_weight target.record.atoms (fun z => z) rate.num
      rw [scaled,target.record.total_mass,deposit,← Nat.add_mul,Nat.sub_add_cancel (num_le_den bounded)]
  }⟩

variable (favouredLive : 0 < (target.pmf favoured).num)

private def localRate : QProb :=
  ⟨code.grid.cells.length * retainedCount rate target favoured,
    code.grid.cells.length * retainedCount rate target favoured + deposit rate target,
    Nat.lt_of_lt_of_le (Nat.mul_pos code.positive (Nat.mul_pos positive favouredLive)) (Nat.le_add_right _ _)⟩

private theorem localRate_pos : 0 < (localRate code favoured rate positive target favouredLive).num :=
  Nat.mul_pos code.positive (Nat.mul_pos positive favouredLive)

private theorem localRate_bounded : QProb.LE (localRate code favoured rate positive target favouredLive) QProb.one := by
  change _ * 1 ≤ 1 * _
  simp only [Nat.mul_one,Nat.one_mul]
  exact Nat.le_add_right _ _

/-- At the favoured seed, choose the retention probability to spend all
rejection there. Every other seed copies its label. The underlying kernel
is the same one used for the uniform one-flip construction; only the
seed weights and the retention parameter change. -/
def nonuniformOneFlip (listed : favoured ∈ code.grid.cells) (pivot : Fin n) : Protocol (Word n) n :=
  let a := localRate code favoured rate positive target favouredLive
  let kernel := oneFlipWitness code favoured a (localRate_pos code favoured rate positive target favouredLive)
    (localRate_bounded code favoured rate positive target favouredLive) listed pivot
  { kernel with
    seed := nonuniformSeed favoured rate bounded target
    support := by
      intro entry present live
      rcases List.mem_cons.mp present with same | copied
      · exact (congrArg Prod.fst same).symm ▸ listed
      · obtain ⟨parent,member,rfl⟩ := List.mem_map.mp copied
        exact targetSupport parent member (Nat.pos_of_mul_pos_left live)
  }

/-- The unconditional mass of each seed label is its target mass times
acceptance, plus the full rejection budget if it is the favoured word.
The seed record may retain repeated tickets from the target. -/
theorem nonuniformOneFlip_seed_pmf (listed : favoured ∈ code.grid.cells) (pivot : Fin n) (z : Word n) :
    let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
    QProb.Equiv (model.seed.pmf z)
      (QProb.add (QProb.mul rate (target.pmf z)) (if z = favoured then otherMass rate else QProb.zero)) := by
  let p := retainedCount rate target z
  let r := deposit rate target
  change QProb.Equiv (⟨eventMass
    ((favoured,r)::target.record.atoms.map (fun entry => (entry.1,rate.num*entry.2))) (singletonEvent z),
    rate.den*target.record.den,Nat.mul_pos rate.den_pos target.record.den_pos⟩ : QProb) _
  rw [eventMass,eventMass_scale]
  change QProb.Equiv ⟨(if singletonEvent z favoured then r+p else p),_,_⟩ _
  by_cases same : z = favoured
  · subst z
    simp only [singletonEvent,decide_true,if_true,QProb.Equiv,QProb.mul,QProb.add,otherMass,deposit,r,retainedCount,p,Distro.pmf,probVal]
    change _ = _
    simp only [Nat.add_mul]
    ac_rfl
  · simp only [singletonEvent,decide_eq_false (Ne.symm same),Bool.false_eq_true,if_false,if_neg same]
    exact QProb.equiv_symm (QProb.add_zero _)

private theorem local_retention :
    QProb.Equiv
      (oneFlipRetention code (localRate code favoured rate positive target favouredLive)
        (localRate_pos code favoured rate positive target favouredLive))
      ⟨retainedCount rate target favoured,retainedCount rate target favoured+deposit rate target,
        Nat.lt_of_lt_of_le (Nat.mul_pos positive favouredLive) (Nat.le_add_right _ _)⟩ := by
  have cancelled (x y : Nat) : x+y-x = y := by omega
  simp only [oneFlipRetention,localRate,cancelled,QProb.Equiv]
  rw [← Nat.mul_add]
  ac_rfl

/-- Every accepted singleton has exactly its stipulated target weight
times the physical acceptance. This identity allows zero target mass
on any other code cell. -/
theorem nonuniformOneFlip_accepted_pmf (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (word : Word n) (included : word ∈ code.grid.cells) :
    let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
    QProb.Equiv (model.proposal.probVal (singletonEvent word)) (QProb.mul rate (target.pmf word)) := by
  let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
  let p := QProb.mul rate (target.pmf word)
  let a := localRate code favoured rate positive target favouredLive
  let k := oneFlipRetention code a (localRate_pos code favoured rate positive target favouredLive)
  have terms (z : Word n) (inside : z ∈ code.grid.cells) :
      QProb.Equiv (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word)))
        (if z = word then p else QProb.zero) := by
    refine QProb.equiv_trans (QProb.mul_congr
      (nonuniformOneFlip_seed_pmf code favoured rate positive bounded target targetSupport favouredLive listed pivot z)
      (oneFlip_component_accepted code favoured a (localRate_pos code favoured rate positive target favouredLive)
        (localRate_bounded code favoured rate positive target favouredLive) listed pivot z word inside included)) ?_
    by_cases same : z = word
    · subst z
      simp only [if_true]
      by_cases special : word = favoured
      · subst word
        simp only [if_true]
        refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (local_retention code favoured rate positive target favouredLive)) ?_
        simp only [QProb.Equiv,QProb.add,QProb.mul,otherMass,p,retainedCount,deposit,Distro.pmf,probVal]
        simp only [Nat.add_mul,Nat.mul_add]
        ac_rfl
      · simp only [if_neg special]
        exact QProb.equiv_trans (QProb.mul_one _) (QProb.add_zero _)
    · simp only [if_neg same]
      simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  refine QProb.equiv_trans (model.proposal_event (singletonEvent word))
    (QProb.equiv_trans (qprob_listSum_map_congr_on_mem code.grid.cells _ _ terms) ?_)
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum,List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr code.grid.cells _
    (fun z => if z = word then p.toSignedRatio else SignedRatio.zero) (fun z => ?_))
    (SignedRatio.listSum_list_select code.grid.cells word (fun _ => p.toSignedRatio) code.grid.distinct included)
  by_cases same : z = word
  · simp only [Function.comp_apply,if_pos same]
    exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply,if_neg same,QProb.toSignedRatio_zero]
    exact SignedRatio.equiv_refl _

/-- The measured acceptance equals the declared rate. -/
theorem nonuniformOneFlip_rate (listed : favoured ∈ code.grid.cells) (pivot : Fin n) :
    QProb.Equiv
      ((nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot).proposal.probVal code.accept)
      rate := by
  let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
  refine QProb.equiv_trans (model.proposal.probVal_membership_equiv_listSum code.grid.cells code.grid.distinct)
    (QProb.equiv_trans (qprob_listSum_map_congr_on_mem code.grid.cells _ _
      (nonuniformOneFlip_accepted_pmf code favoured rate positive bounded target targetSupport favouredLive listed pivot)) ?_)
  have factor := QProb.mul_listSum rate (code.grid.cells.map target.pmf)
  rw [List.map_map] at factor
  exact QProb.equiv_trans (QProb.equiv_symm factor) (QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) (target.pmf_grid_normalization code.grid targetSupport))
    (QProb.mul_one _))

/-- A rational feasible witness for an arbitrary target supported on the
accepted grid, with exactly the requested positive acceptance. -/
theorem nonuniformOneFlip_fits (listed : favoured ∈ code.grid.cells) (pivot : Fin n) :
    TargetFeasible code
      (nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot) target rate := by
  let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
  have accepts := nonuniformOneFlip_rate code favoured rate positive bounded target targetSupport favouredLive listed pivot
  have supported : model.proposal.EventPositive code.accept := (QProb.equiv_num_pos_iff accepts).mpr positive
  let conditioned : Distro (Word n) := ⟨model.proposal.conditionOn code.accept supported⟩
  have outputSupport : conditioned.AlmostSurely (fun word => word ∈ code.grid.cells) :=
    fun entry present _ => (code.accepts_iff entry.1).mp (List.mem_filter.mp present).2
  refine ⟨supported,QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm accepts) (QProb.le_refl _),?_⟩
  apply Distro.sameLaw_of_pmf
  intro word
  by_cases included : word ∈ code.grid.cells
  · have intersection : (fun value => code.accept value && singletonEvent word value) = singletonEvent word := by
      funext value
      by_cases same : value = word
      · subst value
        simp only [(code.accepts_iff word).mpr included,Bool.true_and]
      · simp only [singletonEvent,decide_eq_false same,Bool.and_false]
    have expand := model.proposal.conditionOn_probVal code.accept (singletonEvent word) supported
    rw [intersection] at expand
    refine QProb.equiv_trans expand (QProb.equiv_trans (QProb.div_congr
      (nonuniformOneFlip_accepted_pmf code favoured rate positive bounded target targetSupport favouredLive listed pivot word included)
      accepts supported positive) ?_)
    simp only [QProb.Equiv,QProb.div,QProb.mul]
    ac_rfl
  · exact QProb.equiv_trans
      (conditioned.pmf_zero_of_almostSure_ne word (fun entry present live equal =>
        included (equal ▸ outputSupport entry present live)))
      (QProb.equiv_symm (target.pmf_zero_of_almostSure_ne word (fun entry present live equal =>
        included (equal ▸ targetSupport entry present live))))

/-- The witness's exact seed cost follows the affine mass profile, in
bits. A later natural-unit comparison multiplies this exact value by
the proved conversion constant `lnTwo`. -/
theorem nonuniformOneFlip_cost (listed : favoured ∈ code.grid.cells) (pivot : Fin n) :
    let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
    ExactLog.Equiv model.cost (ExactLog.listSum (code.grid.cells.map (fun z =>
      entropyTerm (QProb.add (QProb.mul rate (target.pmf z))
        (if z = favoured then otherMass rate else QProb.zero))))) := by
  apply ExactLog.listSum_map_congr
  intro z _
  exact entropyTerm_congr (nonuniformOneFlip_seed_pmf code favoured rate positive bounded target targetSupport
    favouredLive listed pivot z)


end Thesis.Probability.Distros.SharedSeedAcceptance.Code
