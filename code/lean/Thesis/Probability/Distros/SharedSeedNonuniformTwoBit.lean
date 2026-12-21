import Thesis.Probability.Distros.SharedSeedTwoBit
import Thesis.Probability.Distros.SharedSeedNonuniformLedger
import Thesis.Probability.Distros.SharedSeedTargetFlipObjective
import Thesis.Probability.Distros.SharedSeedThreeWordCubicObjective

/-!
# An exact two-bit nonuniform benchmark

The accepted words are 01 and 10. The high-weight seed aims at the
heavier target and flips both bits independently with the same odds.
The other seed deterministically returns the light target. The two
rejected words get equal counts. The accepted transfer is subtracted
from the light seed, while the actual accepted law is held fixed.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.NonuniformTwoBit

open FiniteProbRecord FiniteProduct

local instance twoBitTargetWordDecEq : DecidableEq (Word 2) :=
  assignmentDecidableEq 2 (fun _ => Bool) (fun _ => inferInstance)

/-- Positive target ticket counts and a rational private flip odds.
The light correction remains nonnegative exactly under `fits`. -/
structure Parameters where
  heavy : Nat
  light : Nat
  lightPositive : 0 < light
  ordered : light ≤ heavy
  flipNum : Nat
  flipDen : Nat
  denominatorPositive : 0 < flipDen
  fits : heavy*(flipNum*flipNum) ≤ light*(flipDen*flipDen)

variable (p : Parameters)

def code : Code 2 := Code.slice 2 weightOne

private def word (branch : Bool) : Word 2 :=
  if branch then bitWord false true else bitWord true false

private theorem accepted_word (branch : Bool) : code.accept (word branch) = true := by cases branch <;> decide +kernel

/-- The prescribed accepted law, independent of the private flip odds. -/
def target : Distro (Word 2) :=
  (bitLaw ⟨p.heavy,p.heavy+p.light,Nat.add_pos_right _ p.lightPositive⟩
    (by change p.heavy*1 ≤ 1*(p.heavy+p.light); simp only [Nat.one_mul,Nat.mul_one]; exact Nat.le_add_right _ _)).map word

private def counts (weight : Nat) : Nat := weight*(p.flipDen*p.flipDen)
private def rejectCount : Nat := p.heavy*(p.flipNum*p.flipDen)
private def transferCount : Nat := p.heavy*(p.flipNum*p.flipNum)
private def total : Nat := counts p p.heavy+counts p p.light+2*rejectCount p
private theorem total_pos : 0 < total p :=
  Nat.add_pos_left (Nat.add_pos_right _ (Nat.mul_pos p.lightPositive
    (Nat.mul_pos p.denominatorPositive p.denominatorPositive))) _

/-- The heavier seed gets the heavy accepted cell, both rejecting
cells and the transfer that is absorbed by reducing the light seed. -/
def seedMass : QProb :=
  ⟨counts p p.heavy+2*rejectCount p+transferCount p,total p,total_pos p⟩

private theorem seedMass_bounded : QProb.LE (seedMass p) QProb.one := by
  change (counts p p.heavy+2*rejectCount p+transferCount p)*1 ≤ 1*total p
  simp only [Nat.mul_one,Nat.one_mul,total]
  have patch : transferCount p ≤ counts p p.light := p.fits
  omega

private def bias : QProb :=
  ⟨p.flipNum,p.flipNum+p.flipDen,Nat.add_pos_right _ p.denominatorPositive⟩

private theorem bias_bounded : QProb.LE (bias p) QProb.one :=
  by
    change p.flipNum*1 ≤ 1*(p.flipNum+p.flipDen)
    simp only [Nat.one_mul,Nat.mul_one]
    exact Nat.le_add_right _ _

/-- A single product label plus a deterministic correction label.
The seed is sampled once per proposal. -/
def witness : Protocol Bool 2 where
  seed := bitLaw (seedMass p) (seedMass_bounded p)
  grid := bitGrid
  support := fun atom _ _ => bitGrid_complete atom.1
  chance := fun branch i =>
    if branch then (if i = 0 then bias p else otherMass (bias p))
    else (if i = 0 then QProb.one else QProb.zero)
  bounded := by
    intro branch i
    cases branch <;> by_cases first : i = 0
    · simp only [Bool.false_eq_true,if_false,first,if_true]
      exact QProb.le_refl _
    · simp only [Bool.false_eq_true,if_false,if_neg first]
      exact QProb.zero_le _
    · simp only [if_true,first]
      exact bias_bounded p
    · simp only [if_true,if_neg first]
      exact otherMass_bounded _

/-- The physical acceptance count excludes exactly the two rejected
components of the heavy seed. -/
def acceptedRate : QProb := ⟨counts p p.heavy+counts p p.light,total p,total_pos p⟩

/-- The actual unconditional transfer into the light accepted cell. -/
def acceptedTransfer : QProb := ⟨transferCount p,total p,total_pos p⟩

private theorem seedMass_num : (seedMass p).num = p.heavy*((p.flipNum+p.flipDen)*(p.flipNum+p.flipDen)) := by
  simp only [seedMass,counts,rejectCount,transferCount,Nat.add_mul,Nat.mul_add,Nat.two_mul]
  ac_rfl

private theorem otherSeed_num : (otherMass (seedMass p)).num = counts p p.light-transferCount p := by
  change total p-(counts p p.heavy+2*rejectCount p+transferCount p) = _
  unfold total
  omega

private theorem component_pair (branch left right : Bool) :
    QProb.Equiv (((witness p).component branch).probVal (singletonEvent (bitWord left right)))
      (QProb.mul ((bitLaw ((witness p).chance branch 1) ((witness p).bounded branch 1)).pmf right)
        ((bitLaw ((witness p).chance branch 0) ((witness p).bounded branch 0)).pmf left)) := by
  refine QProb.equiv_trans ((witness p).component_word branch _) ?_
  apply QProb.mul_congr (QProb.equiv_refl _)
  exact QProb.mul_one _

private theorem component_true (left right : Bool) :
    QProb.Equiv (((witness p).component true).probVal (singletonEvent (bitWord left right)))
      (QProb.mul (if right then otherMass (bias p) else bias p)
        (if left then bias p else otherMass (bias p))) := by
  refine QProb.equiv_trans (component_pair p true left right) ?_
  apply QProb.mul_congr
  · have rightChance : (witness p).chance true 1 = otherMass (bias p) := rfl
    cases right
    · refine QProb.equiv_trans (bitLaw_pmf_false _ _) ?_
      rw [rightChance,otherMass_involutive _ (bias_bounded p)]
      exact QProb.equiv_refl _
    · refine QProb.equiv_trans (bitLaw_pmf_true _ _) ?_
      rw [rightChance]
      exact QProb.equiv_refl _
  · have leftChance : (witness p).chance true 0 = bias p := rfl
    cases left
    · refine QProb.equiv_trans (bitLaw_pmf_false _ _) ?_
      rw [leftChance]
      exact QProb.equiv_refl _
    · refine QProb.equiv_trans (bitLaw_pmf_true _ _) ?_
      rw [leftChance]
      exact QProb.equiv_refl _

private theorem component_false (left right : Bool) :
    QProb.Equiv (((witness p).component false).probVal (singletonEvent (bitWord left right)))
      (if left && !right then QProb.one else QProb.zero) := by
  have pair := component_pair p false left right
  refine QProb.equiv_trans pair ?_
  have rightChance : (witness p).chance false 1 = QProb.zero := rfl
  have leftChance : (witness p).chance false 0 = QProb.one := rfl
  cases right <;> cases left
  · exact QProb.equiv_trans (QProb.mul_congr (bitLaw_pmf_false _ _) (bitLaw_pmf_false _ _)) (by rw [rightChance,leftChance]; decide +kernel)
  · exact QProb.equiv_trans (QProb.mul_congr (bitLaw_pmf_false _ _) (bitLaw_pmf_true _ _)) (by rw [rightChance,leftChance]; decide +kernel)
  · exact QProb.equiv_trans (QProb.mul_congr (bitLaw_pmf_true _ _) (bitLaw_pmf_false _ _)) (by rw [rightChance,leftChance]; decide +kernel)
  · exact QProb.equiv_trans (QProb.mul_congr (bitLaw_pmf_true _ _) (bitLaw_pmf_true _ _)) (by rw [rightChance,leftChance]; decide +kernel)

private theorem proposal_pair (left right : Bool) :
    QProb.Equiv ((witness p).proposal.probVal (singletonEvent (bitWord left right)))
      (QProb.add (QProb.mul (seedMass p) (QProb.mul (if right then otherMass (bias p) else bias p)
        (if left then bias p else otherMass (bias p))))
        (if left && !right then otherMass (seedMass p) else QProb.zero)) := by
  have expanded := (witness p).proposal_event (singletonEvent (bitWord left right))
  have mixed : QProb.Equiv ((witness p).proposal.probVal (singletonEvent (bitWord left right)))
      (QProb.add (QProb.mul (seedMass p) (((witness p).component true).probVal (singletonEvent (bitWord left right))))
        (QProb.mul (otherMass (seedMass p)) (((witness p).component false).probVal (singletonEvent (bitWord left right))))) := by
    refine QProb.equiv_trans expanded ?_
    apply QProb.add_congr
    · exact QProb.mul_congr (bitLaw_pmf_true _ _) (QProb.equiv_refl _)
    · exact QProb.equiv_trans (QProb.add_zero _) (QProb.mul_congr (bitLaw_pmf_false _ _) (QProb.equiv_refl _))
  refine QProb.equiv_trans mixed (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) (component_true p left right)) ?_)
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (component_false p left right)) ?_
  cases left <;> cases right <;> simp only [Bool.false_and,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  · simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  · simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  · exact QProb.mul_one _
  · simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]

/-- Every physical proposal singleton is computed before conditioning.
The two rejected counts are equal, and the light accepted count
contains the exact compensation for the transfer. -/
theorem witness_pair (left right : Bool) :
    QProb.Equiv ((witness p).proposal.probVal (singletonEvent (bitWord left right)))
      ⟨if left = right then rejectCount p else if left then counts p p.light else counts p p.heavy,total p,total_pos p⟩ := by
  let den := p.flipNum+p.flipDen
  have biasOther : (otherMass (bias p)).num = p.flipDen := by
    change p.flipNum+p.flipDen-p.flipNum = p.flipDen
    omega
  have patch := Nat.sub_add_cancel p.fits
  change counts p p.light-transferCount p+transferCount p = counts p p.light at patch
  refine QProb.equiv_trans (proposal_pair p left right) ?_
  cases left <;> cases right <;>
    simp only [Bool.false_and,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_eq_true,
      Bool.true_eq_false,if_true,if_false,QProb.Equiv,QProb.add,QProb.mul,QProb.zero,
      Nat.zero_mul,Nat.add_zero,Nat.mul_one,seedMass_num,otherSeed_num,biasOther]
  · change (p.heavy*(den*den)*(p.flipNum*p.flipDen))*total p =
      (rejectCount p)*(total p*(den*den))
    unfold rejectCount
    ac_rfl
  · change (p.heavy*(den*den)*(p.flipDen*p.flipDen))*total p =
      (counts p p.heavy)*(total p*(den*den))
    unfold counts
    ac_rfl
  · change ((p.heavy*(den*den)*(p.flipNum*p.flipNum))*total p+
      (counts p p.light-transferCount p)*(total p*(den*den)))*total p =
      counts p p.light*((total p*(den*den))*total p)
    have combine : p.heavy*(den*den)*(p.flipNum*p.flipNum)*total p =
        transferCount p*(total p*(den*den)) := by unfold transferCount; ac_rfl
    rw [combine,← Nat.add_mul,Nat.add_comm (transferCount p),patch,Nat.mul_assoc]
  · change (p.heavy*(den*den)*(p.flipDen*p.flipNum))*total p =
      (rejectCount p)*(total p*(den*den))
    unfold rejectCount
    ac_rfl

private theorem accept_eq : code.accept = union (singletonEvent (word true)) (singletonEvent (word false)) := by
  funext w
  rw [← bitWord_eta w]
  cases w 0 <;> cases w 1 <;> decide +kernel

/-- The achieved acceptance is exactly the declared rate. -/
theorem witness_rate : QProb.Equiv ((witness p).proposal.probVal code.accept) (acceptedRate p) := by
  rw [accept_eq]
  have apart : disjoint (singletonEvent (word true)) (singletonEvent (word false)) := by
    intro w first second
    have same := (of_decide_eq_true first : w = word true).symm.trans (of_decide_eq_true second)
    have impossible := congrFun same (0 : Fin 2)
    cases impossible
  refine QProb.equiv_trans ((witness p).proposal.probVal_union_disjoint _ _ apart) ?_
  refine QProb.equiv_trans (QProb.add_congr (witness_pair p false true) (witness_pair p true false)) ?_
  exact QProb.add_mk_same_den _ _ _ _

private def targetProb : QProb := ⟨p.heavy,p.heavy+p.light,Nat.add_pos_right _ p.lightPositive⟩
private theorem targetProb_bounded : QProb.LE (targetProb p) QProb.one := by
  change p.heavy*1 ≤ 1*(p.heavy+p.light)
  simp only [Nat.one_mul,Nat.mul_one]
  exact Nat.le_add_right _ _

private theorem target_pair (left right : Bool) :
    QProb.Equiv ((target p).pmf (bitWord left right))
      ⟨if left = right then 0 else if left then p.light else p.heavy,p.heavy+p.light,
        Nat.add_pos_right _ p.lightPositive⟩ := by
  let base := bitLaw (targetProb p) (targetProb_bounded p)
  let query := singletonEvent (bitWord left right)
  refine QProb.equiv_trans (base.record.map_probVal word query) ?_
  cases left <;> cases right
  · have empty : (fun b => singletonEvent (bitWord false false) (word b)) = (fun _ => false) := by
      funext b
      cases b <;> decide +kernel
    change QProb.Equiv (base.record.probVal (fun b => singletonEvent (bitWord false false) (word b))) _
    rw [empty]
    exact QProb.equiv_trans base.record.probVal_false (by simp only [if_true,QProb.Equiv,QProb.zero,Nat.zero_mul])
  · have one : (fun b => singletonEvent (bitWord false true) (word b)) = singletonEvent true := by
      funext b
      cases b <;> decide +kernel
    change QProb.Equiv (base.record.probVal (fun b => singletonEvent (bitWord false true) (word b))) _
    rw [one]
    exact bitLaw_pmf_true _ _
  · have one : (fun b => singletonEvent (bitWord true false) (word b)) = singletonEvent false := by
      funext b
      cases b <;> decide +kernel
    change QProb.Equiv (base.record.probVal (fun b => singletonEvent (bitWord true false) (word b))) _
    rw [one]
    refine QProb.equiv_trans (bitLaw_pmf_false _ _) ?_
    change QProb.Equiv (otherMass (targetProb p)) ⟨p.light,p.heavy+p.light,Nat.add_pos_right _ p.lightPositive⟩
    simp only [QProb.Equiv,otherMass,targetProb,Nat.add_sub_cancel_left]
  · have empty : (fun b => singletonEvent (bitWord true true) (word b)) = (fun _ => false) := by
      funext b
      cases b <;> decide +kernel
    change QProb.Equiv (base.record.probVal (fun b => singletonEvent (bitWord true true) (word b))) _
    rw [empty]
    exact QProb.equiv_trans base.record.probVal_false (by simp only [if_true,QProb.Equiv,QProb.zero,Nat.zero_mul])

private theorem rate_positive : 0 < (acceptedRate p).num :=
  Nat.add_pos_right _ (Nat.mul_pos p.lightPositive (Nat.mul_pos p.denominatorPositive p.denominatorPositive))

/-- The exact conditioned law of the two-bit witness is the declared
nonuniform target. Every rejected singleton has zero conditional
mass, although the proposal may put positive mass there. -/
theorem witness_feasible : Code.TargetFeasible code (witness p) (target p) (acceptedRate p) := by
  have supported : (witness p).proposal.EventPositive code.accept :=
    (QProb.equiv_num_pos_iff (witness_rate p)).mpr (rate_positive p)
  refine ⟨supported,QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (witness_rate p)) (QProb.le_refl _),?_⟩
  apply Distro.sameLaw_of_pmf
  intro w
  rw [← bitWord_eta w]
  generalize w 0 = left
  generalize w 1 = right
  let query := singletonEvent (bitWord left right)
  have read := (witness p).proposal.conditionOn_probVal code.accept query supported
  have exactCells := witness_pair p left right
  have expected := target_pair p left right
  have restricted : (fun y => code.accept y && query y) =
      (if left = right then fun _ => false else query) := by
    funext y
    by_cases same : y = bitWord left right
    · subst y
      cases left <;> cases right <;> decide +kernel
    · cases left <;> cases right <;> simp only [query,singletonEvent,decide_eq_false same,
        Bool.and_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false]
  rw [restricted] at read
  refine QProb.equiv_trans read (QProb.equiv_trans ?_ (QProb.equiv_symm expected))
  have pδ := rate_positive p
  cases left <;> cases right <;>
    simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at exactCells ⊢
  · refine QProb.equiv_trans (QProb.div_congr (witness p).proposal.probVal_false (witness_rate p) supported pδ) ?_
    simp only [QProb.Equiv,QProb.div,QProb.zero,Nat.zero_mul]
  · refine QProb.equiv_trans (QProb.div_congr exactCells (witness_rate p) supported pδ) ?_
    simp only [acceptedRate,counts,QProb.Equiv,QProb.div,Nat.mul_add]
    ac_rfl
  · refine QProb.equiv_trans (QProb.div_congr exactCells (witness_rate p) supported pδ) ?_
    simp only [acceptedRate,counts,QProb.Equiv,QProb.div,Nat.mul_add]
    ac_rfl
  · refine QProb.equiv_trans (QProb.div_congr (witness p).proposal.probVal_false (witness_rate p) supported pδ) ?_
    simp only [QProb.Equiv,QProb.div,QProb.zero,Nat.zero_mul]

/-- Unconditional proposal mass of the accepted word with the given ticket count. -/
def acceptedCell (p : Parameters) (weight : Nat) : QProb := ⟨counts p weight,total p,total_pos p⟩
/-- Actual probability of drawing either rejected word. -/
def rejectedMass : QProb := ⟨2*rejectCount p,total p,total_pos p⟩

/-- The heavier target remains supported after scaling by actual acceptance. -/
theorem acceptedCell_live : 0 < (acceptedCell p p.heavy).num :=
  Nat.mul_pos (Nat.lt_of_lt_of_le p.lightPositive p.ordered)
    (Nat.mul_pos p.denominatorPositive p.denominatorPositive)

/-- The extra heavy-seed mass comes from the opposite accepted word.
Its exact size is the square of rejection divided by four times the
unconditional heavy accepted mass. Thus the geometric transfer is
quadratic before taking the entropy difference. -/
theorem transfer_by_rejection :
    QProb.Equiv (acceptedTransfer p)
      (QProb.div (QProb.mul (rejectedMass p) (rejectedMass p))
        (QProb.scale 4 (acceptedCell p p.heavy)) (Nat.mul_pos (by decide) (acceptedCell_live p))) := by
  let L := counts p p.heavy
  let R := rejectCount p
  let T := transferCount p
  have rectangle : R*R = L*T := by unfold R L T counts rejectCount transferCount; ac_rfl
  change T*((total p*total p)*(4*L)) = ((2*R)*(2*R)*total p)*total p
  have square : (2*R)*(2*R) = 4*(R*R) := by change _ = (2*2)*(R*R); ac_rfl
  rw [square,rectangle]
  ac_rfl

/-- The one-flip seed profile at this acceptance sends all rejection
through the heavy label, with no transfer between accepted words. -/
def oneFlipSeedMass : QProb :=
  ⟨counts p p.heavy+2*rejectCount p,total p,total_pos p⟩

private theorem oneFlipSeedMass_bounded : QProb.LE (oneFlipSeedMass p) QProb.one := by
  apply QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_refl _)
  change (counts p p.heavy+2*rejectCount p)*1 ≤ 1*total p
  simp only [Nat.one_mul,Nat.mul_one,total]
  omega

/-- The two-bit mechanism shifts exactly the geometric transfer from
the one-flip profile's light seed into its heavy seed. -/
theorem seed_mass_shift :
    QProb.Equiv (QProb.add (oneFlipSeedMass p) (acceptedTransfer p)) (seedMass p) := by
  simp only [oneFlipSeedMass,acceptedTransfer,seedMass,QProb.add,QProb.Equiv,Nat.add_mul]
  ac_rfl

/-- The geometric transfer cannot increase the optimal entropy. The
direction uses the target ordering, since the one-flip mass is at
least one half. -/
theorem witness_le_oneFlip_profile :
    ExactLog.LE (witness p).cost (binaryEntropy (oneFlipSeedMass p)) := by
  have above : QProb.LE half (oneFlipSeedMass p) := by
    change 1*total p ≤ (counts p p.heavy+2*rejectCount p)*2
    have order : counts p p.light ≤ counts p p.heavy := Nat.mul_le_mul_right _ p.ordered
    simp only [Nat.one_mul,total]
    omega
  have moved : QProb.LE (oneFlipSeedMass p) (seedMass p) :=
    QProb.le_of_same_den rfl (Nat.le_add_right _ _)
  have antitone := binaryEntropy_antitone (seedMass p) (oneFlipSeedMass p) (seedMass_bounded p) above moved
  exact (ExactLog.le_congr (ExactLog.equiv_symm (bitLaw_entropy (seedMass p) (seedMass_bounded p)))
    (ExactLog.equiv_refl _)).mp antitone

private def baselineLaw : Distro Bool := bitLaw (oneFlipSeedMass p) (oneFlipSeedMass_bounded p)

private theorem baselineSupport : (baselineLaw p).AlmostSurely (fun z => z ∈ bitGrid.cells) :=
  fun atom _ _ => bitGrid_complete atom.1

private theorem baselineHeavy_live : 0 < (oneFlipSeedMass p).num :=
  Nat.add_pos_left (acceptedCell_live p) _

private theorem baselineLight_live : 0 < (otherMass (oneFlipSeedMass p)).num := by
  have light := Nat.mul_pos p.lightPositive (Nat.mul_pos p.denominatorPositive p.denominatorPositive)
  change 0 < total p-(counts p p.heavy+2*rejectCount p)
  change 0 < counts p p.light at light
  unfold total
  omega

private theorem baselineGrid_live : (baselineLaw p).GridPositive bitGrid := by
  intro b _
  cases b
  · exact (QProb.equiv_num_pos_iff (bitLaw_pmf_false _ _)).mpr (baselineLight_live p)
  · exact (QProb.equiv_num_pos_iff (bitLaw_pmf_true _ _)).mpr (baselineHeavy_live p)

/-- The coefficient of the accepted transfer is the log odds of the
one-flip seed. Its light probability is positive even at a parameter
where the optimal tilted witness has no light seed. -/
def baselineLogOdds : ExactLog :=
  let b := oneFlipSeedMass p
  let c := otherMass b
  ExactLog.sub
    (ExactLog.log (PositiveRatio.inv ⟨c.num,c.den,baselineLight_live p,c.den_pos⟩))
    (ExactLog.log (PositiveRatio.inv ⟨b.num,b.den,baselineHeavy_live p,b.den_pos⟩))

private theorem light_mass_shift :
    QProb.Equiv (QProb.add (otherMass (seedMass p)) (acceptedTransfer p)) (otherMass (oneFlipSeedMass p)) := by
  have patch : transferCount p ≤ counts p p.light := p.fits
  have baselineLight : (otherMass (oneFlipSeedMass p)).num = counts p p.light := by
    change total p-(counts p p.heavy+2*rejectCount p) = counts p p.light
    unfold total
    omega
  change ((otherMass (seedMass p)).num*total p+transferCount p*total p)*total p =
    (otherMass (oneFlipSeedMass p)).num*(total p*total p)
  rw [baselineLight,otherSeed_num,← Nat.add_mul,Nat.sub_add_cancel patch,Nat.mul_assoc]

/-- The extra saving over the equal-rate one-flip profile is the
accepted transfer times a log mass ratio, plus a nonnegative KL
residual. This gives the weighted geometric term exactly in bits and
allows zero mass at the correction label of the optimal protocol. -/
theorem witness_geometry_identity :
    ExactLog.Equiv (ExactLog.sub (binaryEntropy (oneFlipSeedMass p)) (witness p).cost)
      (ExactLog.add (ExactLog.scaleRatio (acceptedTransfer p) (baselineLogOdds p))
        ((witness p).seed.relativeEntropy (baselineLaw p) bitGrid (witness p).support
          (baselineSupport p) (baselineGrid_live p))) := by
  let base := baselineLaw p
  let seed := (witness p).seed
  let tr := acceptedTransfer p
  let sx := ExactLog.log (PositiveRatio.inv
    ⟨(oneFlipSeedMass p).num,(oneFlipSeedMass p).den,baselineHeavy_live p,(oneFlipSeedMass p).den_pos⟩)
  let sy := ExactLog.log (PositiveRatio.inv
    ⟨(otherMass (oneFlipSeedMass p)).num,(otherMass (oneFlipSeedMass p)).den,
      baselineLight_live p,(otherMass (oneFlipSeedMass p)).den_pos⟩)
  let terms := fun (q : QProb) => ExactLog.add (ExactLog.scaleRatio q sx) (ExactLog.scaleRatio (otherMass q) sy)
  have read (q : QProb) (unit : QProb.LE q QProb.one) :
      ExactLog.Equiv ((bitLaw q unit).crossEntropy base bitGrid (fun atom _ _ => bitGrid_complete atom.1)
        (baselineSupport p) (baselineGrid_live p)) (terms q) := by
    have left := crossEntropyTerm_congr (bitLaw_pmf_true q unit)
      (bitLaw_pmf_true (oneFlipSeedMass p) (oneFlipSeedMass_bounded p))
      (baselineGrid_live p true (bitGrid_complete true)) (baselineHeavy_live p)
    have right := crossEntropyTerm_congr (bitLaw_pmf_false q unit)
      (bitLaw_pmf_false (oneFlipSeedMass p) (oneFlipSeedMass_bounded p))
      (baselineGrid_live p false (bitGrid_complete false)) (baselineLight_live p)
    unfold Distro.crossEntropy
    change ExactLog.Equiv (ExactLog.add _ (ExactLog.add _ ExactLog.zero)) (terms q)
    rw [ExactLog.add_zero]
    exact ExactLog.add_congr left right
  let cross := seed.crossEntropy base bitGrid (witness p).support (baselineSupport p) (baselineGrid_live p)
  let H := binaryEntropy (oneFlipSeedMass p)
  let K := seed.relativeEntropy base bitGrid (witness p).support (baselineSupport p) (baselineGrid_live p)
  let hx := ExactLog.scaleRatio (oneFlipSeedMass p) sx
  let hy := ExactLog.scaleRatio (otherMass (oneFlipSeedMass p)) sy
  let kx := ExactLog.scaleRatio (seedMass p) sx
  let ky := ExactLog.scaleRatio (otherMass (seedMass p)) sy
  let tx := ExactLog.scaleRatio tr sx
  let ty := ExactLog.scaleRatio tr sy
  have xBalance : ExactLog.Equiv (ExactLog.add hx tx) kx :=
    ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight _ _ _))
      (ExactLog.scaleRatio_weight_congr (seed_mass_shift p) sx)
  have yBalance : ExactLog.Equiv (ExactLog.add ky ty) hy :=
    ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight _ _ _))
      (ExactLog.scaleRatio_weight_congr (light_mass_shift p) sy)
  have self : ExactLog.Equiv H (ExactLog.add hx hy) :=
    ExactLog.equiv_trans
      (ExactLog.equiv_symm (ExactLog.equiv_trans (base.crossEntropy_self bitGrid (baselineSupport p) (baselineGrid_live p))
        (bitLaw_entropy (oneFlipSeedMass p) (oneFlipSeedMass_bounded p))))
      (read (oneFlipSeedMass p) (oneFlipSeedMass_bounded p))
  have crossEq : ExactLog.Equiv cross (ExactLog.add kx ky) := read (seedMass p) (seedMass_bounded p)
  have rearrange : ExactLog.Equiv (ExactLog.add cross ty) (ExactLog.add H tx) := by
    refine ExactLog.equiv_trans (ExactLog.add_congr crossEq (ExactLog.equiv_refl _)) ?_
    rw [ExactLog.add_assoc]
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_symm xBalance) yBalance) ?_
    have swap : ExactLog.Equiv (ExactLog.add (ExactLog.add hx tx) hy) (ExactLog.add (ExactLog.add hx hy) tx) := by
      rw [ExactLog.add_assoc,ExactLog.add_assoc]
      exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)
    exact ExactLog.equiv_trans swap (ExactLog.add_congr (ExactLog.equiv_symm self) (ExactLog.equiv_refl _))
  have gain : ExactLog.Equiv (ExactLog.add cross (ExactLog.scaleRatio tr (baselineLogOdds p))) H := by
    have spread : ExactLog.Equiv (ExactLog.scaleRatio tr (baselineLogOdds p)) (ExactLog.sub ty tx) := by
      exact ExactLog.equiv_trans (ExactLog.scaleRatio_add_value tr sy (ExactLog.neg sx))
        (by rw [ExactLog.scaleRatio_neg]; exact ExactLog.equiv_refl _)
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) spread) ?_
    change ExactLog.Equiv (ExactLog.add cross (ExactLog.add ty (ExactLog.neg tx))) H
    rw [← ExactLog.add_assoc]
    refine ExactLog.equiv_trans (ExactLog.add_congr rearrange (ExactLog.equiv_refl _)) ?_
    rw [ExactLog.add_assoc]
    exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_neg _))
      (by rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _)
  have KL : ExactLog.Equiv (ExactLog.add (witness p).cost K) cross :=
    ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _)
      (seed.relativeEntropy_cross_sub base bitGrid (witness p).support (baselineSupport p) (baselineGrid_live p)))
      (ExactLog.add_sub_cancel _ _)
  apply ExactLog.sub_eq_of_add
  refine ExactLog.equiv_trans (ExactLog.equiv_symm gain) ?_
  refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_symm KL) (ExactLog.equiv_refl _)) ?_
  rw [ExactLog.add_assoc]
  exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)

private theorem seed_cap_exact :
    QProb.Equiv (twoBitGeometryCap (acceptedCell p p.heavy) (rejectedMass p) (acceptedCell_live p)) (seedMass p) := by
  let L := counts p p.heavy
  let R := rejectCount p
  let T := transferCount p
  have rectangle : R*R = L*T := by unfold R L T counts rejectCount transferCount; ac_rfl
  have square : (2*(L+R))*(2*(L+R)) = (4*L)*(L+2*R+T) := by
    have expand : (L+R)*(L+R) = L*L+(L*R+L*R)+R*R := by
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    calc
      _ = 4*((L+R)*(L+R)) := by
        change _ = (2*2)*((L+R)*(L+R))
        ac_rfl
      _ = _ := by
        rw [expand,← Nat.two_mul,rectangle]
        simp only [Nat.mul_add]
        ac_rfl
  change (((2*L)*(total p)+(2*R)*(total p))*((2*L)*(total p)+(2*R)*(total p))*(total p))*total p =
    (L+2*R+T)*(((total p*total p)*(total p*total p))*(4*L))
  rw [← Nat.add_mul,← Nat.mul_add]
  calc
    _ = ((2*(L+R))*(2*(L+R))) * ((total p*total p)*(total p*total p)) := by ac_rfl
    _ = _ := by rw [square]; ac_rfl

private theorem code_slice_accept : code.accept = sliceEvent 2 weightOne := by
  funext w
  apply Bool.eq_iff_iff.mpr
  exact (code.accepts_iff w).trans (mem_sliceGrid w weightOne)

private def targetFraction (branch : Bool) : QProb :=
  ⟨if branch then p.heavy else p.light,p.heavy+p.light,Nat.add_pos_right _ p.lightPositive⟩

private theorem target_law (branch : Bool) :
    QProb.Equiv ((target p).pmf (word branch)) (targetFraction p branch) := by
  cases branch
  · exact target_pair p true false
  · exact target_pair p false true

private theorem actual_cell {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (fit : Code.TargetFeasible code model (target p) (acceptedRate p)) (branch : Bool) :
    QProb.Equiv (model.proposal.probVal (singletonEvent (word branch)))
      (QProb.mul (model.proposal.probVal code.accept) (targetFraction p branch)) :=
  QProb.equiv_trans (fit.accepted_pmf code model (word branch) ((code.accepts_iff _).mp (accepted_word branch)))
    (QProb.mul_congr (QProb.equiv_refl _) (target_law p branch))

private theorem promise_cell (branch : Bool) :
    QProb.Equiv (QProb.mul (acceptedRate p) (targetFraction p branch))
      (acceptedCell p (if branch then p.heavy else p.light)) := by
  have countsTotal : counts p p.heavy + counts p p.light =
      (p.heavy+p.light)*(p.flipDen*p.flipDen) := (Nat.add_mul _ _ _).symm
  change (counts p p.heavy+counts p p.light)*(targetFraction p branch).num*total p =
    counts p (if branch then p.heavy else p.light)*(total p*(p.heavy+p.light))
  rw [countsTotal]
  change ((p.heavy+p.light)*(p.flipDen*p.flipDen))*(if branch then p.heavy else p.light)*total p =
    ((if branch then p.heavy else p.light)*(p.flipDen*p.flipDen))*(total p*(p.heavy+p.light))
  ac_rfl


/-- The earlier exact two-bit sampler has the transfer coefficient
`1/(4 q_heavy)` after multiplying by its actual acceptance.
The factor `1/4` is the maximum of the two-coordinate monomial,
and the acceptance factor tends to one at zero rejection. This
is the probability factor in the new degree-two correction. -/
theorem accepted_transfer_coefficient :
    let inverseQuarter : QProb := ⟨p.heavy+p.light,4*p.heavy,
      Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le p.lightPositive p.ordered)⟩
    QProb.Equiv (QProb.mul (acceptedRate p) (acceptedTransfer p))
      (QProb.mul inverseQuarter (QProb.mul (rejectedMass p) (rejectedMass p))) := by
  intro inverseQuarter
  have countsTotal : counts p p.heavy + counts p p.light =
      (p.heavy+p.light)*(p.flipDen*p.flipDen) := (Nat.add_mul _ _ _).symm
  change ((counts p p.heavy+counts p p.light)*transferCount p)*((4*p.heavy)*(total p*total p)) =
    ((p.heavy+p.light)*((2*rejectCount p)*(2*rejectCount p)))*(total p*total p)
  rw [countsTotal]
  simp only [transferCount,rejectCount]
  rw [show (4 : Nat) = 2*2 from rfl]
  ac_rfl

/-- A degree-two row on the two coordinates has sharp monomial
maximum one quarter, attained by equal rational weights. -/
theorem pair_weight_maximum :
    (∀ weights : Distance.Weights 2,
      QProb.LE (Distance.monomial weights [0,1]) ⟨1,4,by decide⟩) ∧
    (∃ weights : Distance.Weights 2,
      QProb.Equiv (Distance.monomial weights [0,1]) ⟨1,4,by decide⟩) := by
  constructor
  · intro weights
    have total := weights.total
    change weights.num 0+(weights.num 1+0) = weights.den at total
    rw [Nat.add_zero] at total
    have bound := ThreeWordTie.double_tickets_le (weights.num 0) (weights.num 1)
    rw [total] at bound
    change (weights.num 0*(weights.num 1*1))*4 ≤ 1*(weights.den*(weights.den*1))
    simpa only [Nat.mul_one,Nat.one_mul,Nat.mul_comm 4,Nat.pow_succ,Nat.pow_zero] using bound
  · exact ⟨⟨fun _ => 1,2,by decide,by decide +kernel⟩,by decide +kernel⟩

/-- The new target log weight agrees with the log ratio of the
accepted ticket weights in the exact two-bit benchmark. -/
theorem accepted_pair_log_ratio :
    ExactLog.Equiv (Distance.flipScore (target p) (word true) (word false))
      (ExactLog.log ⟨p.heavy,p.light,Nat.lt_of_lt_of_le p.lightPositive p.ordered,p.lightPositive⟩) := by
  have H := target_law p true
  have L := target_law p false
  let bh := Nat.lt_of_lt_of_le p.lightPositive p.ordered
  have hi := (QProb.equiv_num_pos_iff H).mpr bh
  have lo := (QProb.equiv_num_pos_iff L).mpr p.lightPositive
  let heavy : PositiveRatio := ⟨((target p).pmf (word true)).num,((target p).pmf (word true)).den,
    hi,((target p).pmf (word true)).den_pos⟩
  let light : PositiveRatio := ⟨((target p).pmf (word false)).num,((target p).pmf (word false)).den,
    lo,((target p).pmf (word false)).den_pos⟩
  let Q : PositiveRatio := ⟨p.heavy,p.heavy+p.light,bh,Nat.add_pos_right _ p.lightPositive⟩
  let P : PositiveRatio := ⟨p.light,p.heavy+p.light,p.lightPositive,Nat.add_pos_right _ p.lightPositive⟩
  have hSame : PositiveRatio.Equiv heavy Q := H
  have lSame : PositiveRatio.Equiv light P := L
  have shift : PositiveRatio.Equiv (heavy.mul light.inv) (Q.mul P.inv) :=
    PositiveRatio.mul_congr hSame (PositiveRatio.inv_congr lSame)
  refine ExactLog.equiv_trans (Distance.flipScore_log_ratio (target p) (word true) (word false) hi lo) ?_
  apply (ExactLog.log_equiv_log_iff _ _).mpr
  refine QProb.equiv_trans shift ?_
  simp only [Q,P,PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv]
  ac_rfl

private theorem promise_rejection : QProb.Equiv (otherMass (acceptedRate p)) (rejectedMass p) := by
  let A := counts p p.heavy+counts p p.light
  let R := 2*rejectCount p
  change ((A+R)-A)*(A+R) = R*(A+R)
  rw [Nat.add_sub_cancel_left]

private theorem actual_rejection {Z : Type u} [DecidableEq Z] (model : Protocol Z 2) :
    QProb.Equiv (model.proposal.probVal (complement (sliceEvent 2 weightOne)))
      (otherMass (model.proposal.probVal code.accept)) := by
  rw [← code_slice_accept]
  let a := model.proposal.probVal code.accept
  let r := model.proposal.probVal (complement code.accept)
  have split : a.num+r.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  change r.num*a.den = (a.den-a.num)*a.den
  rw [show a.den-a.num = r.num by omega]

/-- At fixed target, the sum of accepted heavy mass and rejection is
exactly the complement of the accepted light mass. -/
private theorem affine_cap (rate : QProb) (unit : QProb.LE rate QProb.one) :
    QProb.Equiv
      (QProb.add (QProb.mul rate (targetFraction p true)) (otherMass rate))
      (otherMass (QProb.mul rate (targetFraction p false))) := by
  let B := rate.num*p.heavy
  let C := rate.num*p.light
  let E := rate.den-rate.num
  let T := p.heavy+p.light
  have sum : B+C+E*T = rate.den*T := by
    change rate.num*p.heavy+rate.num*p.light+E*T = rate.den*T
    rw [← Nat.mul_add]
    change rate.num*T+E*T = rate.den*T
    rw [← Nat.add_mul,Nat.add_comm rate.num E,Nat.sub_add_cancel (num_le_den unit)]
  have split : (rate.den*T)-C = B+E*T := by omega
  change (B*rate.den+E*(rate.den*T))*(rate.den*T) = ((rate.den*T)-C)*((rate.den*T)*rate.den)
  rw [split]
  simp only [Nat.add_mul]
  ac_rfl

private theorem cap_antitone (first second : QProb) (ordered : QProb.LE first second)
    (bounded : QProb.LE second QProb.one)
    (firstLive : 0 < (QProb.mul first (targetFraction p true)).num)
    (secondLive : 0 < (QProb.mul second (targetFraction p true)).num) :
    QProb.LE (twoBitGeometryCap (QProb.mul second (targetFraction p true)) (otherMass second) secondLive)
      (twoBitGeometryCap (QProb.mul first (targetFraction p true)) (otherMass first) firstLive) := by
  let light := targetFraction p false
  let h₁ := QProb.mul first (targetFraction p true)
  let h₂ := QProb.mul second (targetFraction p true)
  let r₁ := otherMass first
  let r₂ := otherMass second
  have firstUnit := QProb.le_trans ordered bounded
  have lightUnit : QProb.LE light QProb.one := by
    change p.light*1 ≤ 1*(p.heavy+p.light)
    simp only [Nat.one_mul,Nat.mul_one]
    exact Nat.le_add_left _ _
  have floor (rate : QProb) (bound : QProb.LE rate QProb.one) : QProb.LE (QProb.mul rate light) QProb.one :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul bound lightUnit)
  have affine := QProb.le_congr (QProb.equiv_symm (affine_cap p second bounded))
    (QProb.equiv_symm (affine_cap p first firstUnit))
    (otherMass_antitone (QProb.mul_le_mul ordered (QProb.le_refl light)) (floor first firstUnit) (floor second bounded))
  have transfer := twoBitGeometryTransfer_mono h₁ h₂ r₁ r₂ firstLive secondLive
    (QProb.mul_le_mul ordered (QProb.le_refl _)) (otherMass_antitone ordered firstUnit bounded)
  exact QProb.le_congr (QProb.equiv_symm (twoBitGeometryCap_expands h₂ r₂ secondLive))
    (QProb.equiv_symm (twoBitGeometryCap_expands h₁ r₁ firstLive)) (QProb.add_le_add affine transfer)

/-- Sharpness also holds at an at-least promise. For the same target,
higher actual acceptance decreases both the complement of its light
cell and the maximum squared-rejection transfer. -/
theorem witness_sharp {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (fit : Code.TargetFeasible code model (target p) (acceptedRate p)) :
    ExactLog.LE (witness p).cost model.cost := by
  let a := model.proposal.probVal code.accept
  let b := acceptedRate p
  have unit := model.proposal.probVal_le_one code.accept
  have qOrder : QProb.LE (targetFraction p false) (targetFraction p true) :=
    QProb.le_of_same_den rfl p.ordered
  have high := actual_cell p model fit true
  have low := actual_cell p model fit false
  have heavier := QProb.le_congr (QProb.equiv_symm low) (QProb.equiv_symm high)
    (QProb.mul_le_mul (QProb.le_refl a) qOrder)
  have targetLive : 0 < p.heavy := Nat.lt_of_lt_of_le p.lightPositive p.ordered
  have aLive : 0 < (QProb.mul a (targetFraction p true)).num := Nat.mul_pos fit.supported targetLive
  have bLive : 0 < (QProb.mul b (targetFraction p true)).num := Nat.mul_pos (rate_positive p) targetLive
  have highLive := (QProb.equiv_num_pos_iff high).mpr aLive
  have bHeavy := promise_cell p true
  have actualCap := twoBitGeometryCap_congr high (actual_rejection model) highLive aLive
  have promiseCap := twoBitGeometryCap_congr bHeavy (promise_rejection p)
    bLive (acceptedCell_live p)
  have monotone := cap_antitone p b a fit.rate unit bLive aLive
  have cap (z : Z) (listed : z ∈ model.grid.cells) : QProb.LE (model.seed.pmf z) (seedMass p) := by
    have raw := model.twoBit_nonuniform_seed_cap heavier highLive z listed
    have better := QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) actualCap raw) monotone
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans promiseCap (seed_cap_exact p)) better
  exact (ExactLog.le_congr (ExactLog.equiv_symm (bitLaw_entropy (seedMass p) (seedMass_bounded p)))
    (ExactLog.equiv_refl _)).mp (model.binaryEntropy_cap_le_cost (seedMass p) (seedMass_bounded p) cap)

/-- Compatibility form of the optimality statement at the achieved
rate. The same lower bound already holds throughout the at-least class. -/
theorem witness_sharp_at_rate {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (fit : Code.TargetFeasible code model (target p) (acceptedRate p))
    (_rate : QProb.Equiv (model.proposal.probVal code.accept) (acceptedRate p)) :
    ExactLog.LE (witness p).cost model.cost :=
  witness_sharp p model fit

end Thesis.Probability.Distros.SharedSeedAcceptance.NonuniformTwoBit
