import Thesis.Probability.Distros.SharedSeedTwoBit
import Thesis.Probability.Distros.SharedSeedNonuniformLedger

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

private theorem target_cell {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (fit : Code.TargetFeasible code model (target p) (acceptedRate p))
    (rate : QProb.Equiv (model.proposal.probVal code.accept) (acceptedRate p)) (branch : Bool) :
    QProb.Equiv (model.proposal.probVal (singletonEvent (word branch)))
      (acceptedCell p (if branch then p.heavy else p.light)) := by
  have listed := (code.accepts_iff _).mp (accepted_word branch)
  let expected : QProb := ⟨if branch then p.heavy else p.light,p.heavy+p.light,
    Nat.add_pos_right _ p.lightPositive⟩
  have pmf : QProb.Equiv ((target p).pmf (word branch)) expected := by
    cases branch
    · exact target_pair p true false
    · exact target_pair p false true
  refine QProb.equiv_trans (fit.accepted_pmf code model (word branch) listed)
    (QProb.equiv_trans (QProb.mul_congr rate pmf) ?_)
  have countsTotal : counts p p.heavy + counts p p.light =
      (p.heavy+p.light)*(p.flipDen*p.flipDen) := (Nat.add_mul _ _ _).symm
  change (counts p p.heavy+counts p p.light)*expected.num*total p =
    counts p (if branch then p.heavy else p.light)*(total p*(p.heavy+p.light))
  rw [countsTotal]
  change ((p.heavy+p.light)*(p.flipDen*p.flipDen))*(if branch then p.heavy else p.light)*total p =
    ((if branch then p.heavy else p.light)*(p.flipDen*p.flipDen))*(total p*(p.heavy+p.light))
  ac_rfl

private theorem target_reject {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (rate : QProb.Equiv (model.proposal.probVal code.accept) (acceptedRate p)) :
    QProb.Equiv (model.proposal.probVal (complement (sliceEvent 2 weightOne))) (rejectedMass p) := by
  have coverage := (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  let a := eventMass model.proposal.atoms code.accept
  let m := eventMass model.proposal.atoms (complement code.accept)
  let d := model.proposal.den
  have split : a+m = d := coverage
  have totalSplit : counts p p.heavy+counts p p.light+2*rejectCount p = total p := rfl
  change a*total p = (counts p p.heavy+counts p p.light)*d at rate
  have left := congrArg (· * total p) split
  have right := congrArg (· * d) totalSplit
  change (a+m)*total p = d*total p at left
  change (counts p p.heavy+counts p p.light+2*rejectCount p)*d = total p*d at right
  rw [Nat.add_mul,rate] at left
  rw [Nat.add_mul,Nat.mul_comm (total p) d] at right
  have result := Nat.add_left_cancel (left.trans right.symm)
  rw [← code_slice_accept]
  exact result

/-- At the witness's actual acceptance, every exact-target protocol
costs at least as much seed entropy. The determinant-zero cap applies
to each original seed label, including labels outside the witness's
two-point alphabet. The binary witness attains the cap. -/
theorem witness_sharp_at_rate {Z : Type u} [DecidableEq Z] (model : Protocol Z 2)
    (fit : Code.TargetFeasible code model (target p) (acceptedRate p))
    (rate : QProb.Equiv (model.proposal.probVal code.accept) (acceptedRate p)) :
    ExactLog.LE (witness p).cost model.cost := by
  have high := target_cell p model fit rate true
  have low := target_cell p model fit rate false
  have compared : QProb.LE (acceptedCell p p.light) (acceptedCell p p.heavy) :=
    QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ p.ordered)
  have heaviest := QProb.le_congr (QProb.equiv_symm low) (QProb.equiv_symm high) compared
  have supported := (QProb.equiv_num_pos_iff high).mpr (acceptedCell_live p)
  have rejection := target_reject p model rate
  have exactCap := QProb.equiv_trans
    (twoBitGeometryCap_congr high rejection supported (acceptedCell_live p)) (seed_cap_exact p)
  have cap (z : Z) (inside : z ∈ model.grid.cells) : QProb.LE (model.seed.pmf z) (seedMass p) :=
    QProb.le_congr (QProb.equiv_refl _) exactCap (model.twoBit_nonuniform_seed_cap heaviest supported z inside)
  exact (ExactLog.le_congr (ExactLog.equiv_symm (bitLaw_entropy (seedMass p) (seedMass_bounded p)))
    (ExactLog.equiv_refl _)).mp (model.binaryEntropy_cap_le_cost (seedMass p) (seedMass_bounded p) cap)

end Thesis.Probability.Distros.SharedSeedAcceptance.NonuniformTwoBit
