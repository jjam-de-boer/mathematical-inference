import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedOddsProduct
import Thesis.Probability.Distros.SharedSeedNonuniformLedger
import Thesis.Probability.Distros.SharedSeedDirectedTransfer

/-!
# Correct a product proposal to a declared rational target

Use the original odds kernel on one favoured label. Each other
label deterministically supplies the deficit between its desired
accepted count and the count supplied by that product. Cross
multiplication on the two original ticket denominators keeps this
construction exact even when the target repeats labels or has
zero-weight entries. Positivity and the deficit inequalities are
proved for the odds scale before using the feasibility theorem.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance targetProductWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (target : Distro (Word n))
    (center : Word n) (odds : Fin n → QProb) (listed : center ∈ code.grid.cells)

private def kernel := code.oddsProduct center odds listed

/-- The selected independent product before adding the corrections. -/
def targetProductComponent : FiniteProbRecord (Word n) :=
  (code.kernel center odds listed).component center

private def count (word : Word n) : Nat :=
  eventMass (code.targetProductComponent center odds listed).atoms (singletonEvent word)

private def fill (word : Word n) : Nat :=
  code.count center odds listed center * (target.pmf word).num -
    (target.pmf center).num * code.count center odds listed word

/-- The desired count at each accepted word can pay for its share of
the favoured product. The condition uses only original ticket counts. -/
def TargetProductFits : Prop :=
  ∀ word ∈ code.grid.cells,
    (target.pmf center).num * code.count center odds listed word ≤
      code.count center odds listed center * (target.pmf word).num

private def atoms : List (Word n × Nat) :=
  (center,(target.pmf center).num * (code.targetProductComponent center odds listed).den) ::
    FiniteRecordCatalogue.weightedAtoms code.grid.cells (code.fill target center odds listed)

/-- The normalized count on the combined product and correction labels. -/
def targetProductDen : Nat := totalMass (code.atoms target center odds listed)

private theorem den_pos (centerLive : 0 < (target.pmf center).num) : 0 < code.targetProductDen target center odds listed :=
  Nat.lt_of_lt_of_le (Nat.mul_pos centerLive (code.targetProductComponent center odds listed).den_pos)
    (Nat.le_add_right _ _)

variable (centerLive : 0 < (target.pmf center).num)

private def seed : Distro (Word n) := ⟨{
  atoms := code.atoms target center odds listed
  den := code.targetProductDen target center odds listed
  den_pos := code.den_pos target center odds listed centerLive
  total_mass := rfl
}⟩

/-- Same independent coordinate instructions as the uniform corrected
product. Only the rational seed weights change. -/
def targetProduct : Protocol (Word n) n :=
  { code.kernel center odds listed with
    seed := code.seed target center odds listed centerLive
    support := fun atom present _ => by
      rcases List.mem_cons.mp present with rfl | inPatches
      · exact listed
      · obtain ⟨word,inside,rfl⟩ := List.mem_map.mp inPatches
        exact inside }

theorem targetProduct_component (word : Word n) :
    (code.targetProduct target center odds listed centerLive).component word =
      (code.kernel center odds listed).component word := rfl

/-- Per-label seed mass on the common correction denominator. -/
theorem targetProduct_seed_pmf (word : Word n) (inside : word ∈ code.grid.cells) :
    (code.targetProduct target center odds listed centerLive).seed.pmf word =
      ⟨(if word = center then (target.pmf center).num*(code.targetProductComponent center odds listed).den else 0)
          + code.fill target center odds listed word,
        code.targetProductDen target center odds listed,
        code.den_pos target center odds listed centerLive⟩ := by
  have raw := FiniteRecordCatalogue.eventMass_weightedAtoms_singleton code.grid.cells
    code.grid.distinct (code.fill target center odds listed) word
  rw [if_pos inside] at raw
  unfold targetProduct seed atoms Distro.pmf
  change (⟨eventMass ((center,(target.pmf center).num*(code.targetProductComponent center odds listed).den) ::
    FiniteRecordCatalogue.weightedAtoms code.grid.cells (code.fill target center odds listed))
    (singletonEvent word),_,_⟩ : QProb) = _
  rw [eventMass, raw]
  by_cases same : word = center
  · subst word
    simp only [singletonEvent,decide_true,if_true]
    rfl
  · simp only [singletonEvent,decide_eq_false (Ne.symm same),Bool.false_eq_true,if_false,if_neg same,Nat.zero_add]

private theorem selected_component (z : Word n) (apart : z ≠ center) (event : Event (Word n)) :
    QProb.Equiv (((code.targetProduct target center odds listed centerLive).component z).probVal event)
      (if event z then QProb.one else QProb.zero) := by
  let W := code.targetProduct target center odds listed centerLive
  let deterministic := Protocol.deterministic W.seed W.grid W.support id
  have same : W.component z = deterministic.component z := by
    unfold Protocol.component
    apply congrArg (FiniteProduct.record n (fun _ => Bool))
    funext i
    have bias : W.chance z i = deterministic.chance z i := by
      simp only [W,deterministic,targetProduct,kernel,oddsProduct,correctedProduct,Protocol.deterministic,if_neg apart,id_eq]
      rfl
    simp only [bias]
  change QProb.Equiv ((W.component z).probVal event) _
  rw [same]
  exact Protocol.deterministic_component W.seed W.grid W.support id z event

/-- Each accepted singleton is formed from its cross-multiplied raw
product count plus its own nonnegative correction. Thus the raw
accepted mass is proportional to the prescribed target numerator. -/
theorem targetProduct_accepted_cell (fits : code.TargetProductFits target center odds listed)
    (word : Word n) (inside : word ∈ code.grid.cells) :
    QProb.Equiv ((code.targetProduct target center odds listed centerLive).proposal.probVal (singletonEvent word))
      ⟨code.count center odds listed center * (target.pmf word).num,
        code.targetProductDen target center odds listed,code.den_pos target center odds listed centerLive⟩ := by
  let model := code.targetProduct target center odds listed centerLive
  let R := code.targetProductComponent center odds listed
  let den := code.targetProductDen target center odds listed
  let live := code.den_pos target center odds listed centerLive
  let raw := (target.pmf center).num * code.count center odds listed word
  let patch := code.fill target center odds listed word
  let rawProb : QProb := ⟨raw,den,live⟩
  let patchProb : QProb := ⟨patch,den,live⟩
  let fromProduct := fun z => if z = center then rawProb else QProb.zero
  let fromPatch := fun z => if z = word then patchProb else QProb.zero
  have zeroFill : code.fill target center odds listed center = 0 := by
    unfold fill
    rw [Nat.mul_comm ((target.pmf center).num),Nat.sub_self]
  have point (z : Word n) (inGrid : z ∈ code.grid.cells) :
      QProb.Equiv (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word)))
        (QProb.add (fromProduct z) (fromPatch z)) := by
    rw [show model.seed.pmf z = _ from code.targetProduct_seed_pmf target center odds listed centerLive z inGrid]
    by_cases active : z = center
    · subst z
      have patchZero : QProb.Equiv (fromPatch center) QProb.zero := by
        by_cases same : center = word
        · subst word
          simp only [fromPatch,patchProb,patch,if_true,zeroFill,QProb.Equiv,QProb.zero,Nat.zero_mul]
        · simpa only [fromPatch,if_neg same] using QProb.equiv_refl QProb.zero
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) patchZero)
        (QProb.add_zero _)))
      simp only [if_true,zeroFill,Nat.add_zero,fromProduct]
      change (((target.pmf center).num*R.den) * code.count center odds listed word)*den = raw*(den*R.den)
      unfold raw
      ac_rfl
    · have copy := code.selected_component target center odds listed centerLive z active (singletonEvent word)
      refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) copy) ?_
      rw [show fromProduct z = QProb.zero from if_neg active]
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
      by_cases copied : z = word
      · subst z
        simp only [singletonEvent,decide_true,if_neg active,if_true,Nat.zero_add,fromPatch]
        exact QProb.mul_one _
      · simp only [singletonEvent,decide_eq_false copied,Bool.false_eq_true,if_false,
          fromPatch,if_neg copied,QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  have tally := QProb.equiv_trans (model.proposal_event (singletonEvent word))
    (qprob_listSum_map_congr_on_mem code.grid.cells _ _ point)
  have both := QProb.equiv_trans (QProb.listSum_map_add code.grid.cells fromProduct fromPatch)
    (QProb.add_congr (selected_seed_sum code.grid.cells code.grid.distinct center listed rawProb)
      (selected_seed_sum code.grid.cells code.grid.distinct word inside patchProb))
  have finished : raw+patch = code.count center odds listed center*(target.pmf word).num :=
    (Nat.add_comm raw patch).trans (Nat.sub_add_cancel (fits word inside))
  exact QProb.equiv_trans tally (QProb.equiv_trans both (by
    change (raw*den+patch*den)*den = code.count center odds listed center*(target.pmf word).num*(den*den)
    rw [← Nat.add_mul,finished,Nat.mul_assoc]))

private theorem accepted_count :
    eventMass (code.targetProductComponent center odds listed).atoms code.accept =
      (code.grid.cells.map (code.count center odds listed)).sum := by
  let R := code.targetProductComponent center odds listed
  have sliced := R.probVal_membership_equiv_listSum code.grid.cells code.grid.distinct
  have recorded := QProb.listSum_mk_same_den R.den R.den_pos (code.grid.cells.map (code.count center odds listed))
  rw [List.map_map] at recorded
  have raw : QProb.Equiv (R.probVal code.accept)
      ⟨(code.grid.cells.map (code.count center odds listed)).sum,R.den,R.den_pos⟩ :=
    QProb.equiv_trans sliced recorded
  exact Nat.eq_of_mul_eq_mul_right R.den_pos raw

private theorem sum_scale (cells : List A) (f : A → Nat) (k : Nat) :
    (cells.map fun word => k*f word).sum = k*(cells.map f).sum := by
  induction cells with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.mul_zero]
  | cons word tail ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

/-- The probability normalization is the desired accepted count plus
the favoured product's rejected count multiplied by the target
centre count. The equality needs every deterministic correction to
be a nonnegative difference on that same count scale. -/
theorem targetProductDen_closed (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed) :
    let R := code.targetProductComponent center odds listed
    code.targetProductDen target center odds listed =
      code.count center odds listed center * target.record.den +
        (target.pmf center).num * eventMass R.atoms (complement code.accept) := by
  intro R
  let M := code.count center odds listed center
  let H := (target.pmf center).num
  let patch := code.fill target center odds listed
  let mass := code.count center odds listed
  let ticket := fun w => (target.pmf w).num
  have tally (cells : List (Word n)) (subset : ∀ w ∈ cells, w ∈ code.grid.cells) :
      (cells.map patch).sum + (cells.map fun w => H*mass w).sum = (cells.map fun w => M*ticket w).sum := by
    induction cells with
    | nil => rfl
    | cons word rest ih =>
      have first : patch word+H*mass word = M*ticket word :=
        Nat.sub_add_cancel (fits word (subset word List.mem_cons_self))
      have later := ih (fun w here => subset w (List.mem_cons_of_mem _ here))
      simp only [List.map_cons,List.sum_cons]
      omega
  have fills := tally code.grid.cells (fun _ here => here)
  rw [sum_scale,sum_scale,target.pmf_grid_numerator_sum code.grid targetSupport] at fills
  have split := (eventMass_add_complement R.atoms code.accept).trans R.total_mass
  change eventMass R.atoms code.accept + eventMass R.atoms (complement code.accept) = R.den at split
  rw [show eventMass R.atoms code.accept = _ from code.accepted_count center odds listed] at split
  have weighted := congrArg (H*·) split
  change H*((code.grid.cells.map mass).sum+eventMass R.atoms (complement code.accept)) = H*R.den at weighted
  rw [Nat.mul_add] at weighted
  change H*R.den+totalMass (FiniteRecordCatalogue.weightedAtoms code.grid.cells patch) =
    M*target.record.den + H*eventMass R.atoms (complement code.accept)
  rw [FiniteRecordCatalogue.totalMass_weightedAtoms]
  omega

/-- Acceptance count for the nonuniform corrected product. -/
def targetProductRate : QProb :=
  ⟨code.count center odds listed center * target.record.den,code.targetProductDen target center odds listed,
    code.den_pos target center odds listed centerLive⟩

theorem targetProduct_rate (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed) :
    QProb.Equiv ((code.targetProduct target center odds listed centerLive).proposal.probVal code.accept)
      (code.targetProductRate target center odds listed centerLive) := by
  let R := (code.targetProduct target center odds listed centerLive).proposal
  let M := code.count center odds listed center
  let den := code.targetProductDen target center odds listed
  let live := code.den_pos target center odds listed centerLive
  let masses := R.probVal_membership_equiv_listSum code.grid.cells code.grid.distinct
  have cells := qprob_listSum_map_congr_on_mem code.grid.cells (fun w => R.probVal (singletonEvent w))
    (fun w => (⟨M*(target.pmf w).num,den,live⟩ : QProb))
    (code.targetProduct_accepted_cell target center odds listed centerLive fits)
  have counts := QProb.listSum_mk_same_den den live (code.grid.cells.map (fun w => M*(target.pmf w).num))
  rw [List.map_map,sum_scale,target.pmf_grid_numerator_sum code.grid targetSupport] at counts
  exact QProb.equiv_trans masses (QProb.equiv_trans cells counts)

/-- The corrected proposal has exactly the declared conditioned law
as soon as the chosen raw centre cell has positive mass. Every
unlisted word has zero conditional probability on both sides. -/
theorem targetProduct_feasible (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed)
    (modeLive : 0 < code.count center odds listed center) :
    code.TargetFeasible (code.targetProduct target center odds listed centerLive) target
      (code.targetProductRate target center odds listed centerLive) := by
  let W := code.targetProduct target center odds listed centerLive
  let a := W.proposal.probVal code.accept
  let rate := code.targetProductRate target center odds listed centerLive
  have liveRate : 0 < rate.num := Nat.mul_pos modeLive target.record.den_pos
  have exactRate := code.targetProduct_rate target center odds listed centerLive targetSupport fits
  have supported : W.proposal.EventPositive code.accept := (QProb.equiv_num_pos_iff exactRate).mpr liveRate
  refine ⟨supported,QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm exactRate) (QProb.le_refl _),?_⟩
  apply Distro.sameLaw_of_pmf
  intro word
  let event := singletonEvent word
  have equation := W.proposal.conditionOn_probVal code.accept event supported
  by_cases inside : word ∈ code.grid.cells
  · have meets : (fun w => code.accept w && event w) = event := by
      funext w
      by_cases same : w = word
      · subst w
        simp only [event,singletonEvent,(code.accepts_iff word).mpr inside,Bool.true_and]
      · simp only [event,singletonEvent,decide_eq_false same,Bool.and_false]
    rw [meets] at equation
    refine QProb.equiv_trans equation (QProb.equiv_trans (QProb.div_congr
      (code.targetProduct_accepted_cell target center odds listed centerLive fits word inside) exactRate supported liveRate) ?_)
    have shape : QProb.Equiv (⟨code.count center odds listed center*(target.pmf word).num,rate.den,rate.den_pos⟩ : QProb)
        (QProb.mul (target.pmf word) rate) := by
      change (code.count center odds listed center*(target.pmf word).num)*(target.record.den*rate.den) =
        ((target.pmf word).num*(code.count center odds listed center*target.record.den))*rate.den
      ac_rfl
    refine QProb.equiv_trans (QProb.div_congr shape (QProb.equiv_refl _) liveRate liveRate) ?_
    simp only [QProb.Equiv,QProb.div,QProb.mul]
    ac_rfl
  · have meets : (fun w => code.accept w && event w) = (fun _ => false) := by
      funext w
      by_cases same : w = word
      · subst w
        have no : code.accept word = false := Bool.eq_false_iff.mpr (fun yes => inside ((code.accepts_iff word).mp yes))
        simp only [no,Bool.false_and]
      · simp only [event,singletonEvent,decide_eq_false same,Bool.and_false]
    rw [meets] at equation
    have targetZero := target.pmf_zero_of_almostSure_ne word (fun atom member weight eq =>
      inside (eq ▸ targetSupport atom member weight))
    have noMass : QProb.Equiv (QProb.div QProb.zero a supported) QProb.zero := by
      simp only [QProb.Equiv,QProb.div,QProb.zero,Nat.zero_mul]
    exact QProb.equiv_trans equation (QProb.equiv_trans (QProb.div_congr W.proposal.probVal_false
      (QProb.equiv_refl a) supported supported) (QProb.equiv_trans noMass (QProb.equiv_symm targetZero)))

/-- The selected word is supported in its own product for arbitrary
finite odds. In particular zero odds retain deterministic bits. -/
theorem targetProduct_center_positive :
    0 < code.count center odds listed center := by
  let W := code.kernel center odds listed
  change (W.component center).EventPositive (singletonEvent center)
  apply (W.component_word_positive center center).mpr
  intro i
  have chance : W.chance center i = oddsBias (center i) (odds i) := by
    simp only [W,kernel,oddsProduct,correctedProduct,if_true]
    rfl
  cases h : center i
  · have positive := (QProb.equiv_num_pos_iff
      (bitLaw_pmf_false (W.chance center i) (W.bounded center i))).mpr
    apply positive
    rw [chance,h]
    change 0 < (odds i).num+(odds i).den-(odds i).num
    rw [Nat.add_comm,Nat.add_sub_cancel]
    exact (odds i).den_pos
  · have positive := (QProb.equiv_num_pos_iff
      (bitLaw_pmf_true (W.chance center i) (W.bounded center i))).mpr
    apply positive
    rw [chance,h]
    exact (odds i).den_pos

/-- At sufficiently small coordinate odds each other accepted cell
can supply its deterministic correction. The target's own ticket
denominator gives the lower bound on every positive cell. -/
theorem targetProduct_fits_of_small (positive : target.GridPositive code.grid)
    (separated : Distance.SeparatedAt code 2)
    (small : ∀ i, QProb.LT (odds i) QProb.one)
    (cap : ∀ i, QProb.LE (odds i) ⟨1,target.record.den,target.record.den_pos⟩) :
    code.TargetProductFits target center odds listed := by
  let R := code.targetProductComponent center odds listed
  let fixed := R.probVal (singletonEvent center)
  let bound : QProb := ⟨1,target.record.den,target.record.den_pos⟩
  have unit : QProb.LE bound QProb.one := by
    change 1*1 ≤ 1*target.record.den
    simpa only [Nat.one_mul] using target.record.den_pos
  intro word inside
  by_cases same : word = center
  · subst word
    exact Nat.le_of_eq (Nat.mul_comm _ _)
  have length := separated center listed word inside (Ne.symm same)
  have tail := Distance.oddsOn_le_power odds bound unit cap 1 (Distance.differences center word)
    (Nat.le_trans (by decide : 1 ≤ 2) length)
  have projected : QProb.LE (oddsMonomial center odds word) bound :=
    QProb.le_congr (QProb.equiv_symm (Distance.oddsMonomial_support center word odds))
      (QProb.mul_one _) tail
  have chance := code.oddsProduct_word_likelihood center odds listed small word
  have dominates : QProb.LE (R.probVal (singletonEvent word)) (QProb.mul fixed bound) :=
    QProb.le_congr (QProb.equiv_symm chance) (QProb.equiv_refl _)
      (QProb.mul_le_mul (QProb.le_refl fixed) projected)
  have site : QProb.LE bound (target.pmf word) :=
    QProb.le_of_same_den rfl (positive word inside)
  have modeUnit := target.record.probVal_le_one (singletonEvent center)
  have weighted := QProb.mul_le_mul modeUnit dominates
  have next := QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) weighted)
    (QProb.mul_le_mul (QProb.le_refl fixed) site)
  have cleared : ((target.pmf center).num * code.count center odds listed word) *
      (R.den*target.record.den) ≤ (code.count center odds listed center*(target.pmf word).num) *
      (R.den*target.record.den) := by
    change (target.pmf center).num * code.count center odds listed word *
      (R.den*target.record.den) ≤ (code.count center odds listed center*(target.pmf word).num) *
      (target.record.den*R.den) at next
    simpa only [Nat.mul_comm R.den target.record.den] using next
  exact Nat.le_of_mul_le_mul_right cleared (Nat.mul_pos R.den_pos target.record.den_pos)

/-- The calibrated rejection polynomial for a nonuniform target is
the uniform odds map evaluated at N times the target centre mass
times the rejection odds sum. This identity allows the same rational
mesh theorem to handle the uniform and nonuniform proposals. -/
theorem targetProduct_rejection_odds (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed) (small : ∀ i, QProb.LT (odds i) QProb.one) :
    let W := code.targetProduct target center odds listed centerLive
    let B := oddsEventSum center odds (complement code.accept)
    let weighted := QProb.mul (QProb.scale code.grid.cells.length (target.pmf center)) B
    QProb.Equiv (code.rejection W) (code.oddsMixtureRejection weighted) := by
  intro W B weight
  let R := code.targetProductComponent center odds listed
  let D := target.record.den
  let N := code.grid.cells.length
  let H := (target.pmf center).num
  let M := code.count center odds listed center
  let J := eventMass R.atoms (complement code.accept)
  let den := code.targetProductDen target center odds listed
  have normalized : den = M*D+H*J := code.targetProductDen_closed target center odds listed targetSupport fits
  have p := code.targetProduct_rate target center odds listed centerLive targetSupport fits
  let P := W.proposal
  have split := (eventMass_add_complement P.atoms code.accept).trans P.total_mass
  change eventMass P.atoms code.accept + eventMass P.atoms (complement code.accept) = P.den at split
  have cross := congrArg (·*den) split
  change (eventMass P.atoms code.accept+eventMass P.atoms (complement code.accept))*den = P.den*den at cross
  change eventMass P.atoms code.accept * den = (M*D)*P.den at p
  have full : P.den*den = (M*D)*P.den + (H*J)*P.den := by
    rw [normalized,Nat.mul_add]
    ac_rfl
  rw [Nat.add_mul,p,full] at cross
  have counted : QProb.Equiv (code.rejection W) ⟨H*J,den,code.den_pos target center odds listed centerLive⟩ :=
    Nat.add_left_cancel cross
  have oddsLaw := code.oddsProduct_event_likelihood center odds listed small (complement code.accept)
  change J*(R.den*B.den) = (M*B.num)*R.den at oddsLaw
  have single : J*B.den = M*B.num := by
    apply Nat.eq_of_mul_eq_mul_right R.den_pos
    simpa only [Nat.mul_assoc,Nat.mul_comm B.den R.den] using oddsLaw
  refine QProb.equiv_trans counted ?_
  change (H*J)*(N*(D*B.den)+(N*H)*B.num) = ((N*H)*B.num)*den
  simp only [normalized,Nat.mul_add]
  congr 1
  · calc
      _ = (N*H*D)*(J*B.den) := by ac_rfl
      _ = _ := by rw [single]; ac_rfl
  · ac_rfl

/-- The portion of an output cell supplied by the single biased
seed. Corrections elsewhere are deterministic, so this is precisely
the nonlocal contribution away from the centre. -/
def targetProductContribution (word : Word n) : QProb :=
  ⟨(target.pmf center).num * code.count center odds listed word,
    code.targetProductDen target center odds listed,
    code.den_pos target center odds listed centerLive⟩

/-- At every other accepted word, the proposal replaces exactly this
much deterministic seed mass by outputs from the centre. -/
theorem targetProduct_seed_add_contribution
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed)
    (word : Word n) (inside : word ∈ code.grid.cells) (apart : word ≠ center) :
    let W := code.targetProduct target center odds listed centerLive
    QProb.Equiv (QProb.add (W.seed.pmf word) (code.targetProductContribution target center odds listed centerLive word))
      (QProb.mul (W.proposal.probVal code.accept) (target.pmf word)) := by
  intro W
  let k := code.count center odds listed center
  let A := target.record.den
  let H := (target.pmf center).num
  let y := (target.pmf word).num
  let c := code.count center odds listed word
  let D := code.targetProductDen target center odds listed
  let live := code.den_pos target center odds listed centerLive
  refine QProb.equiv_trans ?_ (QProb.mul_congr
    (QProb.equiv_symm (code.targetProduct_rate target center odds listed centerLive targetSupport fits)) (QProb.equiv_refl _))
  change QProb.Equiv (QProb.add ((code.targetProduct target center odds listed centerLive).seed.pmf word)
    ⟨H*c,D,live⟩) (QProb.mul (code.targetProductRate target center odds listed centerLive) (target.pmf word))
  rw [code.targetProduct_seed_pmf target center odds listed centerLive word inside]
  simp only [if_neg apart,Nat.zero_add]
  refine QProb.equiv_trans (QProb.add_mk_same_den D live _ _) ?_
  change ((k*y-H*c)+H*c)*(D*A) = ((k*A)*y)*D
  rw [Nat.sub_add_cancel (fits word inside)]
  change (k*y)*(D*A) = ((k*A)*y)*D
  ac_rfl

/-- The weighted output mass is the calibrated accepted centre mass
times the monomial of its flipped coordinates. This is the exact
coefficient to use before taking logarithms or asymptotic bounds. -/
theorem targetProduct_contribution_monomial
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed)
    (small : ∀ i, QProb.LT (odds i) QProb.one) (word : Word n) :
    let W := code.targetProduct target center odds listed centerLive
    QProb.Equiv (code.targetProductContribution target center odds listed centerLive word)
      (QProb.mul (QProb.mul (W.proposal.probVal code.accept) (target.pmf center)) (oddsMonomial center odds word)) := by
  intro W
  let R := code.targetProductComponent center odds listed
  let b := oddsMonomial center odds word
  let M := code.count center odds listed center
  let J := code.count center odds listed word
  let D := code.targetProductDen target center odds listed
  let H := (target.pmf center).num
  let A := target.record.den
  have law := code.oddsProduct_word_likelihood center odds listed small word
  change J*(R.den*b.den) = (M*b.num)*R.den at law
  have product : J*b.den = M*b.num := by
    apply Nat.eq_of_mul_eq_mul_right R.den_pos
    simpa only [Nat.mul_assoc,Nat.mul_comm b.den R.den] using law
  refine QProb.equiv_trans ?_ (QProb.mul_congr (QProb.mul_congr
    (QProb.equiv_symm (code.targetProduct_rate target center odds listed centerLive targetSupport fits)) (QProb.equiv_refl _))
    (QProb.equiv_refl _))
  change (H*J)*((D*A)*b.den) = (((M*A)*H)*b.num)*D
  calc
    _ = (H*D*A)*(J*b.den) := by ac_rfl
    _ = _ := by rw [product]; ac_rfl

/-- Actual rejection is the accepted centre mass times the rejected
odds polynomial. The polynomial starts with the sum of the odds
because every single flip is rejected. This form is convenient for
bounding the calibrated odds at a fixed actual rejection. -/
theorem targetProduct_rejection_mul
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (fits : code.TargetProductFits target center odds listed)
    (small : ∀ i, QProb.LT (odds i) QProb.one) :
    let W := code.targetProduct target center odds listed centerLive
    QProb.Equiv (code.rejection W)
      (QProb.mul (QProb.mul (W.proposal.probVal code.accept) (target.pmf center))
        (oddsEventSum center odds (complement code.accept))) := by
  intro W
  let R := W.proposal
  let a := R.probVal code.accept
  let r := code.rejection W
  let B := oddsEventSum center odds (complement code.accept)
  let N := code.grid.cells.length
  let weight := QProb.mul (QProb.scale N (target.pmf center)) B
  let mapped := code.oddsMixtureRejection weight
  have rejection := code.targetProduct_rejection_odds target center odds listed centerLive targetSupport fits small
  have split := (eventMass_add_complement R.atoms code.accept).trans R.total_mass
  change a.num+r.num = R.den at split
  have unit : QProb.LE r QProb.one := R.probVal_le_one (complement code.accept)
  have mappedUnit : QProb.LE mapped QProb.one := by
    change weight.num*1 ≤ 1*(N*weight.den+weight.num)
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_add_left weight.num (N*weight.den)
  have complementEq : QProb.Equiv (otherMass r) (otherMass mapped) :=
    Nat.le_antisymm (otherMass_antitone (Nat.le_of_eq rejection.symm) mappedUnit unit)
      (otherMass_antitone (Nat.le_of_eq rejection) unit mappedUnit)
  have actualAcceptance : QProb.Equiv a (otherMass r) := by
    change a.num*R.den = (R.den-r.num)*R.den
    exact congrArg (·*R.den) (by omega)
  refine QProb.equiv_trans rejection ?_
  refine QProb.equiv_trans ?_ (QProb.mul_congr (QProb.mul_congr
    (QProb.equiv_symm (QProb.equiv_trans actualAcceptance complementEq)) (QProb.equiv_refl _)) (QProb.equiv_refl _))
  let T := target.pmf center
  let den := N*(T.den*B.den)+(N*T.num)*B.num
  change ((N*T.num)*B.num)*((den*T.den)*B.den) =
    (((den-(N*T.num)*B.num)*T.num)*B.num)*den
  change ((N*T.num)*B.num)*((den*T.den)*B.den) =
    ((((N*(T.den*B.den)+(N*T.num)*B.num)-(N*T.num)*B.num)*T.num)*B.num)*den
  rw [Nat.add_sub_cancel]
  ac_rfl

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
