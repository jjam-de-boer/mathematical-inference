import Thesis.Probability.Distros.SharedSeedNonuniformLedger
import Thesis.Probability.Distros.SharedSeedNonuniformSaving
import Thesis.Probability.Distros.EntropyFibreConditioning
import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedDistanceWitness

/-!
# Near-certain entropy converse for a positive target law

The transfer ledger compares cross entropy with the accepted target
and the rejected mass. Near certainty, a competitive protocol has a
dominant seed for each code word. Other labels have small within-fibre
probabilities and their conditional seed entropy pays for their entire
possible contribution to accepted transfers. The dominant labels'
remaining transfers, and the relative entropy of the modal law, both
have explicit quadratic bounds.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance targetConverseWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
variable {target : Distro (Word n)} {threshold : QProb}

private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private def smallLoss (target : Distro A) : QProb :=
  ⟨1,4*target.record.den*target.record.den,Nat.mul_pos (Nat.mul_pos (by decide) target.record.den_pos) target.record.den_pos⟩

private def probabilityFloor (target : Distro A) : QProb :=
  ⟨1,4*target.record.den,Nat.mul_pos (by decide) target.record.den_pos⟩

private def modalFloor (target : Distro A) : QProb :=
  ⟨1,2*target.record.den,Nat.mul_pos (by decide) target.record.den_pos⟩

private def targetFloor (target : Distro A) : PositiveRatio :=
  ⟨1,target.record.den,Nat.zero_lt_one,target.record.den_pos⟩

/-- Two explicit rational tests of a promised rejection budget. The
first makes the entropy loss of a competitive protocol small enough
to pay for rare labels. The second keeps the modal probabilities away
from zero and makes every retained component's rejection small. -/
def NonuniformNear (target : Distro (Word n)) (budget : QProb) : Prop :=
  QProb.LE (QProb.scale (n+2) budget) (code.grid.continuityThreshold (smallLoss target)) ∧
  QProb.LE (QProb.scale (n+2) budget) ⟨1,8*target.record.den,Nat.mul_pos (by decide) target.record.den_pos⟩

/-- A positive rational radius satisfying both near-certainty tests.
Combining the two denominators by addition avoids a comparison of
rational endpoints when constructing the radius. -/
def nonuniformRejectionRadius (target : Distro (Word n)) : QProb :=
  let continuity := code.grid.continuityThreshold (smallLoss target)
  let safety := 8*target.record.den
  ⟨1,(n+2)*(continuity.den+safety),
    Nat.mul_pos (by omega) (Nat.add_pos_left continuity.den_pos _)⟩

theorem nonuniformNear_of_radius (budget : QProb)
    (small : QProb.LE budget (code.nonuniformRejectionRadius target)) : code.NonuniformNear target budget := by
  let C := (code.grid.continuityThreshold (smallLoss target)).den
  let D := target.record.den
  have limit : budget.num*((n+2)*(C+8*D)) ≤ budget.den := by
    change budget.num*((n+2)*(C+8*D)) ≤ 1*budget.den at small
    simpa only [Nat.one_mul] using small
  have side (m : Nat) (bounded : m ≤ C+8*D) : (n+2)*budget.num*m ≤ budget.den := by
    have widen := Nat.mul_le_mul_left ((n+2)*budget.num) bounded
    apply Nat.le_trans widen
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using limit
  exact ⟨by
    change (n+2)*budget.num*C ≤ 1*budget.den
    simpa only [Nat.one_mul] using side C (Nat.le_add_right _ _),
    by
      change (n+2)*budget.num*(8*D) ≤ 1*budget.den
      simpa only [Nat.one_mul] using side (8*D) (Nat.le_add_left _ _)⟩

private theorem targetFloor_le (target : Distro (Word n)) (word : Word n) (live : 0 < (target.pmf word).num) :
    QProb.LE (targetFloor target).toQProb (target.pmf word) :=
  QProb.le_of_same_den rfl live

private theorem floor_compare (target : Distro A) :
    QProb.LE (smallLoss target) (probabilityFloor target) := by
  change 1*(4*target.record.den) ≤ 1*(4*target.record.den*target.record.den)
  simp only [Nat.one_mul]
  exact Nat.le_mul_of_pos_right _ target.record.den_pos

private theorem modal_lower (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (word : Word n) (live : 0 < (target.pmf word).num) :
    QProb.LE (modalFloor target) (code.modalMass model word) := by
  let D := target.record.den
  let e := QProb.scale (n+2) budget
  let f := modalFloor target
  have enough : QProb.LE e f := QProb.le_trans near.2 (by
    change 1*(2*D) ≤ 1*(8*D)
    simp only [Nat.one_mul]
    exact Nat.mul_le_mul_right _ (by decide))
  have raw := QProb.le_trans (fit.modal_close code model word).2
    (QProb.add_le_add (QProb.le_refl _) (QProb.le_trans (QProb.scale_le_scale (n+2) actual) enough))
  have doubled : QProb.Equiv (QProb.add f f) (targetFloor target).toQProb := by
    change (1*(2*D)+1*(2*D))*D = 1*((2*D)*(2*D))
    simp only [Nat.one_mul,← Nat.two_mul,Nat.mul_assoc]
    ac_rfl
  exact le_cancel_common (QProb.le_congr (QProb.equiv_symm doubled) (QProb.equiv_refl _)
    (QProb.le_trans (targetFloor_le target word live) raw))

/-- A competitive seed law leaves only the supplied continuity
tolerance outside the chosen modal labels. The tolerance can be
tightened independently of the asymptotic transfer error. -/
theorem TargetFeasible.outside_le_of_entropy_continuity
    (fit : TargetFeasible code model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (competitive : ExactLog.LE model.cost (target.entropy code.grid targetSupport))
    (tol : QProb) (tolLive : 0 < tol.num)
    (close : QProb.LE (QProb.scale (n+2) (code.rejection model)) (code.grid.continuityThreshold tol)) :
    QProb.LE (code.outsideMass model) tol := by
  let readout := model.seed.map (code.modal model)
  let allowance := ExactLog.ofSignedRatio tol.toSignedRatio
  -- Uniform continuity only supplies the small fixed mass ceiling.
  -- The quadratic error below comes from the transfer and KL estimates.
  have continuity := (target.entropy_uniform_continuity readout code.grid targetSupport (code.modalSupport model)
    tol tolLive
    (fun word _ => QProb.le_trans (fit.modal_close code model word).2 (QProb.add_le_add (QProb.le_refl _) close))
    (fun word _ => QProb.le_trans (fit.modal_close code model word).1 (QProb.add_le_add (QProb.le_refl _) close))).1
  have part : ExactLog.LE (code.modalLoss model) allowance := by
    apply (ExactLog.add_le_add_left_iff _ _ (code.modalEntropy model)).mp
    exact (ExactLog.le_congr (code.modal_entropy_chain model) (ExactLog.equiv_refl _)).mp
      (ExactLog.le_trans competitive continuity)
  have bound := le_trans (code.outsideMass_le_modalLoss model)
    ((le_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio tol.toSignedRatio)).mp (ExactLog.interpret_mono part))
  exact (SignedRatio.toSignedRatio_le_iff _ _).mp ((ofSignedRatio_le_iff _ _).mp bound)

private theorem outside_small (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (competitive : ExactLog.LE model.cost (target.entropy code.grid targetSupport)) :
    QProb.LE (code.outsideMass model) (smallLoss target) :=
  fit.outside_le_of_entropy_continuity code model targetSupport competitive (smallLoss target) Nat.zero_lt_one
    (QProb.le_trans (QProb.scale_le_scale (n+2) actual) near.1)

/-- If the entire nondominant mass is small relative to every modal
fibre, every nondominant label carries the specified conditional
surprisal charge. A smaller conditional cap provides the slack
needed to pay for directed transfers as well as a quadratic KL
error, without charging the dominant labels. -/
theorem TargetFeasible.modalLoss_ge_outside_cap
    (fit : TargetFeasible code model target threshold)
    (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget)
    (positive : target.GridPositive code.grid) (cap : PositiveRatio)
    (outside : QProb.LE (code.outsideMass model) (QProb.mul cap.toQProb (modalFloor target))) :
    ExactLog.LE (ExactLog.scaleRatio (code.outsideMass model) (ExactLog.log cap.inv)) (code.modalLoss model) := by
  let f := code.modal model
  let gate := model.seed.nondominant f model.grid
  -- A discarded label's full mass is bounded by the discarded event.
  -- Every modal fibre has a positive floor, so the declared ceiling
  -- on total discarded mass also bounds the conditional label mass.
  have capBelow (z : Z) (_ : z ∈ model.grid.cells) (selected : gate z = true) :
      QProb.LE (model.seed.pmf z) (QProb.mul cap.toQProb (model.seed.record.probVal (fibreEvidence f (f z)))) := by
    have mass := model.seed.record.probVal_mono (singletonEvent z) gate (fun z' h => by
      change decide (z'=z) = true at h
      rw [of_decide_eq_true h]
      exact selected)
    have fibreMass := model.seed.record.map_probVal f (singletonEvent (f z))
    have plenty := modal_lower code model budget near actual fit (f z) (positive _ (code.modal_in model z))
    exact QProb.le_trans mass (QProb.le_trans outside
      (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_congr (QProb.equiv_refl _) fibreMass)
        (QProb.mul_le_mul (QProb.le_refl _) plenty)))
  exact model.seed.conditionalEntropyMap_ge_gate_score f model.grid code.grid model.support
    (code.modal_in model) gate cap capBelow

private theorem loss_ge_outside_score (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (positive : target.GridPositive code.grid)
    (outside : QProb.LE (code.outsideMass model) (smallLoss target)) :
    ExactLog.LE (ExactLog.scaleRatio (code.outsideMass model) (targetScoreCap target)) (code.modalLoss model) := by
  let cap := targetFloor target
  have tail : QProb.LE (smallLoss target) (QProb.mul cap.toQProb (modalFloor target)) := by
    change 1*(target.record.den*(2*target.record.den)) ≤ (1*1)*(4*target.record.den*target.record.den)
    simp only [Nat.one_mul]
    have wider := Nat.mul_le_mul_right (target.record.den*target.record.den) (show 2 ≤ 4 by decide)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using wider
  exact fit.modalLoss_ge_outside_cap code model budget near actual positive cap (QProb.le_trans outside tail)

private theorem target_dominant_room (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (positive : target.GridPositive code.grid)
    (outside : QProb.LE (code.outsideMass model) (smallLoss target))
    (word : Word n) (inside : word ∈ code.grid.cells) :
    QProb.LE (QProb.add (probabilityFloor target) (code.outsideMass model)) (code.modalMass model word) := by
  let D := target.record.den
  let floor := probabilityFloor target
  have twice : QProb.Equiv (QProb.add floor floor) (modalFloor target) := by
    change (1*(4*D)+1*(4*D))*(2*D) = 1*((4*D)*(4*D))
    simp only [Nat.one_mul,← Nat.two_mul,Nat.mul_assoc]
    ac_rfl
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) twice
      (QProb.add_le_add (QProb.le_refl _) (QProb.le_trans outside (floor_compare target))))
      (modal_lower code model budget near actual fit word (positive word inside))

private theorem transfer_quadratic (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (positive : target.GridPositive code.grid)
    (outside : QProb.LE (code.outsideMass model) (smallLoss target)) :
    QProb.LE (code.transfer model) (QProb.add (code.outsideMass model)
      (QProb.scale (4*target.record.den*(n*n)) (QProb.mul budget budget))) := by
  let D := target.record.den
  let δ := code.rejection model
  let floor := probabilityFloor target
  let cap := QProb.div δ floor Nat.zero_lt_one
  -- Every retained seed has positive room after discarding all the
  -- nondominant mass. Use that floor in the component transfer bound.
  have room := target_dominant_room code model budget near actual fit positive outside
  have strict : QProb.LT (QProb.scale (n+1) cap) QProb.one := by
    let x := (n+1)*(δ.num*(4*D))
    have nearAct := QProb.le_trans (QProb.scale_le_scale (n+2) actual) near.2
    change ((n+2)*δ.num)*(8*D) ≤ 1*δ.den at nearAct
    have enough : 2*x ≤ δ.den := by
      have first := Nat.mul_le_mul_right (δ.num*(8*D)) (show n+1 ≤ n+2 by omega)
      exact Nat.le_trans (show 2*x ≤ ((n+2)*δ.num)*(8*D) from by
        simpa only [x,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show 8 = 2*4 from rfl] using first)
        (by simpa only [Nat.one_mul] using nearAct)
    change x*1 < 1*(δ.den*1)
    have pos := δ.den_pos
    simp only [Nat.one_mul,Nat.mul_one]
    omega
  have estimate := code.transfer_le_of_dominant model floor Nat.zero_lt_one room strict
  have possible : QProb.Equiv (QProb.mul (QProb.scale (n*n) cap) δ)
      (QProb.scale (4*D*(n*n)) (QProb.mul δ δ)) := by
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.div,cap,floor,probabilityFloor,D,Nat.mul_one]
    ac_rfl
  have farther := QProb.scale_le_scale (4*D*(n*n)) (QProb.mul_le_mul actual actual)
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) possible) estimate)
    (QProb.add_le_add (QProb.le_refl _) farther)


/-- A chosen label's mass is close to its prescribed target cell
from below. The error accounts separately for the modal law and for
the discarded labels in that fibre. -/
theorem TargetFeasible.dominant_seed_lower (fit : TargetFeasible code model target threshold)
    (word : Word n) (z : Z)
    (selected : model.seed.dominantLabel (code.modal model) model.grid word = some z) :
    QProb.LE (target.pmf word) (QProb.add (model.seed.pmf z)
      (QProb.add (QProb.scale (n+2) (code.rejection model)) (code.outsideMass model))) := by
  let f := code.modal model
  let lost := model.seed.record.probVal (fibreEvent f (model.seed.nondominant f model.grid) word)
  let e := QProb.scale (n+2) (code.rejection model)
  have split := model.seed.dominantLabel_mass_split f model.grid word
  change model.seed.dominantLabel f model.grid word = some z at selected
  rw [selected] at split
  have estimated : QProb.LE lost (code.outsideMass model) :=
    model.seed.record.probVal_mono _ _ (fun _ present => (Bool.and_eq_true_iff.mp present).2)
  have lower := (fit.modal_close code model word).2
  have both := QProb.add_le_add (QProb.add_le_add (QProb.le_refl (model.seed.pmf z)) estimated) (QProb.le_refl e)
  exact QProb.le_trans lower (QProb.le_congr (QProb.add_congr split (QProb.equiv_refl _))
    (QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))) both)

private theorem local_scale_floor (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (j : Nat) (inside : j ≤ n+2) :
    QProb.LE (QProb.scale j (QProb.div (code.rejection model) (probabilityFloor target) Nat.zero_lt_one)) half := by
  let D := target.record.den
  let r := code.rejection model
  have limit := QProb.le_trans (QProb.scale_le_scale (n+2) actual) near.2
  change ((n+2)*r.num)*(8*D) ≤ 1*r.den at limit
  have widened := Nat.mul_le_mul_right (r.num*(8*D)) inside
  change (j*(r.num*(4*D)))*2 ≤ 1*(r.den*1)
  simp only [Nat.one_mul,Nat.mul_one] at limit ⊢
  calc
    _ = j*(r.num*(8*D)) := by
      change (j*(r.num*(4*D)))*2 = j*(r.num*((4*2)*D))
      ac_rfl
    _ ≤ (n+2)*(r.num*(8*D)) := widened
    _ ≤ _ := by simpa only [Nat.mul_assoc] using limit

/-- At separation k+1, the accepted transfer from dominant labels
is at most a constant times actual rejection to power k+1.
Nondominant labels enter only through their total mass. -/
theorem TargetFeasible.transfer_le_distance (fit : TargetFeasible code model target threshold)
    (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget)
    (positive : target.GridPositive code.grid)
    (outside : QProb.LE (code.outsideMass model) (smallLoss target))
    (k : Nat) (separated : Distance.SeparatedAt code (k+1)) :
    let r := code.rejection model
    QProb.LE (code.transfer model) (QProb.add (code.outsideMass model)
      (QProb.mul (QProb.scale code.grid.cells.length (Distance.oddsPower (QProb.scale (8*target.record.den) r) k)) r)) := by
  intro r
  let floor := probabilityFloor target
  let cap := QProb.div r floor Nat.zero_lt_one
  have raw : QProb.LT (QProb.scale (n+1) cap) QProb.one := by
    let x := QProb.scale (n+1) cap
    have d := x.den_pos
    have tight : x.num*2 ≤ x.den := by
      have bound := local_scale_floor code model budget near actual (n+1) (by omega)
      change x.num*2 ≤ 1*x.den at bound
      simpa only [Nat.one_mul] using bound
    change x.num*1 < 1*x.den
    omega
  have small := local_scale_floor code model budget near actual n (by omega)
  have unit := QProb.le_trans (local_scale_floor code model budget near actual 2 (by omega))
    (show QProb.LE half QProb.one by decide +kernel)
  have transfer := Distance.transfer_le_of_dominant_distance model code k separated floor Nat.zero_lt_one
    (target_dominant_room code model budget near actual fit positive outside) raw small unit
  have capEq : QProb.Equiv (QProb.scale 2 cap) (QProb.scale (8*target.record.den) r) := by
    simp only [QProb.Equiv,QProb.scale,QProb.div,cap,floor,probabilityFloor,Nat.mul_one]
    change (2*(r.num*(4*target.record.den)))*r.den =
      ((2*4)*target.record.den*r.num)*r.den
    ac_rfl
  have powerEq (j : Nat) : QProb.Equiv (Distance.oddsPower (QProb.scale 2 cap) j)
      (Distance.oddsPower (QProb.scale (8*target.record.den) r) j) := by
    induction j with
    | zero => exact QProb.equiv_refl _
    | succ j ih => exact QProb.mul_congr capEq ih
  exact QProb.le_congr (QProb.equiv_refl _)
    (QProb.add_congr (QProb.equiv_refl _) (QProb.mul_congr (QProb.scale_congr _ (powerEq k)) (QProb.equiv_refl _))) transfer

private theorem component_rejection_in_fibre (z : Z) (listed : z ∈ model.grid.cells)
    (word : Word n) (modal : code.modal model z = word) :
    QProb.LE (QProb.mul (model.seed.pmf z) ((model.component z).probVal (complement code.accept)))
      (code.rejectionAt model word) := by
  let event := fibreEvent (fun pair : Z × Word n => code.modal model pair.1)
    (fun pair => !code.accept pair.2) word
  let amount := fun k => QProb.mul (model.seed.pmf k) ((model.component k).probVal (fun w => event (k,w)))
  have read : (fun w => event (z,w)) = complement code.accept := by
    funext w
    simp only [event,fibreEvent,modal,decide_true,Bool.true_and,complement]
  have present := QProb.le_listSum_of_mem (model.grid.cells.map amount) (List.mem_map_of_mem listed)
  have shape := model.tagged_event event
  exact QProb.le_congr (QProb.mul_congr (QProb.equiv_refl _) (by rw [read]; exact QProb.equiv_refl _))
    (QProb.equiv_symm shape) present

set_option maxHeartbeats 1300000 in
/-- Each controlled fibre has a chosen seed whose weighted modal
mass stays near the target mass. Its total odds times that weighted
mass is paid by single-flip rejection in this very fibre, so a
small off-centre rejection allocation also limits its transfers. -/
theorem TargetFeasible.dominant_local_bounds (fit : TargetFeasible code model target threshold)
    (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget)
    (positive : target.GridPositive code.grid)
    (outside : QProb.LE (code.outsideMass model) (smallLoss target))
    (word : Word n) (inside : word ∈ code.grid.cells) :
    ∃ z ∈ model.grid.cells,
      model.modalWord z = word ∧ model.seed.dominantLabel (code.modal model) model.grid word = some z ∧
        let r := code.rejection model
        let odds := Distance.oddsTotal (model.flipOdds z)
        let m := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word))
        QProb.LE odds (QProb.scale (8*target.record.den) r) ∧
        QProb.LE (QProb.mul m odds) (code.rejectionAt model word) ∧
        QProb.LE (target.pmf word) (QProb.add m (QProb.add (QProb.scale (8*target.record.den) r)
          (QProb.add (QProb.scale (n+2) r) (code.outsideMass model)))) ∧
        QProb.LE m (QProb.add (target.pmf word) (QProb.scale (n+2) r)) := by
  let floor := probabilityFloor target
  let r := code.rejection model
  let cap := QProb.div r floor Nat.zero_lt_one
  have room := target_dominant_room code model budget near actual fit positive outside
  obtain ⟨z,member,modal,selected,_⟩ := code.exists_dominant_of_room model word floor Nat.zero_lt_one (room word inside)
  have raw : QProb.LT (QProb.scale (n+1) cap) QProb.one := by
    let x := QProb.scale (n+1) cap
    have d := x.den_pos
    have tight : x.num*2 ≤ x.den := by
      have bound := local_scale_floor code model budget near actual (n+1) (by omega)
      change x.num*2 ≤ 1*x.den at bound
      simpa only [Nat.one_mul] using bound
    change x.num*1 < 1*x.den
    omega
  have keep : complement (model.seed.nondominant (code.modal model) model.grid) z = true := by
    change (!decide (model.seed.dominantLabel (code.modal model) model.grid (code.modal model z) ≠ some z)) = true
    rw [modal,selected]
    simp
  obtain ⟨good,rejectionCap⟩ := code.dominant_component_control model floor Nat.zero_lt_one room raw z member keep
  have mode : model.modalWord z = word := by
    have shape : code.modal model z = model.modalWord z := by
      simp only [Code.modal,Protocol.acceptedMode,good,if_true]
    exact shape.symm.trans modal
  let R := model.component z
  let p := model.seed.pmf z
  let odds := Distance.oddsTotal (model.flipOdds z)
  let m := QProb.mul p (R.probVal (singletonEvent word))
  let C := QProb.scale (8*target.record.den) r
  let miss := R.probVal (complement (singletonEvent word))
  have capShape : QProb.Equiv (QProb.scale 2 cap) C := by
    simp only [C,cap,floor,probabilityFloor,QProb.Equiv,QProb.scale,QProb.div,Nat.mul_one]
    change (2*(r.num*(4*target.record.den)))*r.den =
      ((2*4)*target.record.den*r.num)*r.den
    ac_rfl
  have oddsBound : QProb.LE odds C :=
    QProb.le_trans (Distance.modal_odds_le_twice_rejection model z code good cap
      (local_scale_floor code model budget near actual n (by omega)) rejectionCap)
      (QProb.le_congr (QProb.equiv_refl _) capShape (QProb.scale_le_scale 2 rejectionCap))
  have weight := model.singleFlip_sum_le_rejection z code.accept code.flip_rejected good
  rw [mode] at weight
  have paid : QProb.LE (QProb.mul m odds) (code.rejectionAt model word) :=
    QProb.le_trans (QProb.le_congr (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.equiv_refl _)
      (QProb.mul_le_mul (QProb.le_refl p) weight)) (component_rejection_in_fibre code model z member word modal)
  have split : complement (singletonEvent word) = (fun w => decide (w ≠ word)) := by
    funext w
    by_cases same : w = word <;> simp [same,complement,singletonEvent]
  have missBound : QProb.LE miss C := by
    have bare := modalError_le_oddsTotal model z
    rw [mode] at bare
    exact QProb.le_trans (by simpa only [miss,split] using bare) oddsBound
  have normal : QProb.Equiv (QProb.add (R.probVal (singletonEvent word)) miss) QProb.one := by
    have sum : (R.probVal (singletonEvent word)).num+miss.num = R.den :=
      (eventMass_add_complement R.atoms (singletonEvent word)).trans R.total_mass
    refine QProb.equiv_trans (QProb.add_mk_same_den R.den R.den_pos _ _) ?_
    change ((R.probVal (singletonEvent word)).num+miss.num)*1 = 1*R.den
    rw [sum,Nat.mul_one,Nat.one_mul]
  have pUnit := model.seed.record.probVal_le_one (singletonEvent z)
  have pBound : QProb.LE p (QProb.add m C) := by
    have covered := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_one p))
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl p) (QProb.equiv_symm normal)) (QProb.mul_add_distrib _ _ _))
    exact QProb.le_congr (QProb.equiv_symm covered) (QProb.add_congr (QProb.equiv_refl _) (QProb.one_mul _))
      (QProb.add_le_add (QProb.le_refl m) (QProb.mul_le_mul pUnit missBound))
  have seedLower := fit.dominant_seed_lower code model word z selected
  have mLower := QProb.le_trans seedLower (QProb.add_le_add pBound (QProb.le_refl _))
  have seedUpper : QProb.LE p (code.modalMass model word) := by
    have preimageBound := model.seed.record.probVal_mono (singletonEvent z) (singletonEvent word ∘ code.modal model)
      (fun y hit => by
        change decide (y = z) = true at hit
        rw [of_decide_eq_true hit]
        change decide (code.modal model z = word) = true
        exact decide_eq_true modal)
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm
      (model.seed.record.map_probVal (code.modal model) (singletonEvent word))) preimageBound
  have mUpper : QProb.LE m p :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
      (QProb.mul_le_mul (QProb.le_refl _) (R.probVal_le_one (singletonEvent word)))
  exact ⟨z,member,mode,selected,oddsBound,paid,
    QProb.le_congr (QProb.equiv_refl _) (QProb.add_assoc _ _ _) mLower,
    QProb.le_trans mUpper (QProb.le_trans seedUpper (fit.modal_close code model word).1)⟩

private theorem accept_reject (code : Code n) (model : Protocol Z n) :
    QProb.Equiv (QProb.add (model.proposal.probVal code.accept) (code.rejection model)) QProb.one := by
  simp only [QProb.Equiv,QProb.add,QProb.one,Code.rejection,probVal,Nat.one_mul,Nat.mul_one,← Nat.add_mul]
  change (eventMass model.proposal.atoms code.accept + eventMass model.proposal.atoms (fun v => !code.accept v)) *
    model.proposal.den = model.proposal.den*model.proposal.den
  rw [eventMass_add_complement,model.proposal.total_mass]

private theorem sub_score (x y : ExactLog) (q : QProb) :
    ExactLog.Equiv (ExactLog.scaleRatio q (ExactLog.sub x y))
      (ExactLog.sub (ExactLog.scaleRatio q x) (ExactLog.scaleRatio q y)) := by
  have linear := ExactLog.scaleRatio_add_value q x (ExactLog.neg y)
  rw [ExactLog.scaleRatio_neg] at linear
  exact linear

private def linearSaving (code : Code n) (target : Distro (Word n))
    (support : target.AlmostSurely (fun w => w ∈ code.grid.cells)) (heavy : Word n) : ExactLog :=
  ExactLog.sub (target.entropy code.grid support) (targetScore target heavy)

private theorem competitive_bits_bound (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (heavy : Word n) (listed : heavy ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf heavy))
    (competitive : ExactLog.LE model.cost (target.entropy code.grid targetSupport)) :
    let readout := model.seed.map (code.modal model)
    let KL := readout.relativeEntropy target code.grid (code.modalSupport model) targetSupport positive
    let transferErr := QProb.scale (4*target.record.den*(n*n)) (QProb.mul budget budget)
    ExactLog.LE (ExactLog.sub (target.entropy code.grid targetSupport) model.cost)
      (ExactLog.add (ExactLog.scaleRatio budget (linearSaving code target targetSupport heavy))
        (ExactLog.add KL (ExactLog.scaleRatio transferErr (targetScoreCap target)))) := by
  let H := target.entropy code.grid targetSupport
  let score := targetScore target heavy
  let slope := linearSaving code target targetSupport heavy
  let capScore := targetScoreCap target
  let error := QProb.scale (4*target.record.den*(n*n)) (QProb.mul budget budget)
  let modal := model.seed.map (code.modal model)
  let CE := modal.crossEntropy target code.grid (code.modalSupport model) targetSupport positive
  let KL := modal.relativeEntropy target code.grid (code.modalSupport model) targetSupport positive
  let δ := code.rejection model
  let a := model.proposal.probVal code.accept
  let t := code.transfer model
  let B := code.outsideMass model
  have outside := outside_small code model budget near actual fit targetSupport competitive
  have penalty := loss_ge_outside_score code model budget near actual fit positive outside
  have transfer := transfer_quadratic code model budget near actual fit positive outside
  have ledger := fit.cross_lower code model targetSupport positive heavy listed maximal
  have capNonneg : ExactLog.LE ExactLog.zero capScore :=
    ExactLog.le_trans (targetScore_nonneg target heavy (positive heavy listed))
      (targetScore_le_cap target heavy (positive heavy listed))
  have transferScore := ExactLog.scaleRatio_weight_mono transfer capScore capNonneg
  -- The within-fibre entropy pays for the worst possible transfers from
  -- all discarded labels. Only the quadratic allowance remains.
  have transferred := ExactLog.le_trans
    ((ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.scaleRatio_add_weight B error capScore)).mp transferScore)
    (ExactLog.add_le_add penalty (ExactLog.le_refl (ExactLog.scaleRatio error capScore)))
  have slopeNonneg : ExactLog.LE ExactLog.zero slope :=
    (ExactLog.zero_le_sub_iff H score).mpr (targetScore_min_le_entropy code target targetSupport positive heavy listed maximal)
  have larger := ExactLog.scaleRatio_weight_mono actual slope slopeNonneg
  have hsplit : ExactLog.Equiv (ExactLog.add (ExactLog.scaleRatio a H) (ExactLog.scaleRatio δ H)) H := by
    refine ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight a δ H)) ?_
    have unit := ExactLog.scaleRatio_weight_congr (accept_reject code model) H
    rw [ExactLog.scaleRatio_one] at unit
    exact unit
  have lhs : ExactLog.Equiv
      (ExactLog.add (ExactLog.add (ExactLog.scaleRatio a H) (ExactLog.scaleRatio δ score)) (ExactLog.scaleRatio δ slope)) H := by
    rw [ExactLog.add_assoc]
    exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans
      (ExactLog.add_congr (ExactLog.equiv_refl _) (sub_score H score δ)) (ExactLog.add_sub_cancel _ _))) hsplit
  have ce : ExactLog.Equiv CE (ExactLog.add (code.modalEntropy model) KL) :=
    ExactLog.equiv_symm (ExactLog.equiv_trans
      (ExactLog.add_congr (ExactLog.equiv_refl _) (modal.relativeEntropy_cross_sub target code.grid
        (code.modalSupport model) targetSupport positive)) (ExactLog.add_sub_cancel _ _))
  have rhs : ExactLog.Equiv
      (ExactLog.add (ExactLog.add (ExactLog.add (code.modalEntropy model) KL)
        (ExactLog.add (code.modalLoss model) (ExactLog.scaleRatio error capScore))) (ExactLog.scaleRatio budget slope))
      (ExactLog.add model.cost (ExactLog.add (ExactLog.scaleRatio budget slope)
        (ExactLog.add KL (ExactLog.scaleRatio error capScore)))) := by
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.add_four _ _ _ _) (ExactLog.equiv_refl _)) ?_
    refine ExactLog.equiv_trans (ExactLog.add_congr
      (ExactLog.add_congr (ExactLog.equiv_symm (code.modal_entropy_chain model)) (ExactLog.equiv_refl _))
      (ExactLog.equiv_refl _)) ?_
    rw [ExactLog.add_assoc]
    exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)
  have lifted := ExactLog.add_le_add (ExactLog.le_trans ledger (ExactLog.add_le_add (ExactLog.le_refl CE) transferred)) larger
  have reduced := (ExactLog.le_congr lhs (ExactLog.equiv_trans
    (ExactLog.add_congr (ExactLog.add_congr ce (ExactLog.equiv_refl _)) (ExactLog.equiv_refl _)) rhs)).mp lifted
  apply (ExactLog.add_le_add_left_iff _ _ model.cost).mp
  exact (ExactLog.le_congr (ExactLog.add_sub_cancel H model.cost) (ExactLog.equiv_refl _)).mpr reduced


private theorem qreal_le {a b : QProb} (order : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
    RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower

private theorem natural_mono {a b : ExactLog} (order : ExactLog.LE a b) :
    LE (mul a.interpret lnTwo) (mul b.interpret lnTwo) :=
  mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono order)

private theorem natural_nonnegative {a : ExactLog} (order : ExactLog.LE ExactLog.zero a) :
    LE zero (mul a.interpret lnTwo) :=
  (le_congr (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _))
    (zero_mul _)) (equiv_refl _)).mp (natural_mono order)

private theorem real_add_nonnegative {a b : ConstructiveReal} (first : LE zero a) (second : LE zero b) :
    LE zero (add a b) :=
  (le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add first second)

private theorem natural_add (a b : ExactLog) :
    Equiv (mul (ExactLog.add a b).interpret lnTwo) (add (mul a.interpret lnTwo) (mul b.interpret lnTwo)) :=
  equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl _)) (add_mul _ _ _)

private theorem slope_eq (target : Distro (Word n))
    (support : target.AlmostSurely (fun w => w ∈ code.grid.cells)) (heavy : Word n) (live : 0 < (target.pmf heavy).num) :
    linearSaving code target support heavy = nonuniformSavingSlope code target support heavy live := by
  unfold linearSaving nonuniformSavingSlope
  rw [targetScore_value target heavy live,ExactLog.log_inv,ExactLog.sub,ExactLog.neg_neg]

/-- A common quadratic error for arbitrary protocols, in natural
units. The first term bounds the modal KL by a sum of squares. The
second is the dominant-label transfer allowance times the largest
reference score. For target denominator `D` it is
`(N D (n+2)^2 + 4 D n² ln(D)) ε²`. -/
def nonuniformUpperError (target : Distro (Word n)) (budget : QProb) : ConstructiveReal :=
  let D := target.record.den
  let e := QProb.scale (n+2) budget
  add (qreal (QProb.scale (code.grid.cells.length*D) (QProb.mul e e)))
    (mul (ExactLog.scaleRatio (QProb.scale (4*D*(n*n)) (QProb.mul budget budget))
      (targetScoreCap target)).interpret lnTwo)

private theorem modal_natural_KL (budget : QProb) (near : code.NonuniformNear target budget)
    (actual : QProb.LE (code.rejection model) budget) (fit : TargetFeasible code model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) :
    let modal := model.seed.map (code.modal model)
    let e := QProb.scale (n+2) budget
    LE (mul (modal.relativeEntropy target code.grid (code.modalSupport model) targetSupport positive).interpret lnTwo)
      (qreal (QProb.scale (code.grid.cells.length*target.record.den) (QProb.mul e e))) := by
  let modal := model.seed.map (code.modal model)
  let e := QProb.scale (n+2) budget
  have observedClose (word : Word n) (_ : word ∈ code.grid.cells) :
      QProb.LE (modal.pmf word) (QProb.add (target.pmf word) e) ∧
        QProb.LE (target.pmf word) (QProb.add (modal.pmf word) e) :=
    ⟨QProb.le_trans (fit.modal_close code model word).1
      (QProb.add_le_add (QProb.le_refl _) (QProb.scale_le_scale (n+2) actual)),
     QProb.le_trans (fit.modal_close code model word).2
      (QProb.add_le_add (QProb.le_refl _) (QProb.scale_le_scale (n+2) actual))⟩
  have eSmall : QProb.LE e (targetFloor target).toQProb :=
    QProb.le_trans near.2 (by
      change 1*target.record.den ≤ 1*(8*target.record.den)
      simp only [Nat.one_mul]
      exact Nat.le_mul_of_pos_left _ (by decide))
  have cap (word : Word n) (listed : word ∈ code.grid.cells) :
      QProb.LE (modal.pmf word) (QProb.scale 2 (target.pmf word)) := by
    let q := target.pmf word
    have twice : QProb.Equiv (QProb.add q q) (QProb.scale 2 q) := by
      change (q.num*q.den+q.num*q.den)*q.den = (2*q.num)*(q.den*q.den)
      rw [← Nat.add_mul,← Nat.two_mul,Nat.mul_assoc]
    exact QProb.le_trans (observedClose word listed).1 (QProb.le_congr (QProb.equiv_refl _) twice
      (QProb.add_le_add (QProb.le_refl _) (QProb.le_trans eSmall (targetFloor_le target word (positive word listed)))))
  exact modal.relativeEntropy_natural_le_quadratic target code.grid (code.modalSupport model) targetSupport positive
    e target.record.den cap (fun word listed => Nat.le_mul_of_pos_right _ (positive word listed)) observedClose

/-- Universal upper bound on the natural-unit saving for a strictly
positive rational target. It covers arbitrarily many seed labels,
an actual rejection smaller than the promised budget, and ties
among the heaviest cells. A matching first-order witness is
`nonuniformOneFlip_quadratic`. -/
theorem TargetFeasible.saving_upper (fit : TargetFeasible code model target threshold)
    (budget : QProb) (near : code.NonuniformNear target budget) (actual : QProb.LE (code.rejection model) budget)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (heavy : Word n) (listed : heavy ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf heavy)) :
    LE (mul (ExactLog.sub (target.entropy code.grid targetSupport) model.cost).interpret lnTwo)
      (add (mul (ExactLog.scaleRatio budget
        (nonuniformSavingSlope code target targetSupport heavy (positive heavy listed))).interpret lnTwo)
        (code.nonuniformUpperError target budget)) := by
  let H := target.entropy code.grid targetSupport
  let slope := linearSaving code target targetSupport heavy
  let linearBits := ExactLog.scaleRatio budget slope
  let factor := QProb.scale (4*target.record.den*(n*n)) (QProb.mul budget budget)
  let shift := ExactLog.scaleRatio factor (targetScoreCap target)
  let modal := model.seed.map (code.modal model)
  let KL := modal.relativeEntropy target code.grid (code.modalSupport model) targetSupport positive
  have same := slope_eq code target targetSupport heavy (positive heavy listed)
  rw [← same]
  -- The cost cap is used solely to control the nondominant mass.
  -- A seed already more expensive than the target has nonpositive saving.
  by_cases competitive : ExactLog.LE model.cost H
  · have bits := competitive_bits_bound code model budget near actual fit targetSupport positive heavy listed maximal competitive
    have shape := equiv_trans (natural_add linearBits (ExactLog.add KL shift))
      (add_congr (equiv_refl _) (natural_add KL shift))
    have error := modal_natural_KL code model budget near actual fit targetSupport positive
    exact le_trans ((le_congr (equiv_refl _) shape).mp (natural_mono bits))
      (add_le_add (le_refl _) (add_le_add error (le_refl _)))
  · have worse : ExactLog.LE H model.cost := (ExactLog.le_total _ _).resolve_left competitive
    have low := (ExactLog.sub_le_zero_iff _ _).mpr worse
    have sign := (le_congr (equiv_refl _) (equiv_trans
      (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))).mp (natural_mono low)
    have slopeNonneg : ExactLog.LE ExactLog.zero slope :=
      (ExactLog.zero_le_sub_iff _ _).mpr (targetScore_min_le_entropy code target targetSupport positive heavy listed maximal)
    have capNonneg : ExactLog.LE ExactLog.zero (targetScoreCap target) :=
      ExactLog.le_trans (targetScore_nonneg target heavy (positive heavy listed))
        (targetScore_le_cap target heavy (positive heavy listed))
    have upper : LE zero (add (mul linearBits.interpret lnTwo) (code.nonuniformUpperError target budget)) :=
      real_add_nonnegative (natural_nonnegative (ExactLog.scaleRatio_nonnegative budget slopeNonneg))
      (real_add_nonnegative (qreal_le (QProb.zero_le _))
        (natural_nonnegative (ExactLog.scaleRatio_nonnegative factor capNonneg)))
    exact le_trans sign upper


/-- A supported at-least acceptance promise bounds actual rejection by its complement. -/
theorem TargetFeasible.rejection_bound (fit : TargetFeasible code model target threshold)
    (unit : QProb.LE threshold QProb.one) : QProb.LE (code.rejection model) (otherMass threshold) := by
  let p := model.proposal.probVal code.accept
  have partition := (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have split : p.num + (code.rejection model).num = p.den := partition
  have actual : QProb.Equiv (code.rejection model) (otherMass p) := by
    change (code.rejection model).num * p.den = (p.den-p.num)*p.den
    rw [show p.den-p.num = (code.rejection model).num by omega]
  exact QProb.le_congr (QProb.equiv_symm actual) (QProb.equiv_refl _)
    (otherMass_antitone fit.rate unit (model.proposal.probVal_le_one code.accept))

/-- The nonuniform witness and the universal converse use the same
linear term at the promised rejection budget. The converse covers any
protocol whose actual acceptance meets the promise, and the witness
achieves that promise exactly. The coefficient is
`ln(q_heaviest) - ∑ q_x ln(q_x)` in natural units. -/
theorem nonuniform_frontier_first_order (rate : QProb) (ratePositive : 0 < rate.num) (unit : QProb.LE rate QProb.one)
    (radius : QProb.LE (otherMass rate) (code.nonuniformRejectionRadius target))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (heavy : Word n) (listed : heavy ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf heavy)) (pivot : Fin n)
    (fit : TargetFeasible code model target rate) :
    let budget := otherMass rate
    let H := target.entropy code.grid targetSupport
    let linear := mul (ExactLog.scaleRatio budget
      (nonuniformSavingSlope code target targetSupport heavy (positive heavy listed))).interpret lnTwo
    let witness := nonuniformOneFlip code heavy rate ratePositive unit target targetSupport (positive heavy listed) listed pivot
    LE linear (mul (ExactLog.sub H witness.cost).interpret lnTwo) ∧
      LE (mul (ExactLog.sub H model.cost).interpret lnTwo) (add linear (code.nonuniformUpperError target budget)) := by
  let D := target.record.den
  let budget := otherMass rate
  have near := code.nonuniformNear_of_radius budget radius
  have tiny : QProb.LE budget ⟨1,D,target.record.den_pos⟩ := by
    have compare : QProb.LE budget (QProb.scale (n+2) budget) := by
      change budget.num*budget.den ≤ ((n+2)*budget.num)*budget.den
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    have cap : QProb.LE (⟨1,8*D,Nat.mul_pos (by decide) target.record.den_pos⟩ : QProb)
        ⟨1,D,target.record.den_pos⟩ := by
      change 1*D ≤ 1*(8*D)
      simp only [Nat.one_mul]
      exact Nat.le_mul_of_pos_left _ (by decide)
    exact QProb.le_trans compare (QProb.le_trans near.2 cap)
  exact ⟨(nonuniformOneFlip_quadratic code heavy rate ratePositive unit target targetSupport
    (positive heavy listed) listed pivot positive tiny).1,
    fit.saving_upper code model budget near (fit.rejection_bound code model unit) targetSupport positive heavy listed maximal⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
