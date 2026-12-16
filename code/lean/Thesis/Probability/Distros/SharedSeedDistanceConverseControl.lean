import Thesis.Probability.Distros.SharedSeedEntropyLedgerError
import Thesis.Probability.Distros.SharedSeedDistancePowerExpansion

/-!
# Quantitative concentration at higher minimum distance

The exact entropy charge leaves only high-order weight outside the dominant
seed labels. It also leaves high-order rejection outside the largest rejected
fibre. These rational consequences are the inputs to the sharp transfer and
logarithmic estimates.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance distanceControlWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_order {p q : QProb} :
    LE (qreal p) (qreal q) ↔ QProb.LE p q :=
  (ofSignedRatio_le_iff _ _).trans (SignedRatio.toSignedRatio_le_iff _ _)

private theorem qreal_nonneg (p : QProb) : LE zero (qreal p) :=
  qreal_order.mpr (QProb.zero_le p)

private theorem qreal_eq {p q : QProb} (same : QProb.Equiv p q) :
    Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem scale_power (k : Nat) (p : QProb) (j : Nat) :
    QProb.Equiv (oddsPower (QProb.scale k p) j) (QProb.scale (k^j) (oddsPower p j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

private theorem rational_concentration (d p A K : QProb) (C : Nat)
    (live : 0 < d.num) (peakLe : QProb.LE p d)
    (charge : LE (add (mul (qreal half) (qreal A))
        (mul (mul (qreal d) (sub (qreal d) (qreal p))) (qreal half)))
      (qreal (QProb.mul (QProb.scale C d) K))) :
    QProb.LE A (QProb.scale (2*C) (QProb.mul d K)) ∧
      QProb.LE d (QProb.add p (QProb.scale (2*C) K)) := by
  let gap := sub (qreal d) (qreal p)
  let B := QProb.scale (2*C) K
  let D := QProb.scale (2*C) (QProb.mul d K)
  have shape : Equiv (mul (qreal d) (qreal B)) (qreal D) := by
    refine equiv_trans (qreal_mul _ _) (qreal_eq ?_)
    simp only [B,D,QProb.Equiv,QProb.mul,QProb.scale]; ac_rfl
  have doubleRight : Equiv (mul (qreal (QProb.ofNat 2)) (qreal (QProb.mul (QProb.scale C d) K))) (qreal D) := by
    refine equiv_trans (qreal_mul _ _) (qreal_eq ?_)
    simp only [D,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]
  have halves : QProb.Equiv (QProb.mul (QProb.ofNat 2) half) QProb.one := by decide
  have halfTwo : Equiv (mul (qreal (QProb.ofNat 2)) (qreal half)) one :=
    equiv_trans (qreal_mul _ _) (qreal_eq halves)
  have doubleLeft : Equiv (mul (qreal (QProb.ofNat 2))
      (add (mul (qreal half) (qreal A)) (mul (mul (qreal d) gap) (qreal half))))
      (add (qreal A) (mul (qreal d) gap)) := by
    refine equiv_trans (mul_add _ _ _) (add_congr ?_ ?_)
    · exact equiv_trans (equiv_symm (mul_assoc _ _ _))
        (equiv_trans (mul_congr halfTwo (equiv_refl _)) (one_mul _))
    · exact equiv_trans (mul_congr (equiv_refl _) (mul_comm (mul (qreal d) gap) _))
        (equiv_trans (equiv_symm (mul_assoc _ _ _))
          (equiv_trans (mul_congr halfTwo (equiv_refl _)) (one_mul _)))
  have joint := (le_congr doubleLeft doubleRight).mp
    (mul_le_mul_nonnegative (qreal_nonneg _) charge)
  have gapSign : LE zero gap := (zero_le_sub_iff _ _).mpr (qreal_order.mpr peakLe)
  have first := qreal_order.mp (le_trans
    ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl (qreal A))
      (mul_nonnegative (qreal_nonneg _) gapSign))) joint)
  have second := le_trans
    ((le_congr (zero_add _) (equiv_refl _)).mp
      (add_le_add (qreal_nonneg A) (le_refl (mul (qreal d) gap)))) joint
  let lower : PositiveRatio := ⟨d.num,d.den,live,d.den_pos⟩
  have gapBound := (mul_le_mul_positive_iff (qreal d) lower (le_refl _) _ _).mp
    ((le_congr (equiv_refl _) (equiv_symm shape)).mp second)
  refine ⟨first, qreal_order.mp ?_⟩
  exact (le_congr (equiv_refl _) (equiv_trans (add_comm _ _) (qreal_add _ _))).mp
    (by
      have step := add_le_add gapBound (le_refl (qreal p))
      exact (le_congr (equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _)
        (equiv_trans (add_comm _ _) (add_neg _))) (add_zero _))) (equiv_refl _)).mp step)

/-- Extract a scaled probability bound from the explicit radius. -/
theorem distance_concentration_radius_scale (factor : Nat)
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (within : factor ≤ code.distanceConcentrationRadius.den) :
    QProb.LE (QProb.scale factor (code.rejection model)) QProb.one := by
  let d := code.rejection model
  change d.num*code.distanceConcentrationRadius.den ≤ 1*d.den at near
  change (factor*d.num)*1 ≤ 1*d.den
  rw [Nat.mul_one,Nat.mul_comm factor]
  exact Nat.le_trans (Nat.mul_le_mul_left d.num within) near

/-- A low-cost protocol leaves little mass outside the dominant labels,
and little rejection outside the largest rejection fibre. The bound is
expressed at actual rejection, with k+1 the separation. -/
theorem competitive_distance_rational {threshold : QProb} (fit : code.Feasible model threshold)
    (k : Nat) (separated : SeparatedAt code (k+1))
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (rejected : 0 < (code.rejection model).num)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (competitive : ExactLog.LE model.cost
      (code.oneFlipWitness favoured (model.proposal.probVal code.accept) fit.supported
        (model.proposal.probVal_le_one code.accept) listed pivot).cost)
    (peak : QProb) (peakLe : QProb.LE peak (code.rejection model))
    (maximum : ∀ w ∈ code.grid.cells, QProb.LE (code.rejectionAt model w) peak) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let C := 2*code.ledgerTransferConstant*N*(8*N)^k
    QProb.LE (code.outsideMass model) (QProb.scale C (oddsPower d (k+2))) ∧
      QProb.LE d (QProb.add peak (QProb.scale C (oddsPower d (k+1)))) := by
  intro N d C
  let K := QProb.mul (QProb.scale N (oddsPower (QProb.scale (8*N) d) k)) d
  have charge := code.competitive_distance_concentration model fit k separated near rejected
    favoured listed pivot competitive peak maximum
  obtain ⟨outside,spread⟩ := rational_concentration d peak (code.outsideMass model) K
    code.ledgerTransferConstant rejected peakLe charge
  have expand : QProb.Equiv K (QProb.scale (N*(8*N)^k) (oddsPower d (k+1))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.scale_congr N (scale_power (8*N) d k)) (QProb.equiv_refl _)) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  refine ⟨QProb.le_congr (QProb.equiv_refl _) ?_ outside, QProb.le_congr (QProb.equiv_refl _)
    (QProb.add_congr (QProb.equiv_refl _) ?_) spread⟩
  · refine QProb.equiv_trans (QProb.scale_congr _ (QProb.mul_congr (QProb.equiv_refl _) expand)) ?_
    simp only [C,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  · refine QProb.equiv_trans (QProb.scale_congr _ expand) ?_
    simp only [C,QProb.Equiv,QProb.scale]
    ac_rfl

private theorem scale_floor (N : Nat) (positive : 0 < N) (a e : QProb)
    (floor : QProb.LE ⟨1,N,positive⟩ (QProb.add a e)) :
    QProb.LE QProb.one (QProb.add (QProb.scale N a) (QProb.scale N e)) :=
  QProb.le_congr
    (by simp only [QProb.Equiv,QProb.scale,QProb.one,Nat.mul_one,Nat.one_mul])
    (QProb.scale_add _ _ _) (QProb.scale_le_scale N floor)

private theorem scale_collect (a b : Nat) (d : QProb) :
    QProb.Equiv (QProb.add (QProb.scale a d) (QProb.scale b d)) (QProb.scale (a+b) d) :=
  QProb.equiv_trans (QProb.add_mk_same_den d.den d.den_pos _ _)
    (by simp only [QProb.Equiv,QProb.scale,Nat.add_mul])

private theorem scale_mono_nat (d : QProb) {a b : Nat} (order : a ≤ b) :
    QProb.LE (QProb.scale a d) (QProb.scale b d) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right d.num order)

private theorem scale_twice (a b : Nat) (d : QProb) :
    QProb.Equiv (QProb.scale a (QProb.scale b d)) (QProb.scale (a*b) d) := by
  simp only [QProb.Equiv,QProb.scale,Nat.mul_assoc]

private theorem oddsPower_unit (d : QProb) (unit : QProb.LE d QProb.one) (j : Nat) :
    QProb.LE (oddsPower d j) QProb.one := by
  induction j with
  | zero => exact QProb.le_refl _
  | succ j ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul unit ih)

/-- A dominant component at any accepted cell has a conditional modal
word equal to that cell. Its seed-weighted modal probability is within a
linear error of one uniform cell. Multiplying by the actual odds gives
the leading odds upper bound Nδ, with a quadratic remainder. This avoids
division by the small rejection or by an unknown modal probability. -/
theorem dominant_odds_second_order {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (C : Nat) (outside : QProb.LE (code.outsideMass model) (QProb.scale C (code.rejection model)))
    (word : Word n) (inside : word ∈ code.grid.cells) :
    let N := code.grid.cells.length
    let d := code.rejection model
    ∃ z ∈ model.grid.cells, model.modalWord z = word ∧
      model.seed.dominantLabel (code.modal model) model.grid word = some z ∧
      let s := oddsTotal (model.flipOdds z)
      let L := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word))
      QProb.LE s (QProb.scale (8*N) d) ∧ QProb.LE (QProb.mul L s) d ∧
      QProb.LE s (QProb.add (QProb.scale N d)
        (QProb.scale (8*N*N*(n+2+4*N*n+C)) (oddsPower d 2))) := by
  intro N d
  let f : QProb := ⟨1,4*N,Nat.mul_pos (by decide) code.positive⟩
  let cap := QProb.scale (4*N) d
  let B := n+2+4*N*n+C
  have oldNear : QProb.LE d code.quadraticRejectionRadius := by
    apply QProb.le_trans near
    change 1*(60*N*N*(n+2)) ≤ 1*(60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1)
    omega
  obtain ⟨room, small, _⟩ := code.quadraticDominant_geometry model fit competitive oldNear
  obtain ⟨z, seedIn, selectedWord, selected, hweight⟩ :=
    code.exists_dominant_of_room model word f Nat.zero_lt_one (room word inside)
  let p := model.seed.pmf z
  let R := model.component z
  let mode := model.modalWord z
  let m := R.probVal (singletonEvent mode)
  let s := oddsTotal (model.flipOdds z)
  let L := QProb.mul p m
  have conditional := code.component_rejection_le model z seedIn f Nat.zero_lt_one hweight
  have capShape : QProb.Equiv (QProb.div d f Nat.zero_lt_one) cap := by
    simp only [cap,f,QProb.Equiv,QProb.div,QProb.scale,Nat.mul_one]
    ac_rfl
  have insideCap : QProb.LE (R.probVal (complement code.accept)) cap :=
    QProb.le_congr (QProb.equiv_refl _) capShape conditional
  have goodMode : code.accept mode = true := by
    cases decision : code.accept mode
    · have impossible := QProb.le_trans
        (model.one_le_reject_of_mode_reject z code.accept code.flip_rejected decision)
        (QProb.scale_le_scale (n+1) conditional)
      exact False.elim (Nat.not_lt_of_ge impossible small)
    · rfl
  have modeEq : mode = word := by
    have accepted : code.accept (model.modalWord z) = true := goodMode
    have same : code.modal model z = mode := by
      simp only [modal, Protocol.acceptedMode, accepted, if_true]
      rfl
    exact same.symm.trans selectedWord
  refine ⟨z,seedIn,modeEq,selected,?_⟩
  rw [← modeEq]
  change QProb.LE s (QProb.scale (8*N) d) ∧ QProb.LE (QProb.mul L s) d ∧ _
  have halfCap : QProb.LE (QProb.scale n cap) half := by
    have within : 8*N*n ≤ code.distanceConcentrationRadius.den := by
      change 8*N*n ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1
      have order := Nat.mul_le_mul_left (8*N) (Nat.le_add_right n 2)
      omega
    have h := code.distance_concentration_radius_scale model _ near within
    change (n*(4*N*d.num))*2 ≤ 1*d.den
    calc
      _ = ((2*4)*N*n)*d.num := by ac_rfl
      _ ≤ _ := by simpa only [QProb.LE,QProb.one,QProb.scale,Nat.mul_one] using h
  have rough : QProb.LE s (QProb.scale (8*N) d) := by
    refine QProb.le_trans (Distance.modal_odds_le_twice_rejection model z code goodMode cap halfCap insideCap) ?_
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (scale_twice 2 (4*N) d) (by rw [← Nat.mul_assoc]; exact QProb.equiv_refl _))
      (QProb.scale_le_scale 2 insideCap)
  have componentReject := model.singleFlip_sum_le_rejection z code.accept code.flip_rejected goodMode
  have weighted := QProb.le_congr (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.equiv_refl _)
    (QProb.mul_le_mul (QProb.le_refl p) componentReject)
  let row := fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal (complement code.accept))
  have rejectBudget : QProb.LE (QProb.mul L s) d := QProb.le_trans weighted
    (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (model.proposal_event (complement code.accept)))
      (QProb.le_listSum_of_mem (model.grid.cells.map row) (List.mem_map_of_mem seedIn)))
  refine ⟨rough,rejectBudget,?_⟩

  -- A union bound on coordinate flips controls the drop from seed mass
  -- to the seed-weighted probability of its actual modal word.
  let miss := R.probVal (complement (singletonEvent mode))
  have missEvent : complement (singletonEvent mode) = (fun w => decide (w ≠ mode)) := by
    funext w
    by_cases same : w = mode
    · simp [complement,singletonEvent,same]
    · simp [complement,singletonEvent,same]
  have missBound : QProb.LE miss (QProb.scale (4*N*n) d) := by
    rw [show miss = R.probVal (fun w => decide (w ≠ mode)) from congrArg R.probVal missEvent]
    refine QProb.le_trans (model.modalWord_error_le z code.accept code.flip_rejected) ?_
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (scale_twice n (4*N) d)
      (by rw [Nat.mul_comm n]; exact QProb.equiv_refl _)) (QProb.scale_le_scale n insideCap)
  have unit : QProb.Equiv (QProb.add m miss) QProb.one := by
    have sum : m.num + miss.num = R.den :=
      (eventMass_add_complement R.atoms (singletonEvent mode)).trans R.total_mass
    exact QProb.equiv_trans (QProb.add_mk_same_den R.den R.den_pos _ _) (by
      change (m.num+miss.num)*1 = 1*R.den
      simpa only [Nat.one_mul,Nat.mul_one] using sum)
  have pUnit : QProb.LE p QProb.one := model.seed.record.probVal_le_one (singletonEvent z)
  have pBound : QProb.LE p (QProb.add L (QProb.scale (4*N*n) d)) := by
    have split := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_one p))
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl p) (QProb.equiv_symm unit))
        (QProb.mul_add_distrib _ _ _))
    exact QProb.le_congr (QProb.equiv_symm split) (QProb.add_congr (QProb.equiv_refl _) (QProb.one_mul _))
      (QProb.add_le_add (QProb.le_refl L) (QProb.mul_le_mul pUnit missBound))
  have low := code.dominant_mass_linear_lower model fit word inside z selected
  have floor : QProb.LE (⟨1,N,code.positive⟩ : QProb) (QProb.add L (QProb.scale B d)) := by
    have combined := QProb.le_trans low (QProb.add_le_add pBound (QProb.add_le_add
      (QProb.le_refl (QProb.scale (n+2) d)) outside))
    refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) ?_)) combined
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (scale_collect (n+2) C d)) ?_
    exact QProb.equiv_trans (scale_collect (4*N*n) (n+2+C) d) (by
      congr 1
      dsimp only [B]
      ac_rfl)
  have applyScale := QProb.mul_le_mul (scale_floor N code.positive L (QProb.scale B d) floor)
    (QProb.le_refl s)
  have distribute : QProb.Equiv
      (QProb.mul (QProb.add (QProb.scale N L) (QProb.scale N (QProb.scale B d))) s)
      (QProb.add (QProb.scale N (QProb.mul L s)) (QProb.mul (QProb.scale N (QProb.scale B d)) s)) := by
    refine QProb.equiv_trans (QProb.add_mul_distrib _ _ _) (QProb.add_congr ?_ (QProb.equiv_refl _))
    simp only [QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_assoc]
  have tail : QProb.Equiv (QProb.mul (QProb.scale N (QProb.scale B d)) (QProb.scale (8*N) d))
      (QProb.scale (8*N*N*B) (oddsPower d 2)) := by
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,Nat.mul_one]
    ac_rfl
  exact QProb.le_trans (QProb.le_congr (QProb.one_mul _) distribute applyScale)
    (QProb.add_le_add (QProb.scale_le_scale N rejectBudget)
      (QProb.le_congr (QProb.equiv_refl _) tail (QProb.mul_le_mul (QProb.le_refl _) rough)))

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (j : Nat) :
    QProb.LE (oddsPower a j) (oddsPower b j) := by
  induction j with
  | zero => exact QProb.le_refl _
  | succ j ih => exact QProb.mul_le_mul below ih

private theorem scale_mul_move (c : Nat) (a b : QProb) :
    QProb.Equiv (QProb.mul (QProb.scale c a) b) (QProb.scale c (QProb.mul a b)) := by
  simp only [QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_assoc]

/-- The uniform remainder in the outgoing transfer estimate at degree k+1.
The terms bound the nondominant labels, the perturbation of the leading
odds power, and transfers longer than the required distance. -/
def distanceTransferRemainder (k C : Nat) : Nat :=
  let N := code.grid.cells.length
  C + N*k*(8*N)^k*(8*N*N*(n+2+4*N*n+C)) + N*(8*N)^(k+2)

set_option maxHeartbeats 1400000 in
/-- A certified bound on every local flip objective bounds the actual
outgoing transfer from every accepted cell. Use the actual odds vector
and its first-order normalization. A zero odds sum yields zero transfer
from the selected component directly and requires no normalization. -/
theorem transferFrom_le_lagrangian {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (k : Nat) (degree : 0 < k) (separated : SeparatedAt code (k+1))
    (C : Nat) (outside : QProb.LE (code.outsideMass model) (QProb.scale C (oddsPower (code.rejection model) (k+2))))
    (cap : QProb) (scoreBound : ∀ c ∈ code.grid.cells, ∀ weights : Weights n,
      QProb.LE (objective (hyperedges code c (k+1)) weights) cap)
    (word : Word n) (inside : word ∈ code.grid.cells) :
    let N := code.grid.cells.length
    let d := code.rejection model
    QProb.LE (code.transferFrom model word)
      (QProb.add (QProb.mul cap (QProb.scale (N^k) (oddsPower d (k+1))))
        (QProb.scale (code.distanceTransferRemainder k C) (oddsPower d (k+2)))) := by
  intro N d
  let c := QProb.scale (8*N) d
  let B := 8*N*N*(n+2+4*N*n+C)
  let e := QProb.scale B (oddsPower d 2)
  let D := oddsPower d (k+2)
  have dUnit : QProb.LE d QProb.one := model.proposal.probVal_le_one (complement code.accept)
  have dFlat : QProb.LE (oddsPower d (k+2)) d :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) (oddsPower_unit _ dUnit (k+1)))
  obtain ⟨z, seedIn, mode, selected, rough, budget, sharp⟩ :=
    code.dominant_odds_second_order model fit competitive near C
      (QProb.le_trans outside (QProb.scale_le_scale C dFlat)) word inside
  let p := model.seed.pmf z
  let R := model.component z
  let s := oddsTotal (model.flipOdds z)
  let m := R.probVal (singletonEvent (model.modalWord z))
  let L := QProb.mul p m
  let event := Distance.transferEvent code (model.modalWord z)
  have out := code.transferFrom_le_dominant model word z seedIn selected
  have eventEq : event = (fun w => code.accept w && decide (w ≠ word)) := by
    unfold event Distance.transferEvent
    rw [mode]
  rw [← eventEq] at out
  have modeIn : model.modalWord z ∈ code.grid.cells := mode ▸ inside
  have weightUnit : QProb.LE L QProb.one := QProb.le_congr (QProb.equiv_refl _)
    (QProb.one_mul _) (QProb.mul_le_mul (model.seed.record.probVal_le_one (singletonEvent z))
      (R.probVal_le_one (singletonEvent (model.modalWord z))))
  have cUnit : QProb.LE c QProb.one := by
    apply code.distance_concentration_radius_scale model _ near
    change 8*N ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1
    have order : 8*N ≤ 8*N*(n+2) := Nat.le_mul_of_pos_right (8*N) (Nat.succ_pos (n+1))
    omega
  by_cases live : 0 < s.num
  · let weights := normalizeOdds (model.flipOdds z) live
    let V := objective (hyperedges code (model.modalWord z) (k+1)) weights
    let lead := QProb.mul V (QProb.scale (N^k) (oddsPower d (k+1)))
    let E := N*k*(8*N)^k*B
    let J := N*(8*N)^(k+2)
    have VBound : QProb.LE V cap := scoreBound _ modeIn weights
    have VUnit : QProb.LE V (QProb.ofNat N) := local_objective_le_code_length _ _ _ _
    have localBounds := (modal_transfer_of_actual_odds model z code (k+1) modeIn (Nat.succ_pos k)
      separated live (QProb.le_trans rough cUnit)).2
    have tailCount := List.length_filter_le (l := code.grid.cells)
      (p := fun word => decide (k+1 < distance (model.modalWord z) word))
    have coarseTail := QProb.le_trans
      (QProb.le_congr (QProb.equiv_refl _) (scale_twice N ((8*N)^(k+2)) _) (QProb.scale_le_scale N
        (QProb.le_congr (QProb.equiv_refl _) (scale_power (8*N) d (k+2)) (power_mono rough (k+2)))))
      (QProb.le_refl _)
    have tail : QProb.LE (QProb.mul L (QProb.scale
        (code.grid.cells.filter (fun word => decide (k+1 < distance (model.modalWord z) word))).length
        (oddsPower s (k+2)))) (QProb.scale J D) :=
      QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
        (QProb.mul_le_mul weightUnit
          (QProb.le_trans (scale_mono_nat _ tailCount) coarseTail))
    have baseOrder : QProb.LE (QProb.scale N d) c :=
      scale_mono_nat d (Nat.le_mul_of_pos_left N (by decide : 0 < 8))
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have powers := oddsPower_le_add baseOrder rough sharp j
    have scaledBudget : QProb.LE (QProb.mul L s) d := by
      have mass : (model.component z).probVal (singletonEvent word) = m := congrArg (fun w => R.probVal (singletonEvent w)) mode.symm
      exact QProb.le_congr (QProb.mul_congr (QProb.mul_congr (QProb.equiv_refl _) (show QProb.Equiv ((model.component z).probVal (singletonEvent word)) m from mass ▸ QProb.equiv_refl _))
        (QProb.equiv_refl _)) (QProb.equiv_refl _) budget
    have sharpTerm : QProb.LE (QProb.mul L (QProb.mul (oddsPower s (j+1+1)) V))
        (QProb.add lead (QProb.scale E D)) := by
      have shape : QProb.Equiv (QProb.mul L (QProb.mul (oddsPower s (j+1+1)) V))
          (QProb.mul (QProb.mul L s) (QProb.mul V (oddsPower s (j+1)))) := by
        simp only [oddsPower,QProb.Equiv,QProb.mul]
        ac_rfl
      have upper := QProb.le_congr (QProb.equiv_symm shape)
        (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _))
          (QProb.mul_add_distrib _ _ _))
        (QProb.mul_le_mul scaledBudget (QProb.mul_le_mul (QProb.le_refl V) powers))
      have first : QProb.Equiv (QProb.mul d (QProb.mul V (oddsPower (QProb.scale N d) (j+1)))) lead := by
        refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr
          (QProb.equiv_refl _) (scale_power N d (j+1)))) ?_
        simp only [lead,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
        ac_rfl
      have cWeak : QProb.LE (oddsPower c j) (QProb.scale ((8*N)^(j+1)) (oddsPower d j)) := by
        refine QProb.le_congr (QProb.equiv_symm (scale_power (8*N) d j)) (QProb.equiv_refl _) (scale_mono_nat _ ?_)
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) code.positive)
      have repair : QProb.Equiv
          (QProb.mul d (QProb.mul (QProb.ofNat N) (QProb.scale (j+1)
            (QProb.mul (QProb.scale ((8*N)^(j+1)) (oddsPower d j)) e))))
          (QProb.scale E D) := by
        simp only [E,e,D,oddsPower,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]
        ac_rfl
      exact QProb.le_trans upper (QProb.add_le_add (QProb.le_congr (QProb.equiv_refl _) first (QProb.le_refl _))
        (QProb.le_congr (QProb.equiv_refl _) repair (QProb.mul_le_mul (QProb.le_refl _)
          (QProb.mul_le_mul VUnit (QProb.scale_le_scale _ (QProb.mul_le_mul cWeak (QProb.le_refl _)))))))
    have expand : QProb.Equiv
        (QProb.mul p (QProb.mul m
          (QProb.add (QProb.mul (oddsPower s (j+1+1)) V)
            (QProb.scale (code.grid.cells.filter (fun word => decide (j+1+1 < distance (model.modalWord z) word))).length
              (oddsPower s (j+1+2))))))
        (QProb.add (QProb.mul L (QProb.mul (oddsPower s (j+1+1)) V))
          (QProb.mul L (QProb.scale (code.grid.cells.filter (fun word => decide (j+1+1 < distance (model.modalWord z) word))).length
            (oddsPower s (j+1+2))))) :=
      QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.mul_add_distrib _ _ _)
    have weighted := QProb.le_congr (QProb.equiv_refl _) expand (QProb.mul_le_mul (QProb.le_refl p) localBounds)
    have result := QProb.le_trans out (QProb.add_le_add outside
      (QProb.le_trans weighted (QProb.add_le_add (QProb.le_trans sharpTerm
        (QProb.add_le_add (QProb.mul_le_mul VBound (QProb.le_refl _)) (QProb.le_refl _))) tail)))
    let P := QProb.mul cap (QProb.scale (N^(j+1)) (oddsPower d (j+1+1)))
    have collect : QProb.Equiv (QProb.add (QProb.scale C D) (QProb.add (QProb.add P (QProb.scale E D)) (QProb.scale J D)))
        (QProb.add P (QProb.scale (code.distanceTransferRemainder (j+1) C) D)) := by
      have rearrange : QProb.Equiv (QProb.add (QProb.scale C D) (QProb.add (QProb.add P (QProb.scale E D)) (QProb.scale J D)))
          (QProb.add P (QProb.add (QProb.add (QProb.scale C D) (QProb.scale E D)) (QProb.scale J D))) := by
        let x := QProb.scale C D
        let y := QProb.scale E D
        let z := QProb.scale J D
        exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_assoc P y z))
          (QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc x P (QProb.add y z)))
            (QProb.equiv_trans (QProb.add_congr (QProb.add_comm x P) (QProb.equiv_refl _))
              (QProb.equiv_trans (QProb.add_assoc P x (QProb.add y z))
                (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_assoc x y z))))))
      refine QProb.equiv_trans rearrange (QProb.add_congr (QProb.equiv_refl _) ?_)
      exact QProb.equiv_trans (QProb.add_congr (scale_collect C E D) (QProb.equiv_refl _)) (scale_collect _ _ _)
    exact QProb.le_congr (QProb.equiv_refl _) collect result
  · have zero : QProb.LE s QProb.zero := by
      change s.num*1 ≤ 0*s.den
      simp only [Nat.mul_one,Nat.zero_mul]
      exact Nat.eq_zero_of_not_pos live ▸ Nat.le_refl _
    have zeroPower : QProb.LE (oddsPower QProb.zero k) QProb.zero := by
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ degree)
      | succ _ => simp only [oddsPower,QProb.LE,QProb.mul,QProb.zero,Nat.zero_mul]; exact Nat.le_refl _
    have none := modal_transfer_le_scaled_reject model z code k modeIn separated QProb.zero
      (QProb.zero_le _) zero
    have gone : QProb.LE (R.probVal event) QProb.zero := by
      refine QProb.le_trans none (QProb.le_congr (QProb.equiv_refl _) ?_
        (QProb.mul_le_mul (QProb.scale_le_scale N zeroPower) (QProb.le_refl _)))
      simp only [QProb.Equiv,QProb.scale,QProb.mul,QProb.zero,Nat.zero_mul,Nat.mul_zero]
    have reduced : QProb.LE (code.transferFrom model word) (code.outsideMass model) := by
      refine QProb.le_trans out (QProb.le_congr (QProb.equiv_refl _) ?_
        (QProb.add_le_add (QProb.le_refl _) (QProb.mul_le_mul (QProb.le_refl p) gone)))
      simp only [QProb.Equiv,QProb.add,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_one]
      ac_rfl
    have allowance : C ≤ code.distanceTransferRemainder k C :=
      Nat.le_trans (Nat.le_add_right C _) (Nat.le_add_right _ _)
    exact QProb.le_trans reduced (QProb.le_trans outside (QProb.le_trans
      (scale_mono_nat _ allowance) (QProb.le_add_right _ _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
