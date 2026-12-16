import Thesis.Probability.Distros.SharedSeedDistanceConverseControl
import Thesis.Probability.Distros.SharedSeedDistanceLedgerBound
import Thesis.Probability.Distros.SharedSeedDistanceBudgetWitness

/-!
# Sharp uniform-seed converse at actual rejection

The entropy gap from the exact one-flip reference is controlled by the
directed accepted transfers. Each normalized dominant odds vector gives
a feasible local hypergraph score. Sharp first-order normalization bounds
the relevant odds at Nδ plus a quadratic error. The entropy comparison
weights outgoing transfers by the rejected mass in their own cells.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance distanceConverseWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (a : QProb) : ConstructiveReal := ofSignedRatio a.toSignedRatio

private theorem qreal_le {a b : QProb} (below : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) : Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (a b : QProb) :
    Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem collect_error (C E : Nat) (p : QProb) :
    QProb.Equiv (QProb.add (QProb.scale C p) (QProb.scale E p)) (QProb.scale (C+E) p) :=
  QProb.equiv_trans (QProb.add_mk_same_den p.den p.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul])

private theorem scale_mono_nat (p : QProb) {C E : Nat} (below : C ≤ E) :
    QProb.LE (QProb.scale C p) (QProb.scale E p) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ below)

private theorem power_mul (p : QProb) (a b : Nat) :
    QProb.Equiv (QProb.mul (oddsPower p a) (oddsPower p b)) (oddsPower p (a+b)) := by
  induction a with
  | zero => exact QProb.equiv_trans (QProb.one_mul _) (by rw [Nat.zero_add]; exact QProb.equiv_refl _)
  | succ a ih =>
    rw [Nat.succ_add]
    exact QProb.equiv_trans (QProb.mul_assoc _ _ _) (QProb.mul_congr (QProb.equiv_refl _) ih)

private theorem power_unit {p : QProb} (unit : QProb.LE p QProb.one) (j : Nat) :
    QProb.LE (oddsPower p j) QProb.one := by
  induction j with
  | zero => exact QProb.le_refl _
  | succ j ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul unit ih)

private theorem power_le_of_more {p : QProb} (unit : QProb.LE p QProb.one) {a b : Nat} (more : a ≤ b) :
    QProb.LE (oddsPower p b) (oddsPower p a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le more
  exact QProb.le_congr (power_mul p a j) (QProb.mul_one _)
    (QProb.mul_le_mul (QProb.le_refl _) (power_unit unit j))

private theorem sum_const {A : Type u} (cells : List A) (p : QProb) :
    QProb.Equiv (QProb.listSum (cells.map (fun _ => p))) (QProb.scale cells.length p) := by
  induction cells with
  | nil => simp only [List.map_nil,List.length_nil,QProb.listSum,QProb.Equiv,QProb.zero,QProb.scale,Nat.zero_mul]
  | cons _ rest ih =>
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm (by
      show QProb.Equiv (QProb.scale 1 p) p
      simp only [QProb.Equiv,QProb.scale,Nat.one_mul])) ih) ?_
    refine QProb.equiv_trans (collect_error 1 rest.length p) ?_
    simp only [List.length_cons,Nat.add_comm, QProb.Equiv]

/-- Passing from the conservative radius to a half-uniform cell floor
retains a factor of the code size in the logarithmic estimates. -/
theorem distance_ledger_floor {threshold : QProb} (fit : code.Feasible model threshold)
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let b := code.baseline model
    QProb.LE (QProb.scale (n+1) d) b ∧ b.den ≤ 2*N*b.num ∧
      QProb.LE (QProb.div d b fit.supported)
        (QProb.add (QProb.scale N d) (QProb.scale (2*N) (oddsPower d 2))) ∧
      QProb.LE (QProb.div d b fit.supported) (QProb.scale (2*N) d) := by
  intro N d b
  let a := model.proposal.probVal code.accept
  have split : a.num+d.num = d.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have half : 2*d.num ≤ d.den := by
    have result := code.distance_concentration_radius_scale model 2 near (by
      change 2 ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1
      have positive := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) code.positive) (Nat.succ_pos (n+1))
      change 0 < 8*N*(n+2) at positive
      omega)
    simpa only [QProb.LE,QProb.one,QProb.scale,Nat.mul_one,Nat.one_mul] using result
  have inv : b.den ≤ 2*N*b.num := by
    change d.den*N ≤ 2*N*a.num
    have h : d.den ≤ 2*a.num := by omega
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right N h
  have width : QProb.LE (QProb.scale (n+1) d) b := by
    have target := code.distance_concentration_radius_scale model (2*N*(n+1)) near (by
      change 2*N*(n+1) ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1
      have h : 2*N*(n+1) ≤ 8*N*(n+2) := Nat.mul_le_mul (Nat.mul_le_mul_right N (by decide : 2 ≤ 8)) (Nat.le_succ (n+1))
      omega)
    have h : 2*N*(n+1)*d.num ≤ d.den := by
      simpa only [QProb.LE,QProb.scale,QProb.one,Nat.mul_one,Nat.one_mul] using target
    have move : (n+1)*d.num*N ≤ a.num := by
      have hh : 2*((n+1)*d.num*N) ≤ d.den := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
      omega
    change ((n+1)*d.num)*(d.den*N) ≤ a.num*d.den
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right d.den move
  have coarse : QProb.LE (QProb.div d b fit.supported) (QProb.scale (2*N) d) := by
    change (d.num*b.den)*d.den ≤ (2*N*d.num)*(d.den*b.num)
    calc
      _ = b.den*(d.num*d.den) := by ac_rfl
      _ ≤ (2*N*b.num)*(d.num*d.den) := Nat.mul_le_mul_right _ inv
      _ = _ := by ac_rfl
  refine ⟨width,inv,?_,coarse⟩
  have cross : d.den*d.den ≤ (d.den+2*d.num)*a.num := by
    have off : d.num ≤ a.num := by omega
    rw [← split]
    simp only [Nat.add_mul,Nat.mul_add]
    have h := Nat.mul_le_mul_left d.num off
    simp only [Nat.two_mul,Nat.add_mul, Nat.mul_comm a.num d.num]
    omega
  have scaled := Nat.mul_le_mul_right (N*d.num*d.den*d.den) cross
  change (d.num*(d.den*N))*(d.den*(d.den*(d.den*1))) ≤
    ((N*d.num)*(d.den*(d.den*1))+(2*N*(d.num*(d.num*1)))*d.den)*(d.den*a.num)
  simpa only [Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled

/-- Remainder constant for the degree-(k+1) converse at actual rejection.
The KL cost is quadratic in the total transfer. The other terms pay
for the rational Lagrangian enclosure and for the directed comparison
against the exact one-flip profile. -/
def distanceConverseConstant (k : Nat) : Nat :=
  let N := code.grid.cells.length
  let C := 2*code.ledgerTransferConstant*N*(8*N)^k
  let E := code.distanceTransferRemainder k C
  let T := N*(N*N^k+E)
  2*N*N*T*T + (2*N*N*N^k + 2*N*E) + N^(k+1)

private theorem assemble_direction (N k E : Nat) (d U L : QProb)
    (cap : QProb.LE L (QProb.ofNat N))
    (sharp : QProb.LE U (QProb.add (QProb.scale N d) (QProb.scale (2*N) (oddsPower d 2))))
    (coarse : QProb.LE U (QProb.scale (2*N) d)) :
    QProb.LE (QProb.mul (QProb.add (QProb.mul L (QProb.scale (N^k) (oddsPower d (k+1))))
      (QProb.scale E (oddsPower d (k+2)))) U)
      (QProb.add (QProb.mul L (QProb.scale (N^(k+1)) (oddsPower d (k+2))))
        (QProb.scale (2*N*N*N^k+2*N*E) (oddsPower d (k+3)))) := by
  let x := QProb.scale (N^k) (oddsPower d (k+1))
  let y := QProb.scale E (oddsPower d (k+2))
  let p := oddsPower d (k+3)
  let lead := QProb.mul L (QProb.scale (N^(k+1)) (oddsPower d (k+2)))
  have head : QProb.Equiv (QProb.mul (QProb.mul L x) (QProb.scale N d)) lead := by
    simp only [x,lead,oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl
  have firstTail : QProb.Equiv (QProb.mul (QProb.mul (QProb.ofNat N) x) (QProb.scale (2*N) (oddsPower d 2)))
      (QProb.scale (2*N*N*N^k) p) := by
    simp only [x,p,oddsPower,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,QProb.one,Nat.mul_one,Nat.one_mul]
    ac_rfl
  have nextTail : QProb.Equiv (QProb.mul y (QProb.scale (2*N) d)) (QProb.scale (2*N*E) p) := by
    simp only [y,p,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  have split := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
    (QProb.mul_le_mul (QProb.le_refl (QProb.mul L x)) sharp)
  have terms := QProb.le_trans split (QProb.add_le_add (QProb.le_congr (QProb.equiv_refl _) head (QProb.le_refl _))
    (QProb.le_congr (QProb.equiv_refl _) firstTail
      (QProb.mul_le_mul (QProb.mul_le_mul cap (QProb.le_refl _)) (QProb.le_refl _))))
  have finish := QProb.add_le_add terms
    (QProb.le_congr (QProb.equiv_refl _) nextTail (QProb.mul_le_mul (QProb.le_refl y) coarse))
  exact QProb.le_congr (QProb.equiv_symm (QProb.add_mul_distrib _ _ _))
    (QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.add_congr (QProb.equiv_refl _) (collect_error _ _ _))) finish

private theorem total_transfer_from_uniform_bound (k E : Nat)
    (all : ∀ w ∈ code.grid.cells, QProb.LE (code.transferFrom model w)
      (QProb.add (QProb.mul (QProb.ofNat code.grid.cells.length)
        (QProb.scale (code.grid.cells.length^k) (oddsPower (code.rejection model) (k+1))))
        (QProb.scale E (oddsPower (code.rejection model) (k+2))))) :
    let N := code.grid.cells.length
    QProb.LE (code.transfer model) (QProb.scale (N*(N*N^k+E)) (oddsPower (code.rejection model) (k+1))) := by
  intro N
  let d := code.rejection model
  let p := oddsPower d (k+1)
  have unit := model.proposal.probVal_le_one (complement code.accept)
  have each (w : Word n) (inside : w ∈ code.grid.cells) :
      QProb.LE (code.transferFrom model w) (QProb.scale (N*N^k+E) p) := by
    refine QProb.le_trans (all w inside) (QProb.le_congr ?_ (collect_error _ _ _)
      (QProb.add_le_add (QProb.le_refl (QProb.scale (N*N^k) p))
        (QProb.scale_le_scale E (power_le_of_more unit (Nat.le_succ (k+1))))))
    refine QProb.add_congr ?_ (QProb.equiv_refl _)
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]
    rfl
  have sums := QProb.listSum_map_mono code.grid.cells (code.transferFrom model)
    (fun _ => QProb.scale (N*N^k+E) p) each
  exact QProb.le_congr (code.transferFrom_sum model) (QProb.equiv_trans (sum_const _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.mul_assoc]
    rfl)) sums

private theorem kl_tail {k : Nat} (degree : 0 < k) (N J : Nat) (d T : QProb)
    (unit : QProb.LE d QProb.one) (bound : QProb.LE T (QProb.scale J (oddsPower d (k+1)))) :
    QProb.LE (QProb.scale (N*(2*N)) (QProb.mul T T))
      (QProb.scale (2*N*N*J*J) (oddsPower d (k+3))) := by
  have shape : QProb.Equiv
      (QProb.scale (N*(2*N)) (QProb.mul (QProb.scale J (oddsPower d (k+1))) (QProb.scale J (oddsPower d (k+1)))))
      (QProb.scale (2*N*N*J*J) (oddsPower d ((k+1)+(k+1)))) := by
    have split : QProb.Equiv
        (QProb.scale (N*(2*N)) (QProb.mul (QProb.scale J (oddsPower d (k+1))) (QProb.scale J (oddsPower d (k+1)))))
        (QProb.scale (2*N*N*J*J) (QProb.mul (oddsPower d (k+1)) (oddsPower d (k+1)))) := by
      simp only [QProb.Equiv,QProb.mul,QProb.scale]
      ac_rfl
    exact QProb.equiv_trans split (QProb.scale_congr _ (power_mul _ _ _))
  have more : k+3 ≤ (k+1)+(k+1) := by omega
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) shape
    (QProb.scale_le_scale _ (QProb.mul_le_mul bound bound)))
    (QProb.scale_le_scale _ (power_le_of_more unit more))

private theorem compared_log_gap {threshold : QProb} (fit : code.Feasible model threshold)
    (rejected : 0 < (code.rejection model).num)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (lnSign : LE zero lnTwo) :
    let a := model.proposal.probVal code.accept
    let ref := code.oneFlipWitness favoured a fit.supported (model.proposal.probVal_le_one code.accept) listed pivot
    let B := ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)).interpret
    LE (mul (ExactLog.sub ref.cost model.cost).interpret lnTwo)
      (sub (mul B lnTwo) (mul (code.modalEntropy model).interpret lnTwo)) := by
  intro a ref B
  let d := code.rejection model
  let E := code.concentratedRejectionEntropy model
  let P := listSum (code.grid.cells.map (code.rejectionSpreadPenalty model rejected))
  let modal := (code.modalEntropy model).interpret
  have maxBound (w : Word n) (inside : w ∈ code.grid.cells) : QProb.LE (code.rejectionAt model w) d :=
    QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
      (QProb.le_listSum_of_mem _ (List.mem_map_of_mem inside))
  have penalty := code.rejectionSpreadPenalty_ge_outside model rejected d maxBound
  have Ppos : LE zero P := by
    refine (le_congr ?_ (equiv_refl _)).mp penalty
    exact equiv_trans (mul_congr (equiv_trans
      (mul_congr (equiv_refl _) ((sub_equiv_zero_iff _ _).mpr (equiv_refl _))) (mul_zero _))
      (equiv_refl _)) (zero_mul _)
  have EB : LE ref.cost.interpret B := by
    have low : LE E (add E P) :=
      (le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl E) Ppos)
    exact (le_congr (code.concentratedRejectionEntropy_oneFlip model fit.supported favoured listed pivot)
      (equiv_refl _)).mp (le_trans low (code.exact_rejection_concentration model fit rejected))
  have cost : LE modal model.cost.interpret := by
    have p := le_trans (qreal_le (QProb.zero_le (code.outsideMass model))) (code.outsideMass_le_modalLoss model)
    have order := add_le_add (le_refl modal) p
    have shape := equiv_trans (ExactLog.interpret_congr (code.modal_entropy_chain model)) (ExactLog.interpret_add _ _)
    exact (le_congr (add_zero _) (equiv_symm shape)).mp order
  have reversed := (neg_le_neg_iff modal model.cost.interpret).mpr cost
  have diff := add_le_add EB reversed
  have read : Equiv (ExactLog.sub ref.cost model.cost).interpret
      (sub ref.cost.interpret model.cost.interpret) :=
    equiv_trans (ExactLog.interpret_add _ _) (add_congr (equiv_refl _) (ExactLog.interpret_neg _))
  exact (le_congr (mul_congr (equiv_symm read) (equiv_refl _)) (sub_mul _ _ _)).mp
    (mul_le_mul_nonnegative_right lnSign diff)

set_option maxHeartbeats 1300000 in
/-- At every small positive actual rejection, a protocol with the
exact uniform accepted law can save at most the stated leading term
above the exact one-flip reference. The allowance is one order higher
than the Lagrangian contribution and does not assume attainment. -/
theorem distance_converse_actual {threshold : QProb} (fit : code.Feasible model threshold)
    (k : Nat) (degree : 0 < k) (separated : SeparatedAt code (k+1))
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (rejected : 0 < (code.rejection model).num)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n) :
    let N := code.grid.cells.length
    let a := model.proposal.probVal code.accept
    let d := code.rejection model
    let ref := code.oneFlipWitness favoured a fit.supported (model.proposal.probVal_le_one code.accept) listed pivot
    LE (mul (ExactLog.sub ref.cost model.cost).interpret lnTwo)
      (add (mul (codeLagrangian code (k+1) favoured listed pivot)
        (qreal (QProb.scale (N^(k+1)) (oddsPower d (k+2)))))
        (qreal (QProb.scale (code.distanceConverseConstant k) (oddsPower d (k+3))))) := by
  intro N a d ref
  let C := 2*code.ledgerTransferConstant*N*(8*N)^k
  let E := code.distanceTransferRemainder k C
  let J := N*(N*N^k+E)
  let L := codeLagrangian code (k+1) favoured listed pivot
  let P := QProb.scale (N^(k+1)) (oddsPower d (k+2))
  let F := oddsPower d (k+3)
  let delay : PositiveRatio := ⟨d.num,d.den,rejected,d.den_pos⟩
  have lnSign : LE zero lnTwo := le_trans
    (qreal_le (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower
  obtain ⟨cap, all, nearCap⟩ := codeLagrangian_rational_upper code (k+1) favoured listed pivot delay
  have lagrangianNonneg : LE zero L := by
    obtain ⟨c,inside,weights,low,_⟩ := codeLagrangian_witness code (k+1) favoured listed pivot PositiveRatio.one
    exact le_trans (qreal_le (QProb.zero_le (objective (hyperedges code c (k+1)) weights))) low
  rcases ExactLog.le_total model.cost ref.cost with competitive | easy
  · have cost : ExactLog.LE model.cost code.logSize :=
      ExactLog.le_trans competitive (ref.seed.entropy_le_log_card ref.grid ref.support code.positive)
    have maximum (w : Word n) (inCell : w ∈ code.grid.cells) : QProb.LE (code.rejectionAt model w) d :=
      QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
        (QProb.le_listSum_of_mem _ (List.mem_map_of_mem inCell))
    have outside : QProb.LE (code.outsideMass model) (QProb.scale C (oddsPower d (k+2))) :=
      (code.competitive_distance_rational model fit k separated near rejected
        favoured listed pivot competitive d (QProb.le_refl _) maximum).1
    have unit : QProb.LE d QProb.one := model.proposal.probVal_le_one (complement code.accept)
    let capFixed := if QProb.LE cap (QProb.ofNat N) then cap else QProb.ofNat N
    have capFixed_le : QProb.LE capFixed (QProb.ofNat N) := by
      by_cases yes : QProb.LE cap (QProb.ofNat N)
      · simpa only [capFixed,if_pos yes] using yes
      · simp only [capFixed,if_neg yes]; exact QProb.le_refl _
    have capFixed_upper : LE (qreal capFixed) (add L (qreal d)) := by
      apply le_trans _ nearCap
      apply qreal_le
      by_cases yes : QProb.LE cap (QProb.ofNat N)
      · simp only [capFixed,if_pos yes]; exact QProb.le_refl _
      · simp only [capFixed,if_neg yes]
        exact Nat.le_of_lt (Nat.lt_of_not_ge yes)
    have fits (w : Word n) (inside : w ∈ code.grid.cells) (weights : Weights n) :
        QProb.LE (objective (hyperedges code w (k+1)) weights) capFixed := by
      by_cases yes : QProb.LE cap (QProb.ofNat N)
      · simpa only [capFixed,if_pos yes] using all w inside weights
      · simpa only [capFixed,if_neg yes] using local_objective_le_code_length code w (k+1) weights
    let U := QProb.add (QProb.mul capFixed (QProb.scale (N^k) (oddsPower d (k+1))))
      (QProb.scale E (oddsPower d (k+2)))
    have outgoing := code.transferFrom_le_lagrangian model fit cost near k degree separated C outside capFixed fits
    have coarse := code.transferFrom_le_lagrangian model fit cost near k degree separated C outside (QProb.ofNat N)
      (fun w _ weights => local_objective_le_code_length code w (k+1) weights)
    have total := code.total_transfer_from_uniform_bound model k E coarse
    obtain ⟨small,inv,ratioSharp,ratioCoarse⟩ := code.distance_ledger_floor model fit near
    have ledger := code.rejectionLedger_modal_entropy_error_directed model fit small (2*N) inv U outgoing
    have kl := kl_tail degree N J d (code.transfer model) unit total
    have derivative := assemble_direction N k E d _ capFixed capFixed_le ratioSharp ratioCoarse
    have raw := le_trans ledger (add_le_add (qreal_le kl) (qreal_le derivative))
    have main : LE (qreal (QProb.mul capFixed P)) (add (mul L (qreal P)) (qreal (QProb.scale (N^(k+1)) F))) := by
      have extra : QProb.Equiv (QProb.mul d P) (QProb.scale (N^(k+1)) F) := by
        simp only [P,F,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
        ac_rfl
      exact (le_congr (qreal_mul _ _) (equiv_trans (add_mul _ _ _)
        (add_congr (equiv_refl _) (equiv_trans (qreal_mul _ _) (qreal_eq extra))))).mp
        (mul_le_mul_nonnegative_right (qreal_le (QProb.zero_le P)) capFixed_upper)
    let KL := 2*N*N*J*J
    let D := 2*N*N*N^k+2*N*E
    let W := N^(k+1)
    have split : Equiv
        (qreal (QProb.add (QProb.mul capFixed P) (QProb.scale D F)))
        (add (qreal (QProb.mul capFixed P)) (qreal (QProb.scale D F))) :=
      equiv_symm (qreal_add _ _)
    have combined := le_trans ((le_congr (equiv_refl _) (add_congr (equiv_refl _) split)).mp raw)
      (add_le_add (le_refl _) (add_le_add main (le_refl _)))
    let h := mul L (qreal P)
    let x := qreal (QProb.scale KL F)
    let y := qreal (QProb.scale W F)
    let z := qreal (QProb.scale D F)
    have collect : Equiv (add x (add (add h y) z))
        (add h (qreal (QProb.scale (code.distanceConverseConstant k) F))) := by
      refine equiv_trans (add_congr (equiv_refl _) (add_assoc _ _ _)) ?_
      refine equiv_trans (equiv_symm (add_assoc _ _ _)) (equiv_trans
        (add_congr (add_comm _ _) (equiv_refl _)) (equiv_trans (add_assoc _ _ _) ?_))
      apply add_congr (equiv_refl _)
      refine equiv_trans (add_congr (equiv_refl _) (equiv_trans (add_comm _ _) (qreal_add _ _))) ?_
      refine equiv_trans (add_congr (equiv_refl _) (qreal_eq (collect_error D W F))) ?_
      exact equiv_trans (qreal_add _ _) (qreal_eq (collect_error KL (D+W) F |> fun eq =>
        QProb.equiv_trans eq (by rw [← Nat.add_assoc]; exact QProb.equiv_refl _)))
    exact le_trans (code.compared_log_gap model fit rejected favoured listed pivot lnSign)
      ((le_congr (equiv_refl _) collect).mp combined)
  · have below : ExactLog.LE (ExactLog.sub ref.cost model.cost) ExactLog.zero :=
      (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.add_neg _)).mp
        (ExactLog.add_le_add easy (ExactLog.le_refl _))
    have gain := mul_le_mul_nonnegative_right lnSign (ExactLog.interpret_mono below)
    have upper := (le_congr (zero_add _) (equiv_refl _)).mp
      (add_le_add (mul_nonnegative lagrangianNonneg (qreal_le (QProb.zero_le P)))
        (qreal_le (QProb.zero_le (QProb.scale (code.distanceConverseConstant k) F))))
    have readZero : Equiv ExactLog.zero.interpret zero := ExactLog.interpret_ofSignedRatio SignedRatio.zero
    exact le_trans ((le_congr (equiv_refl _) (equiv_trans
      (mul_congr readZero (equiv_refl _)) (zero_mul _))).mp gain) upper

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
