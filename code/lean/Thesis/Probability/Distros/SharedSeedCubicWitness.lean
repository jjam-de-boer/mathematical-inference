import Thesis.Probability.Distros.SharedSeedCliqueWitnessBounds

/-!
# Cubic near-certainty witnesses

A clique protocol puts all rejection in one modal fibre. Its
quadratic deficit therefore equals the one-spike term plus the
bilinear contribution of outgoing accepted transfer and a
nonnegative sum of squared transfers. Its signed cubic moment differs
from that of the one-spike law only in fourth order. Combining these
facts gives a rational witness at actual rejection. The rational mesh
then transfers the result to the declared at-least acceptance budget.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance cubicWitnessDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 1300000

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio
private def qnat (n : Nat) : ConstructiveReal := qreal (QProb.ofNat n)
private def sq (x : ConstructiveReal) := mul x x
private def cb (x : ConstructiveReal) := mul x (sq x)
private def fr (x : ConstructiveReal) := sq (sq x)
private def half := qreal ⟨1,2,by decide⟩

private theorem qreal_le {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (p q : QProb) : Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (p q : QProb) : Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem qreal_scale (N : Nat) (p : QProb) :
    Equiv (mul (qnat N) (qreal p)) (qreal (QProb.scale N p)) := by
  refine equiv_trans (qreal_mul _ _) (qreal_equiv ?_)
  simp only [QProb.Equiv,QProb.ofNat,QProb.mul,QProb.scale,Nat.one_mul]

private theorem qnat_add (k t : Nat) : Equiv (add (qnat k) (qnat t)) (qnat (k+t)) :=
  equiv_trans (qreal_add _ _) (qreal_equiv (by simp [QProb.Equiv,QProb.ofNat,QProb.add]))

private theorem qnat_mul (k t : Nat) : Equiv (mul (qnat k) (qnat t)) (qnat (k*t)) :=
  equiv_trans (qreal_mul _ _) (qreal_equiv (by simp [QProb.Equiv,QProb.ofNat,QProb.mul]))

private theorem qnat_nonneg (k : Nat) : LE zero (qnat k) := qreal_le (QProb.zero_le _)

private theorem qreal_cube (d : QProb) : Equiv (cb (qreal d)) (qreal (cubeQ d)) :=
  equiv_trans (mul_congr (equiv_refl _) (qreal_mul _ _)) (qreal_mul _ _)

private theorem neg_zero_equiv : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (add_zero zero))

variable {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)

private theorem rejection_budget_le_half (budget : QProb) (small : QProb.LE budget code.quadraticRejectionRadius) :
    QProb.LE budget ⟨1,2,by decide⟩ := by
  have found := code.quadraticBudget_witness_radius budget small
  change (code.grid.cells.length*budget.num)*4 ≤ 1*(2*budget.den) at found
  have enough := Nat.mul_le_mul_right budget.num (show 1 ≤ code.grid.cells.length from code.positive)
  have smaller := Nat.le_trans (Nat.mul_le_mul_right 4 enough) found
  change budget.num*2 ≤ 1*budget.den
  omega

private def quadraticWitnessError : Nat := code.grid.cells.length*code.witnessTransferError
private def actualWitnessError : Nat := code.quadraticWitnessError+code.cubicMomentConstant
private def precisionError : Nat := code.grid.cells.length-1+6*(code.grid.cells.length*code.grid.cells.length)

/-- The witness's explicit rational (integer) quartic allowance at
the declared budget. It includes the cost of the rational mesh. -/
def cubicWitnessConstant : Nat := code.actualWitnessError+code.precisionError

variable (parameter : QProb) (parameterSmall : QProb.LE parameter ⟨1,2,by decide⟩)

local notation "model" => code.cliqueProduct many parameter
local notation "center" => code.bestCenter
local notation "delta" => code.rejection model

private theorem sum_at_center (f : Word n → ConstructiveReal) (x : ConstructiveReal)
    (first : Equiv (f center) x) (rest : ∀ cell ∈ code.grid.cells, cell ≠ center → Equiv (f cell) zero) :
    Equiv (listSum (code.grid.cells.map f)) x :=
  equiv_trans (EntropyTaylor.sum_one_exception code.grid.cells code.grid.distinct center code.bestCenter_in f x zero first rest)
    (equiv_trans (add_congr (equiv_refl _) (mul_zero _)) (add_zero _))

include parameterSmall in
private theorem witness_rejection_moment : Equiv (code.rejectionMoment model) (sq (qreal delta)) := by
  apply code.sum_at_center
  · have main : QProb.Equiv (code.rejectionAt model center) delta :=
      QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall center) (by rw [if_pos rfl]; exact QProb.equiv_refl _)
    exact mul_congr (qreal_equiv main) (qreal_equiv main)
  · intro cell _ apart
    have no : QProb.Equiv (code.rejectionAt model cell) QProb.zero :=
      QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall cell) (by rw [if_neg apart]; exact QProb.equiv_refl _)
    exact equiv_trans (mul_congr (qreal_equiv no) (qreal_equiv no)) (zero_mul _)

include parameterSmall in
private theorem witness_cross :
    Equiv (listSum (code.grid.cells.map (fun x => mul (qreal (code.rejectionAt model x)) (code.netTransfer model x))))
      (mul (qreal delta) (qreal (code.transfer model))) := by
  apply code.sum_at_center
  · have main : QProb.Equiv (code.rejectionAt model center) delta :=
      QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall center) (by rw [if_pos rfl]; exact QProb.equiv_refl _)
    obtain ⟨outbound,inbound⟩ := code.cliqueProduct_transfer_center many parameter parameterSmall
    have net : Equiv (code.netTransfer model center) (qreal (code.transfer model)) :=
      equiv_trans (add_congr (qreal_equiv outbound) (equiv_trans (neg_congr (qreal_equiv inbound)) neg_zero_equiv)) (add_zero _)
    exact mul_congr (qreal_equiv main) net
  · intro cell _ apart
    have no : QProb.Equiv (code.rejectionAt model cell) QProb.zero :=
      QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall cell) (by rw [if_neg apart]; exact QProb.equiv_refl _)
    exact equiv_trans (mul_congr (qreal_equiv no) (equiv_refl _)) (zero_mul _)

private abbrev Expr := RationalPolynomial.Expression
private def rat (n : Nat) (k : Int) : Expr n := .constant ⟨k,1,by decide⟩
private def squares {n : Nat} (x : Expr n) : Expr n := .mul x x
private def cubes {n : Nat} (x : Expr n) : Expr n := .mul x (squares x)
private def fourths {n : Nat} (x : Expr n) : Expr n := squares (squares x)

include parameterSmall in
private theorem witness_quadratic_lower {threshold : QProb} (fit : code.Feasible model threshold)
    (near : QProb.LE delta code.quadraticRejectionRadius) :
    LE (add (code.quadraticLeading delta) (mul (qreal (code.cliqueThird many)) (cb (qreal delta))))
      (add (EntropyTaylor.uniformQuadratic code.grid code.positive ((model).seed.map (code.modal model)))
        (cubicRemainder code.quadraticWitnessError delta)) := by
  let N := code.grid.cells.length
  let L := code.maxCliqueFactor many
  let S := code.witnessTransferError
  let D := qreal delta
  let T := qreal (code.transfer model)
  let U := code.netTransfer model
  let variance := mul (mul (qnat N) half) (listSum (code.grid.cells.map fun x => sq (U x)))
  let quadratic := EntropyTaylor.uniformQuadratic code.grid code.positive ((model).seed.map (code.modal model))
  have leading : Equiv (code.rejectionLeading model) (code.quadraticLeading delta) :=
    equiv_trans (add_congr (mul_congr (equiv_refl _) (code.witness_rejection_moment many parameter parameterSmall))
      (equiv_refl _)) (code.quadraticLeading_value delta)
  have identity : Equiv quadratic (add (code.quadraticLeading delta)
      (add (mul (qnat N) (mul D T)) variance)) :=
    equiv_trans (code.modalQuadratic_transfer_identity model fit) (add_congr leading
      (add_congr (mul_congr (equiv_refl _) (code.witness_cross many parameter parameterSmall)) (equiv_refl _)))
  have varianceNonneg : LE zero variance := by
    refine mul_nonnegative (mul_nonnegative (qnat_nonneg N) (qreal_le (QProb.zero_le ⟨1,2,by decide⟩))) ?_
    apply listSum_nonnegative
    intro value member
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
    exact square_nonnegative _
  have estimate := qreal_le (code.cliqueProduct_transfer_lower many parameter parameterSmall fit
    (code.rejection_budget_le_half delta near))
  have left : Equiv (qreal (QProb.mul L (QProb.scale N (QProb.mul delta delta))))
      (mul (qreal (QProb.scale N L)) (sq D)) :=
    equiv_trans (equiv_symm (qreal_mul _ _)) (equiv_trans (mul_congr (equiv_refl _)
      (equiv_trans (equiv_symm (qreal_scale _ _)) (mul_congr (equiv_refl _) (equiv_symm (qreal_mul _ _)))))
      (equiv_trans (equiv_symm (mul_assoc _ _ _))
        (mul_congr (equiv_trans (mul_comm _ _) (qreal_scale _ _)) (equiv_refl _))))
  have right : Equiv (qreal (QProb.add (code.transfer model) (QProb.scale S (cubeQ delta))))
      (add T (mul (qnat S) (cb D))) :=
    equiv_trans (equiv_symm (qreal_add _ _)) (add_congr (equiv_refl _) (equiv_trans
      (equiv_symm (qreal_scale _ _)) (mul_congr (equiv_refl _) (equiv_symm (qreal_cube _)))))
  have cross := mul_le_mul_nonnegative (qnat_nonneg N) (mul_le_mul_nonnegative (qreal_le (QProb.zero_le delta))
    ((le_congr left right).mp estimate))
  have reorder (n d s t : ConstructiveReal) :
      Equiv (mul n (mul d (add t (mul s (cb d))))) (add (mul n (mul d t)) (mul (mul n s) (fr d))) := by
    let n' : Expr 4 := .coordinate 0
    let d' : Expr 4 := .coordinate 1
    let s' : Expr 4 := .coordinate 2
    let t' : Expr 4 := .coordinate 3
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul n' (.mul d' (.add t' (.mul s' (cubes d')))))
      (.add (.mul n' (.mul d' t')) (.mul (.mul n' s') (fourths d'))) (by decide +kernel)
      (fun i => if i.val = 0 then n else if i.val = 1 then d else if i.val = 2 then s else t)
  have factored : Equiv (mul (qnat N) (mul D (mul (qreal (QProb.scale N L)) (sq D))))
      (mul (qreal (code.cliqueThird many)) (cb D)) := by
    let n' : Expr 3 := .coordinate 0
    let l' : Expr 3 := .coordinate 1
    let d' : Expr 3 := .coordinate 2
    have raw := RationalPolynomial.Expression.equalityCheck_sound_real (.mul n' (.mul d' (.mul l' (squares d'))))
      (.mul (.mul n' l') (cubes d')) (by decide +kernel)
      (fun i => if i.val = 0 then qnat N else if i.val = 1 then qreal (QProb.scale N L) else D)
    have coefficient : Equiv (mul (qnat N) (qreal (QProb.scale N L))) (qreal (code.cliqueThird many)) :=
      equiv_trans (qreal_scale _ _) (qreal_equiv (by simp only [N,L,cliqueThird,QProb.Equiv,QProb.scale,Nat.mul_assoc]))
    exact equiv_trans raw (mul_congr coefficient (equiv_refl _))
  have bound := (le_congr factored (equiv_trans (reorder (qnat N) D (qnat S) T)
    (add_congr (equiv_refl _) (mul_congr (qnat_mul _ _) (equiv_refl _))))).mp cross
  have combined : LE (add (mul (qnat N) (mul D T)) (cubicRemainder code.quadraticWitnessError delta))
      (add (add (mul (qnat N) (mul D T)) variance) (cubicRemainder code.quadraticWitnessError delta)) :=
    add_le_add ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl _) varianceNonneg)) (le_refl _)
  exact (le_congr (equiv_refl _) (equiv_trans (equiv_symm (add_assoc _ _ _))
    (add_congr (equiv_symm identity) (equiv_refl _)))).mp
      (add_le_add (le_refl _) (le_trans bound combined))

include parameterSmall in
/-- The selected clique reaches the cubic profile at its actual
rejection, up to a stated quartic allowance. -/
theorem cliqueProduct_saving_lower {threshold : QProb} (fit : code.Feasible model threshold)
    (near : QProb.LE delta code.quadraticRejectionRadius) :
    LE (code.cliqueSavingPolynomial many delta)
      (add (code.naturalSaving model) (cubicRemainder code.actualWitnessError delta)) := by
  let d := delta
  let law := (model).seed.map (code.modal model)
  let nominal := mul code.oneFlipThird (cb (qreal d))
  let Q := EntropyTaylor.uniformQuadratic code.grid code.positive law
  let C := EntropyTaylor.uniformCubic code.grid code.positive law
  let E₁ := cubicRemainder code.quadraticWitnessError d
  let E₂ := cubicRemainder code.cubicMomentConstant d
  have atCenter : QProb.Equiv (code.rejectionAt model center) d :=
    QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall center) (by rw [if_pos rfl]; exact QProb.equiv_refl _)
  have exactZero (cell : Word n) (apart : cell ≠ center) : QProb.Equiv (code.rejectionAt model cell) QProb.zero :=
    QProb.equiv_trans (code.cliqueProduct_rejection_at many parameter parameterSmall cell) (by rw [if_neg apart]; exact QProb.equiv_refl _)
  have transfer := (code.cliqueProduct_second_order many parameter parameterSmall fit (code.rejection_budget_le_half d near)).1
  have threshold : QProb.LE (code.transfer model) (QProb.scale code.quadraticTransferConstant (QProb.mul d d)) := by
    refine QProb.le_trans transfer ?_
    apply QProb.le_of_same_den (p := QProb.scale code.witnessTransferConstant (QProb.mul d d))
      (q := QProb.scale code.quadraticTransferConstant (QProb.mul d d)) rfl
    exact Nat.mul_le_mul_right _ code.witnessTransferConstant_le
  have third := (code.modal_cubic_enclosure model fit center code.bestCenter_in
    (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_symm atCenter) (QProb.equiv_refl _))
      (QProb.le_add_left _ _))
    (fun cell _ apart => QProb.le_congr (QProb.equiv_symm (exactZero cell apart)) (QProb.equiv_refl _)
      (QProb.zero_le _)) threshold).2
  have quad := code.witness_quadratic_lower many parameter parameterSmall fit near
  have together := add_le_add quad (negate_le_add_of_le_add nominal C E₂ third)
  have left : Equiv (add (add (code.quadraticLeading d) (mul (qreal (code.cliqueThird many)) (cb (qreal d)))) (neg nominal))
      (code.cliqueSavingPolynomial many d) :=
    equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_comm _ _))
      (equiv_trans (equiv_symm (add_assoc _ _ _)) (equiv_symm (code.cliqueSavingPolynomial_split many d))))
  have arranged (a b e f : ConstructiveReal) : Equiv (add (add a e) (add (neg b) f))
      (add (sub a b) (add e f)) := by
    let a' : Expr 4 := .coordinate 0
    let b' : Expr 4 := .coordinate 1
    let e' : Expr 4 := .coordinate 2
    let f' : Expr 4 := .coordinate 3
    refine equiv_trans (add_congr (equiv_refl _) (add_congr (equiv_symm (zero_add _)) (equiv_refl _))) ?_
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.add (.add a' e') (.add (.sub (rat 4 0) b') f'))
      (.add (.sub a' b') (.add e' f')) (by decide +kernel)
      (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then e else f)
  have right := equiv_trans (arranged Q C E₁ E₂)
    (add_congr (equiv_symm (EntropyTaylor.uniformTaylor_eq_quadratic_sub_cubic code.grid code.positive law))
      (cubicRemainder_add code.quadraticWitnessError code.cubicMomentConstant d))
  have taylor := (EntropyTaylor.uniformTaylor_bounds_of_mass_error code.grid code.positive law
    (code.modalSupport model) (QProb.scale (n+2) d) (code.modal_taylor_radius_small model near)
    (code.modal_pmf_error model fit)).1
  have saving := (le_congr (equiv_refl _) (equiv_symm (code.cliqueProduct_saving_eq_modal many parameter parameterSmall))).mp taylor
  exact le_trans ((le_congr left right).mp together) (add_le_add saving (le_refl _))

private theorem polynomial_mesh_error (d budget : QProb)
    (bound : QProb.LE d budget) (unit : QProb.LE budget QProb.one)
    (unused : QProb.LE budget (QProb.add d (cubeQ budget))) :
    LE (code.cliqueSavingPolynomial many budget)
      (add (code.cliqueSavingPolynomial many d) (cubicRemainder code.precisionError budget)) := by
  let a := qreal code.quadraticCoefficient
  let c := sub (qreal (code.cliqueThird many)) code.oneFlipThird
  let N := code.grid.cells.length
  let b := qnat (N*N)
  let y := qreal budget
  let x := qreal d
  let tail := cb y
  have distance : LE (sub y x) tail := by
    apply (add_le_iff_le_sub y (neg x) tail).mpr
    have order := (le_congr (equiv_refl _) (equiv_trans (equiv_symm (qreal_add _ _))
      (add_congr (equiv_refl _) (equiv_symm (qreal_cube _))))).mp (qreal_le unused)
    exact (le_congr (equiv_refl _) (equiv_trans (add_comm _ _) (add_congr (equiv_refl _) (equiv_symm (neg_neg _))))).mp order
  have estimate := quadraticCubic_interpolate a c b x y (qreal_le (QProb.zero_le d)) (qreal_le bound) (qreal_le unit)
    distance (qreal_le (QProb.zero_le code.quadraticCoefficient)) (qnat_nonneg (N*N)) (code.cliqueCoefficient_bounds many).2
  have doubleA : Equiv (mul (qnat 2) a) (qnat (N-1)) :=
    equiv_trans (qreal_mul _ _) (qreal_equiv (by
      change (2*(N-1))*1 = (N-1)*(1*2)
      simp only [Nat.one_mul,Nat.mul_comm]))
  exact (le_congr (equiv_refl _) (add_congr (equiv_refl _) (mul_congr
    (equiv_trans (add_congr doubleA (qnat_mul _ _)) (qnat_add _ _)) (equiv_refl _)))).mp estimate

private theorem certainWitness_saving_zero : Equiv (code.naturalSaving code.certainWitness) zero := by
  have e := (ExactLog.sub_equiv_zero_iff _ _).mpr (ExactLog.equiv_symm code.certainWitness_cost)
  have lift := ExactLog.interpret_ofSignedRatio SignedRatio.zero
  rw [ExactLog.ofSignedRatio_zero] at lift
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_congr e) lift) (equiv_refl _)) (zero_mul _)

/-- A rational feasible witness reaches the cubic frontier to fourth
order at the declared at-least acceptance budget. At zero budget the
witness has certain acceptance. For positive budgets it has actual
rejection within `epsilon³` of the budget and exact accepted uniformity. -/
theorem exists_cubic_witness (budget : QProb) (small : QProb.LE budget code.quadraticRejectionRadius) :
    ∃ witness : Protocol (Word n) n,
      code.Feasible witness (otherMass budget) ∧
      QProb.LE (code.rejection witness) budget ∧ QProb.LE budget (QProb.add (code.rejection witness) (cubeQ budget)) ∧
      LE (code.cliqueSavingPolynomial many budget)
        (add (code.naturalSaving witness) (cubicRemainder code.cubicWitnessConstant budget)) := by
  have unit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.mul_one,Nat.one_mul] using Nat.le_of_lt (code.quadraticBudget_supported budget small)
  by_cases positive : 0 < budget.num
  · obtain ⟨parameter,parameterSmall,fit,lower,upper⟩ := code.exists_cliqueProduct_rate many budget positive small
    let w := code.cliqueProduct many parameter
    let d := code.rejection w
    have actual := code.cliqueProduct_saving_lower many parameter parameterSmall fit (QProb.le_trans lower small)
    have interpolate := code.polynomial_mesh_error many d budget lower unit upper
    refine ⟨w,fit,lower,upper,le_trans interpolate ?_⟩
    have sum := add_le_add (le_trans actual (add_le_add (le_refl _) (cubicRemainder_mono _ lower)))
      (le_refl (cubicRemainder code.precisionError budget))
    exact (le_congr (equiv_refl _) (equiv_trans (add_assoc _ _ _)
      (add_congr (equiv_refl _) (cubicRemainder_add code.actualWitnessError code.precisionError budget)))).mp sum
  · let w := code.certainWitness
    have zeroBudget : QProb.Equiv budget QProb.zero := by simp [QProb.Equiv,QProb.zero,Nat.eq_zero_of_not_pos positive]
    have fit := code.certainWitness_fit (otherMass budget) (otherMass_bounded budget)
    have bound := code.rejection_le_budget w budget unit fit
    have close := QProb.le_congr (QProb.equiv_symm zeroBudget) (QProb.equiv_refl _)
      (QProb.zero_le (QProb.add (code.rejection w) (cubeQ budget)))
    have realZero := qreal_equiv zeroBudget
    have valueZero : Equiv (code.cliqueSavingPolynomial many budget) zero := by
      unfold cliqueSavingPolynomial quadraticCubic
      have sqZero := equiv_trans (mul_congr realZero realZero) (zero_mul zero)
      have cbZero : Equiv (cb (qreal budget)) zero :=
        equiv_trans (mul_congr realZero (equiv_refl (sq (qreal budget)))) (zero_mul _)
      exact equiv_trans (add_congr (equiv_trans (mul_congr (equiv_refl _) sqZero) (mul_zero _))
        (equiv_trans (mul_congr (equiv_refl _) cbZero) (mul_zero _))) (zero_add _)
    have remainderPos : LE zero (cubicRemainder code.cubicWitnessConstant budget) :=
      mul_nonnegative (qnat_nonneg _) (square_nonnegative _)
    refine ⟨w,fit,bound,close,?_⟩
    exact (le_congr (equiv_symm valueZero) (add_congr (equiv_symm code.certainWitness_saving_zero) (equiv_refl _))).mp
      ((le_congr (zero_add _) (equiv_refl _)).mp (add_le_add (le_refl zero) remainderPos))

/-- A common fourth-order allowance for the universal upper bound on
saving and the rational feasibility witness. -/
def cubicFrontierConstant : Nat := code.cubicConverseConstant+code.cubicWitnessConstant

/-- Sharp near-certainty expansion for the optimum seed cost, stated
as a uniform converse and a rational witness. No optimum needs to be
attained. Both statements use the same polynomial and remainder
constant independent of seed size, positive masses, and denominators. -/
theorem cubic_frontier (budget : QProb) (small : QProb.LE budget code.quadraticRejectionRadius) :
    (∀ {Z : Type u} [DecidableEq Z] (candidate : Protocol Z n), code.Feasible candidate (otherMass budget) →
      LE (code.naturalSaving candidate) (add (code.cliqueSavingPolynomial many budget)
        (cubicRemainder code.cubicFrontierConstant budget))) ∧
      ∃ witness : Protocol (Word n) n, code.Feasible witness (otherMass budget) ∧
        LE (code.cliqueSavingPolynomial many budget) (add (code.naturalSaving witness)
          (cubicRemainder code.cubicFrontierConstant budget)) := by
  refine ⟨fun candidate fit => le_trans (code.naturalSaving_le_cubic_budget candidate budget many small fit)
    (add_le_add (le_refl _) (cubicRemainder_grow (Nat.le_add_right _ _) _)),?_⟩
  obtain ⟨w,fit,_,_,estimated⟩ := code.exists_cubic_witness many budget small
  exact ⟨w,fit,le_trans estimated (add_le_add (le_refl _) (cubicRemainder_grow (Nat.le_add_left _ _) _))⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
