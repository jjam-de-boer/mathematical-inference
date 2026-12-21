import Thesis.Probability.Distros.SharedSeedTargetConcentration
import Thesis.Probability.Distros.SharedSeedTargetFlipObjective

/-!
# Exact entropy weights on directed accepted transfers

An accepted move from a modal word to a different word contributes
the log ratio of those two reference cells. Each move belongs to
one ordered pair and is counted once. Splitting the sum by a seed
event isolates the dominant components from the discarded labels.
A bound on the discarded labels charges their total mass once,
independently of the number of ordered pairs in the code.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance scoreWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private theorem transpose_sum (sources : List A) (destinations : List B) (entries : A → B → ExactLog) :
    ExactLog.Equiv
      (ExactLog.listSum (sources.map (fun x => ExactLog.listSum (destinations.map (entries x)))))
      (ExactLog.listSum (destinations.map (fun y => ExactLog.listSum (sources.map (fun x => entries x y))))) := by
  induction sources with
  | nil =>
    simp only [List.map_nil,ExactLog.listSum,ExactLog.listSum_map_zero]
    exact ExactLog.equiv_refl _
  | cons x rest ih =>
    simp only [List.map_cons,ExactLog.listSum]
    exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) ih)
      (ExactLog.equiv_symm (ExactLog.listSum_map_add destinations (entries x)
        (fun y => ExactLog.listSum (rest.map (fun z => entries z y)))))

private theorem scale_sub (weight : QProb) (first second : ExactLog) :
    ExactLog.Equiv (ExactLog.scaleRatio weight (ExactLog.sub first second))
      (ExactLog.sub (ExactLog.scaleRatio weight first) (ExactLog.scaleRatio weight second)) := by
  have split := ExactLog.scaleRatio_add_value weight first (ExactLog.neg second)
  rw [ExactLog.scaleRatio_neg] at split
  exact split

/-- The selected part of the transfer ledger, scored by destination
surprisal minus source surprisal. -/
def directedScore (seedEvent : Event Z) (score : Word n → ExactLog) : ExactLog :=
  ExactLog.listSum (code.grid.cells.map (fun first =>
    ExactLog.listSum (code.grid.cells.map (fun second =>
      ExactLog.scaleRatio (code.directedTransfer model seedEvent first second)
        (ExactLog.sub (score second) (score first))))))

private theorem sum_rows_score (mask : Event Z) (score : Word n → ExactLog) (x : Word n) :
    ExactLog.Equiv
      (ExactLog.listSum (code.grid.cells.map (fun y => ExactLog.scaleRatio
        (code.directedTransfer model mask x y) (score x))))
      (ExactLog.scaleRatio (model.tagged.probVal (fibreEvent (code.modal model ∘ Prod.fst)
        (fun p => mask p.1 && code.transferEvent model p) x)) (score x)) := by
  have factor := ExactLog.listSum_scaleRatio_weights (code.grid.cells.map (code.directedTransfer model mask x))
    (score x)
  rw [List.map_map] at factor
  exact ExactLog.equiv_trans factor
    (ExactLog.scaleRatio_weight_congr (code.directedTransfer_sum_destinations model mask x) _)

private theorem sum_columns_score (mask : Event Z) (score : Word n → ExactLog) (y : Word n) :
    ExactLog.Equiv
      (ExactLog.listSum (code.grid.cells.map (fun x => ExactLog.scaleRatio
        (code.directedTransfer model mask x y) (score y))))
      (ExactLog.scaleRatio (model.tagged.probVal (fibreEvent (code.acceptedReadout ∘ Prod.snd)
        (fun p => mask p.1 && code.transferEvent model p) y)) (score y)) := by
  have factor := ExactLog.listSum_scaleRatio_weights
    (code.grid.cells.map (fun x => code.directedTransfer model mask x y)) (score y)
  rw [List.map_map] at factor
  exact ExactLog.equiv_trans factor
    (ExactLog.scaleRatio_weight_congr (code.directedTransfer_sum_sources model mask y) _)

/-- The full directed score equals the weighted incoming mass less
the weighted outgoing mass, with a sign for every ordered transfer. -/
theorem directedScore_eq_net (score : Word n → ExactLog) :
    ExactLog.Equiv (code.directedScore model (fun _ => true) score)
      (ExactLog.sub
        (ExactLog.listSum (code.grid.cells.map (fun w => ExactLog.scaleRatio (code.transferTo model w) (score w))))
        (ExactLog.listSum (code.grid.cells.map (fun w => ExactLog.scaleRatio (code.transferFrom model w) (score w))))) := by
  let cells := code.grid.cells
  let t := code.directedTransfer model (fun _ => true)
  let into := fun x y => ExactLog.scaleRatio (t x y) (score y)
  let out := fun x y => ExactLog.scaleRatio (t x y) (score x)
  let inRow := fun x => ExactLog.listSum (cells.map (into x))
  let outRow := fun x => ExactLog.listSum (cells.map (out x))
  have splitRow (x : Word n) :
      ExactLog.Equiv (ExactLog.listSum (cells.map (fun y => ExactLog.scaleRatio (t x y)
        (ExactLog.sub (score y) (score x))))) (ExactLog.sub (inRow x) (outRow x)) :=
    ExactLog.equiv_trans (ExactLog.listSum_map_congr cells _ _ (fun y _ => scale_sub (t x y) (score y) (score x)))
      (ExactLog.listSum_map_sub cells (into x) (out x))
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr cells _ _ (fun x _ => splitRow x)) ?_
  refine ExactLog.equiv_trans (ExactLog.listSum_map_sub cells inRow outRow) ?_
  have inbound := transpose_sum cells cells into
  have incoming := ExactLog.equiv_trans inbound (ExactLog.listSum_map_congr cells _ _ (fun y _ =>
    by simpa only [cells,t,into,Bool.true_and,transferTo] using sum_columns_score code model (fun _ => true) score y))
  have outgoing := ExactLog.listSum_map_congr cells outRow
    (fun x => ExactLog.scaleRatio (code.transferFrom model x) (score x))
    (fun x _ => by simpa only [cells,t,out,outRow,Bool.true_and,transferFrom] using
      sum_rows_score code model (fun _ => true) score x)
  exact ExactLog.add_congr incoming (ExactLog.neg_congr outgoing)

/-- The repaired ledger to modal entropy gain is precisely its KL
residual plus the sum of log mass ratios of actual accepted moves. -/
theorem modal_entropy_gain_eq_KL_add_directedScore
    (positive : (code.rejectionLedger model).GridPositive code.grid) :
    let B := code.rejectionLedger model
    let P := model.seed.map (code.modal model)
    let bs := code.rejectionLedger_support model
    let ps := code.modalSupport model
    ExactLog.Equiv (ExactLog.sub (B.entropy code.grid bs) (P.entropy code.grid ps))
      (ExactLog.add (P.relativeEntropy B code.grid ps bs positive)
        (code.directedScore model (fun _ => true) (targetScore B))) := by
  intro B P bs ps
  exact ExactLog.equiv_trans (code.modal_entropy_gain_eq_KL_add_directed model positive)
    (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.equiv_symm
      (code.directedScore_eq_net model (targetScore B))))

/-- The same seed partition splits the score of the whole ledger.
This avoids resumming a nondominant seed at each modal cell. -/
theorem directedScore_split (mask : Event Z) (score : Word n → ExactLog) :
    ExactLog.Equiv (code.directedScore model (fun _ => true) score)
      (ExactLog.add (code.directedScore model mask score) (code.directedScore model (complement mask) score)) := by
  let cells := code.grid.cells
  let item := fun (gate : Event Z) x y => ExactLog.scaleRatio (code.directedTransfer model gate x y)
    (ExactLog.sub (score y) (score x))
  let rows := fun gate x => ExactLog.listSum (cells.map (item gate x))
  have splitCell (x y : Word n) : ExactLog.Equiv (item (fun _ => true) x y)
      (ExactLog.add (item mask x y) (item (complement mask) x y)) :=
    ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr (code.directedTransfer_split model mask x y) _)
      (ExactLog.scaleRatio_add_weight _ _ _)
  have splitRow (x : Word n) : ExactLog.Equiv (rows (fun _ => true) x)
      (ExactLog.add (rows mask x) (rows (complement mask) x)) :=
    ExactLog.equiv_trans (ExactLog.listSum_map_congr cells _ _ (fun y _ => splitCell x y))
      (ExactLog.listSum_map_add cells _ _)
  exact ExactLog.equiv_trans (ExactLog.listSum_map_congr cells _ _ (fun x _ => splitRow x))
    (ExactLog.listSum_map_add cells _ _)

/-- A bound on the score of any directed move gives a bound in terms
of the proposal mass of the selected seed event. A term with negative
log ratio is also covered. -/
theorem directedScore_le_seed_mass (seedEvent : Event Z) (score : Word n → ExactLog) (cap : ExactLog)
    (nonnegative : ExactLog.LE ExactLog.zero cap)
    (bounds : ∀ x ∈ code.grid.cells, ∀ y ∈ code.grid.cells, ExactLog.LE (ExactLog.sub (score y) (score x)) cap) :
    ExactLog.LE (code.directedScore model seedEvent score)
      (ExactLog.scaleRatio (model.seed.record.probVal seedEvent) cap) := by
  let cells := code.grid.cells
  let mass := fun p : Z × Word n => seedEvent p.1 && code.transferEvent model p
  let f := code.modal model ∘ (Prod.fst : Z × Word n → Z)
  let rowMass := fun x => model.tagged.probVal (fibreEvent f mass x)
  let rowCap := fun x => ExactLog.scaleRatio (rowMass x) cap
  have scored (x : Word n) (live : x ∈ cells) :
      ExactLog.LE (ExactLog.listSum (cells.map (fun y => ExactLog.scaleRatio
        (code.directedTransfer model seedEvent x y) (ExactLog.sub (score y) (score x))))) (rowCap x) := by
    have capSum := sum_rows_score code model seedEvent (fun _ => cap) x
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) capSum).mp
      (ExactLog.listSum_map_le cells _ _ (fun y found => ExactLog.scaleRatio_mono _ (bounds x live y found)))
  have rows := ExactLog.listSum_map_le cells _ _ scored
  have factor := ExactLog.listSum_scaleRatio_weights (cells.map rowMass) cap
  rw [List.map_map] at factor
  have massSum := QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres f mass cells
    code.grid.distinct (fun p => code.modal_in model p.1))
  have capEq := ExactLog.equiv_trans factor (ExactLog.scaleRatio_weight_congr massSum cap)
  have seedBound := QProb.le_congr (QProb.equiv_refl _) (model.tagged_seed_marginal seedEvent)
    (model.tagged.probVal_mono mass (fun p => seedEvent p.1) (fun _ found => (Bool.and_eq_true_iff.mp found).1))
  let base := model.tagged.probVal mass
  let upper := model.seed.record.probVal seedEvent
  let slack := QProb.sub upper base seedBound
  have addBack : QProb.Equiv (QProb.add base slack) upper :=
    QProb.equiv_trans (QProb.add_comm _ _) (QProb.sub_add upper base seedBound)
  have pay : ExactLog.Equiv (ExactLog.add (ExactLog.scaleRatio base cap) (ExactLog.scaleRatio slack cap))
      (ExactLog.scaleRatio upper cap) :=
    ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight _ _ _))
      (ExactLog.scaleRatio_weight_congr addBack _)
  exact ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _) capEq).mp rows)
    ((ExactLog.le_congr (ExactLog.equiv_refl _) pay).mp
      (ExactLog.le_add_of_nonneg_right _ _ (ExactLog.scaleRatio_nonnegative _ nonnegative)))

/-- A directed transfer from a selected dominant label is precisely
its seed mass times its physical output probability. All other
seeds at the source cell are excluded by the dominant-label gate. -/
theorem directedTransfer_dominant_cell (source destination : Word n) (destIn : destination ∈ code.grid.cells)
    (apart : destination ≠ source) (z : Z) (listed : z ∈ model.grid.cells)
    (rawSource : code.modal model z = source)
    (selected : model.seed.dominantLabel (code.modal model) model.grid source = some z) :
    QProb.Equiv (code.directedTransfer model
      (complement (model.seed.nondominant (code.modal model) model.grid)) source destination)
      (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent destination))) := by
  let f := code.modal model ∘ (Prod.fst : Z × Word n → Z)
  let g := code.acceptedReadout ∘ (Prod.snd : Z × Word n → Word n)
  let gate := complement (model.seed.nondominant (code.modal model) model.grid)
  let event := fibreEvent f (fibreEvent g (fun p => gate p.1 && code.transferEvent model p) destination) source
  let cell := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent destination))
  have destOK : code.accept destination = true := (code.accepts_iff destination).mpr destIn
  have keep : gate z = true := by
    change (!decide (model.seed.dominantLabel (code.modal model) model.grid (code.modal model z) ≠ some z)) = true
    rw [rawSource,selected]
    simp
  have chosen : (fun w => event (z,w)) = singletonEvent destination := by
    funext w
    by_cases inCell : w = destination
    · subst w
      simp only [event,f,g,fibreEvent,Function.comp_apply,rawSource,decide_true,keep,transferEvent,destOK,
        decide_eq_true apart,Code.acceptedReadout,singletonEvent,if_true,Bool.true_and]
    · have off : event (z,w) = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        have stage := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2
        have matched := of_decide_eq_true stage.1
        have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp stage.2).2).1
        change code.acceptedReadout w = destination at matched
        change code.accept w = true at accepted
        rw [Code.acceptedReadout,if_pos accepted] at matched
        exact inCell matched
      simp only [off,singletonEvent,decide_eq_false inCell]
  have noOther (s : Z) (different : s ≠ z) : (fun w => event (s,w)) = (fun _ => false) := by
    funext w
    apply Bool.eq_false_iff.mpr
    intro hit
    have first := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
    have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2).2).1
    change code.modal model s = source at first
    change (!decide (model.seed.dominantLabel (code.modal model) model.grid (code.modal model s) ≠ some s)) = true at live
    rw [first,selected] at live
    have same : some z = some s := by
      simpa only [Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] using live
    exact different (Option.some.inj same).symm
  have pieces (s : Z) : QProb.Equiv (QProb.mul (model.seed.pmf s)
        ((model.component s).probVal (fun w => event (s,w)))) (if s = z then cell else QProb.zero) := by
    by_cases same : s = z
    · subst s
      rw [chosen,if_pos rfl]
      exact QProb.equiv_refl _
    · rw [noOther s same,if_neg same]
      refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (model.component s).probVal_false) ?_
      simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  exact QProb.equiv_trans (model.tagged_event event) (QProb.equiv_trans
    (QProb.listSum_map_congr model.grid.cells _ _ pieces)
    (selected_seed_sum model.grid.cells model.grid.distinct z listed cell))

private def nats (s : ExactLog) : ConstructiveReal := ConstructiveReal.mul s.interpret ConstructiveReal.lnTwo

private theorem nats_eq {p q : ExactLog} (same : ExactLog.Equiv p q) :
    ConstructiveReal.Equiv (nats p) (nats q) :=
  ConstructiveReal.mul_congr (ExactLog.interpret_congr same) (ConstructiveReal.equiv_refl _)

private theorem nats_add (p q : ExactLog) :
    ConstructiveReal.Equiv (nats (ExactLog.add p q)) (ConstructiveReal.add (nats p) (nats q)) :=
  ConstructiveReal.equiv_trans (ConstructiveReal.mul_congr (ExactLog.interpret_add _ _) (ConstructiveReal.equiv_refl _))
    (ConstructiveReal.add_mul _ _ _)

private theorem nats_sub (p q : ExactLog) :
    ConstructiveReal.Equiv (nats (ExactLog.sub p q)) (ConstructiveReal.sub (nats p) (nats q)) := by
  open ConstructiveReal in
  refine equiv_trans (nats_add p (ExactLog.neg q)) (add_congr (equiv_refl _) ?_)
  exact equiv_trans (mul_congr (ExactLog.interpret_neg _) (equiv_refl _)) (neg_mul _ _)

open ConstructiveReal in
/-- The saving from any specified reference cost is the directed
transfer gain plus a KL residual, less the rejection-concentration
charge and the entropy lost in the modal projection. The partition
retains a single contribution for the chosen seed event and its
complement. -/
theorem reference_gain_eq_directed_budget
    (positive : (code.rejectionLedger model).GridPositive code.grid) (referenceCost : ExactLog) (mask : Event Z) :
    let B := code.rejectionLedger model
    let P := model.seed.map (code.modal model)
    let bs := code.rejectionLedger_support model
    let ps := code.modalSupport model
    let KL := nats (P.relativeEntropy B code.grid ps bs positive)
    let fromMask := nats (code.directedScore model mask (targetScore B))
    let fromRest := nats (code.directedScore model (complement mask) (targetScore B))
    let charge := sub (nats (B.entropy code.grid bs)) (nats referenceCost)
    Equiv (sub (nats referenceCost) (nats model.cost))
      (sub (add KL (add fromMask fromRest)) (add charge (nats (code.modalLoss model)))) := by
  intro B P bs ps KL fromMask fromRest charge
  let modal := nats (P.entropy code.grid ps)
  let spread := nats (B.entropy code.grid bs)
  let concentrated := nats referenceCost
  let loss := nats (code.modalLoss model)
  have modalChain : Equiv (nats model.cost) (add modal loss) :=
    equiv_trans (nats_eq (code.modal_entropy_chain model)) (nats_add _ _)
  have transfer : Equiv (sub spread modal) (add KL (add fromMask fromRest)) := by
    refine equiv_trans (equiv_symm (nats_sub _ _)) ?_
    refine equiv_trans (nats_eq (code.modal_entropy_gain_eq_KL_add_directedScore model positive)) ?_
    exact equiv_trans (nats_add _ _) (add_congr (equiv_refl _) (equiv_trans
      (nats_eq (code.directedScore_split model mask (targetScore B))) (nats_add _ _)))
  refine equiv_trans (add_congr (equiv_refl _) (neg_congr modalChain)) ?_
  have algebra : Equiv (sub concentrated (add modal loss)) (sub (sub spread modal) (add (sub spread concentrated) loss)) := by
    let Expr := RationalPolynomial.Expression 4
    let C : Expr := .coordinate 0
    let P : Expr := .coordinate 1
    let B : Expr := .coordinate 2
    let L : Expr := .coordinate 3
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub C (.add P L)) (.sub (.sub B P) (.add (.sub B C) L)) (by decide +kernel)
      (fun i => match i.val with | 0 => concentrated | 1 => modal | 2 => spread | _ => loss)
  exact equiv_trans algebra (add_congr transfer (equiv_refl _))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
