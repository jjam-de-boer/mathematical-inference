import Thesis.Probability.Distros.SharedSeedFixedRateCellLedger
import Thesis.Probability.Distros.SharedSeedFixedRateReadoutScore

/-!
# The outside entropy ledger on the actual code

The outside list contains exactly the edge words and the private filler
words. Each accepted cell subtracts its residual tail tickets from the
uniform cap to recover the selected label's contribution. No proposal
that the code rejects enters this accepted-mass sum.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

local instance outsideWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- The guard block is listed separately so that the tail ledger can keep
outside scores while discarding the nonpositive parity residual scores. -/
def parityWords : List (Word (dimension graph)) :=
  (Parity.code (parityFree graph)).grid.cells.map (parityWord graph)

def outsideWords : List (Word (dimension graph)) :=
  ((GraphCode.edges graph).map (edgeWord graph)) ++
    ((List.finRange (fillerCount graph)).map (fillerWord graph))

theorem words_partition : words graph = (parityWords graph) ++ (outsideWords graph) := by
  simp only [words,parityWords,outsideWords,List.append_assoc]

theorem outsideWord_in {w : Word (dimension graph)} (seen : w ∈ outsideWords graph) :
    w ∈ words graph := by
  rw [words_partition]
  exact List.mem_append_right _ seen

private theorem not_both {w : Word (dimension graph)} (guard : w ∈ parityWords graph)
    (other : w ∈ outsideWords graph) : False := by
  have unique := words_nodup graph
  rw [words_partition] at unique
  exact (List.nodup_append.mp unique).2.2 w guard w other rfl

/-- The selected component's outside mass is the sum of the removed
cell tickets on the same denominator used by the modal readout. -/
theorem removedCell_tickets_sum (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    let used := (outsideWords graph).map (fun w => cellTickets graph model-tailAcceptedCount graph model z w)
    QProb.Equiv ⟨used.sum,model.tagged.den,model.tagged.den_pos⟩ (outsideParity graph model z) := by
  intro used
  let replaced := fun w => (⟨cellTickets graph model-tailAcceptedCount graph model z w,
    model.tagged.den,model.tagged.den_pos⟩ : QProb)
  have byCell : QProb.Equiv (QProb.listSum ((outsideWords graph).map (weightedCell graph model z)))
      (QProb.listSum ((outsideWords graph).map replaced)) := by
    exact qprob_listSum_map_congr_on_mem _ _ _ (fun w seen =>
      (removedCell_tickets graph model z fit exactRate listed w (outsideWord_in graph seen)).2)
  have normalize := QProb.listSum_mk_same_den model.tagged.den model.tagged.den_pos used
  change QProb.Equiv (QProb.listSum (used.map (fun x => ⟨x,model.tagged.den,model.tagged.den_pos⟩))) _ at normalize
  have append : QProb.Equiv (QProb.listSum ((outsideWords graph).map (weightedCell graph model z)))
      (outsideParity graph model z) := by
    simp only [outsideWords,List.map_append,List.map_map,Function.comp_def,outsideParity,graphMass,fillerMass]
    exact QProb.listSum_append _ _
  rw [show used.map (fun x => (⟨x,model.tagged.den,model.tagged.den_pos⟩ : QProb)) =
      (outsideWords graph).map replaced from by simp only [used,replaced,List.map_map,Function.comp_def]] at normalize
  exact QProb.equiv_trans (QProb.equiv_symm normalize) (QProb.equiv_trans (QProb.equiv_symm byCell) append)

private theorem nat_le_sum (values : List Nat) (a : Nat) (seen : a ∈ values) :
    a ≤ values.sum := by
  induction values with
  | nil => cases seen
  | cons h t ih =>
    rcases List.mem_cons.mp seen with here | later
    · subst h
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

/-- A bound of half a uniform cell on the entire outside mass implies
the half-cell lower bound at every outside residual. -/
theorem outside_residual_half (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (half : QProb.LE (QProb.scale 2 (outsideParity graph model z)) (cellMass graph))
    (w : Word (dimension graph)) (seen : w ∈ outsideWords graph) :
    cellTickets graph model ≤ 2*tailAcceptedCount graph model z w := by
  let b := tailAcceptedCount graph model z w
  let B := cellTickets graph model
  let tickets : QProb := ⟨B-b,model.tagged.den,model.tagged.den_pos⟩
  let cap : QProb := ⟨B,model.tagged.den,model.tagged.den_pos⟩
  have removed := removedCell_tickets graph model z fit exactRate listed w (outsideWord_in graph seen)
  have sum := removedCell_tickets_sum graph model z fit exactRate listed
  let grid := outsideWords graph
  let f := fun u => B-tailAcceptedCount graph model z u
  have cellLe : B-b ≤ (grid.map f).sum := by
    have mem : f w ∈ grid.map f := List.mem_map_of_mem seen
    apply nat_le_sum _ _ mem
  have mapped : QProb.LE tickets (outsideParity graph model z) :=
    QProb.le_congr (QProb.equiv_refl _) sum
      (QProb.le_of_same_den (p := tickets) rfl cellLe)
  have bound : QProb.LE (QProb.scale 2 tickets) cap := QProb.le_congr (QProb.equiv_refl _)
    (QProb.equiv_symm (cellTickets_exact graph model fit exactRate))
    (QProb.le_trans (QProb.scale_le_scale 2 mapped) half)
  change (2*(B-b))*model.tagged.den ≤ B*model.tagged.den at bound
  have raw := Nat.le_of_mul_le_mul_right bound model.tagged.den_pos
  have room : b ≤ B := removed.1
  change B ≤ 2*b
  omega

/-- Actual modal readout scores keep only outside residual scores and
pay at most six times the unconditional rejection of the tail. -/
theorem modal_scores_le_outside (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (Tsmall : QProb.LE (QProb.scale 2 (outsideParity graph model z)) (cellMass graph)) :
    let B := cellTickets graph model
    let Bpos := cellTickets_positive graph model fit exactRate
    let score := fun a => massScoreNats B a Bpos
    let R := eventMass model.tagged.atoms (tailReject graph z)
    LE (listSum ((words graph).map (fun w => score (tailModalCount graph model z w))))
      (add (listSum ((outsideWords graph).map (fun w => score (tailAcceptedCount graph model z w))))
        (mul (readMass (QProb.ofNat 6)) (readMass (QProb.ofNat R)))) := by
  intro B Bpos score R
  let f := fun w => score (tailAcceptedCount graph model z w)
  let outside := fun w : Word (dimension graph) => decide (w ∈ outsideWords graph)
  let kept := fun w => if outside w then f w else zero
  have residual := modal_scores_le_residual (words graph) outside B R Bpos
    (tailModalCount graph model z) (tailAcceptedCount graph model z)
    (fun w seen => ⟨(removedCell_tickets graph model z fit exactRate listed w seen).1,
      modalCount_le_six graph model z fit exactRate listed large w seen⟩)
    (fun w _ yes => outside_residual_half graph model z fit exactRate listed Tsmall w (of_decide_eq_true yes))
    (tail_discrepancies graph model z).1 (tail_discrepancies graph model z).2
  have zeroParity : Equiv (listSum ((parityWords graph).map kept)) zero := by
    refine equiv_trans (listSum_map_congr _ _ (fun _ => zero) (fun w seen => ?_)) ?_
    · have off : outside w = false := decide_eq_false (not_both graph seen)
      simp only [kept,off,Bool.false_eq_true,if_false]
      exact equiv_refl _
    · generalize (parityWords graph) = grid
      induction grid with
      | nil => exact equiv_refl _
      | cons w tail ih => exact equiv_trans (add_congr (equiv_refl _) ih) (add_zero _)
  have link : Equiv (listSum ((words graph).map kept)) (listSum ((outsideWords graph).map f)) := by
    rw [words_partition, List.map_append]
    refine equiv_trans (listSum_append _ _) (equiv_trans
      (add_congr zeroParity (listSum_map_congr _ _ _ (fun w seen => ?_))) (zero_add _))
    have here : outside w = true := decide_eq_true seen
    simp only [kept,here,if_true]
    exact equiv_refl _
  exact (le_congr (equiv_refl _) (add_congr link (equiv_refl _))).mp residual

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
