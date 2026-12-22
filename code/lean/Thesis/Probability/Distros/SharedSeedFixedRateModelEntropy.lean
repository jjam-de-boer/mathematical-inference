import Thesis.Probability.Distros.SharedSeedFixedRateAccounting
import Thesis.Probability.Distros.SharedSeedFixedRateHeadEntropy
import Thesis.Probability.Distros.SharedSeedFixedRateOutside
import Thesis.Probability.Distros.SharedSeedFixedRateResidualSum

/-!
# Entropy accounting for the actual fixed-rejection protocol

The selected component and the modal readout together carry the complete
seed weight. Their entropy ledger is constructed on one tagged ticket
denominator. All conversions back to the original accepted cell,
outside mass and tail rejection are exact rational identities.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

local instance modelEntropyWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

private abbrev natValue (n : Nat) : ConstructiveReal := readMass (QProb.ofNat n)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- Natural-log price of a single unconditional accepted cell. -/
def cellReferencePrice : ConstructiveReal :=
  logNats (positiveMass (cellMass graph) (by decide : 0 < 2)).inv

private def outsideTickets : Nat :=
  ((outsideWords graph).map (fun w => cellTickets graph model-tailAcceptedCount graph model z w)).sum

/-- Rational form of the quadratic transfer debit. Its value is
the squared outside accepted mass divided by the uniform cell mass. -/
def outsideDebit (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate) : QProb :=
  ⟨outsideTickets graph model z * outsideTickets graph model z,
    cellTickets graph model * model.tagged.den,
    Nat.mul_pos (cellTickets_positive graph model fit exactRate) model.tagged.den_pos⟩

theorem outsideDebit_value (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    Equiv (readMass (cellMass graph)*ᶜreadMass (outsideDebit graph model z fit exactRate))
      (readMass (outsideParity graph model z)*ᶜreadMass (outsideParity graph model z)) := by
  let c : QProb := ⟨cellTickets graph model,model.tagged.den,model.tagged.den_pos⟩
  let T : QProb := ⟨outsideTickets graph model z,model.tagged.den,model.tagged.den_pos⟩
  let D := outsideDebit graph model z fit exactRate
  have cap := cellTickets_exact graph model fit exactRate
  have sum := removedCell_tickets_sum graph model z fit exactRate listed
  have normalized : QProb.Equiv (QProb.mul c D) (QProb.mul T T) := by
    change (cellTickets graph model*(outsideTickets graph model z*outsideTickets graph model z))*
      (model.tagged.den*model.tagged.den) =
      (outsideTickets graph model z*outsideTickets graph model z)*
      (model.tagged.den*(cellTickets graph model*model.tagged.den))
    ac_rfl
  exact equiv_trans (mul_congr (readMass_equiv (QProb.equiv_symm cap)) (equiv_refl _))
    (equiv_trans (equiv_symm (readMass_mul c D))
      (equiv_trans (readMass_equiv normalized)
        (equiv_trans (readMass_mul T T) (mul_congr (readMass_equiv sum) (readMass_equiv sum)))))

private theorem common_price (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate) :
    Equiv (logNats ⟨model.tagged.den,cellTickets graph model,model.tagged.den_pos,
      cellTickets_positive graph model fit exactRate⟩) (cellReferencePrice graph) := by
  have shape := cellTickets_exact graph model fit exactRate
  have compare : PositiveRatio.Equiv ⟨model.tagged.den,cellTickets graph model,
      model.tagged.den_pos,cellTickets_positive graph model fit exactRate⟩
      (positiveMass (cellMass graph) (by decide : 0 < 2)).inv := by
    change model.tagged.den*(cellMass graph).num = (cellMass graph).den*cellTickets graph model
    change cellTickets graph model*(cellMass graph).den = (cellMass graph).num*model.tagged.den at shape
    rw [Nat.mul_comm model.tagged.den, Nat.mul_comm (cellMass graph).den]
    exact shape.symm
  exact mul_congr (ExactLog.interpret_congr ((ExactLog.log_equiv_log_iff _ _).mpr compare))
    (equiv_refl lnTwo)

set_option maxHeartbeats 600000 in
private theorem normalized_tail_count :
    let weights := (words graph).map (tailModalCount graph model z)
    Equiv (natValue weights.sum) (natValue model.tagged.den*ᶜ(one-ᶜreadMass (model.seed.pmf z))) := by
  intro weights
  let q : QProb := ⟨weights.sum,model.tagged.den,model.tagged.den_pos⟩
  let w := model.seed.pmf z
  have count := QProb.listSum_mk_same_den model.tagged.den model.tagged.den_pos weights
  rw [show weights.map (fun x => (⟨x,model.tagged.den,model.tagged.den_pos⟩ : QProb)) =
      (words graph).map (tailModalMass graph model z) from by
        simp only [weights,List.map_map,Function.comp_def]
        rfl] at count
  have normal := QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl w) (QProb.equiv_symm count))
    (modal_entropy_mass_balance graph model z)
  have both : Equiv (readMass w+ᶜreadMass q) one :=
    equiv_trans (equiv_symm (readMass_add w q)) (readMass_equiv normal)
  have complement : Equiv (readMass q) (one-ᶜreadMass w) := equiv_trans
    (polynomialIdentity 2 [readMass w,readMass q]
      pv[1] (pv[0]+ₚpv[1]-ₚpv[0]) (by decide +kernel))
    (add_congr both (equiv_refl (neg (readMass w))))
  exact equiv_trans (equiv_symm (denominator_mul_mass q)) (mul_congr (equiv_refl _) complement)

set_option maxHeartbeats 700000 in
/-- The selected weight and outside acceptance yield the sharp
unconditional entropy ledger. The remaining seeds retain their original
masses throughout. The outside half-cell bound follows separately
from the actual odds allowance and the code's choice of radius. -/
theorem selected_entropy_ledger (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (Tsmall : QProb.LE (QProb.scale 2 (outsideParity graph model z)) (cellMass graph)) :
    (headEntropy (model.seed.pmf z) (cellReferencePrice graph)
      +ᶜreadMass (outsideParity graph model z)
      -ᶜreadMass (outsideDebit graph model z fit exactRate)
      -ᶜqr[6,1]*ᶜreadMass (remainingRejection graph model z)) ≤ᶜ (model.cost.interpret*ᶜlnTwo) := by
  let seed := model.seed.pmf z
  let den := model.tagged.den
  let denPos := model.tagged.den_pos
  let B := cellTickets graph model
  let Bpos := cellTickets_positive graph model fit exactRate
  let R := eventMass model.tagged.atoms (tailReject graph z)
  let U := outsideTickets graph model z
  let f := fun w => massScoreNats B w Bpos
  let tails := (words graph).map (tailModalCount graph model z)
  let H := model.cost.interpret*ᶜlnTwo
  let h := entropyNatsCell seed
  let g := cellReferencePrice graph
  let tail := listSum (tails.map (fun t => entropyNatsCell ⟨t,den,denPos⟩))
  let S := listSum (tails.map f)
  let V := listSum ((outsideWords graph).map (fun w => f (tailAcceptedCount graph model z w)))
  let w := readMass seed
  have readout : (h+ᶜtail) ≤ᶜ H := by
    simpa only [h,tail,H,tails,List.map_map,Function.comp_def,tailModalMass] using modal_entropy_le_seed graph model z
  have hd : Equiv (natValue den*ᶜtail+ᶜS) (natValue den*ᶜ(one-ᶜw)*ᶜg) :=
    equiv_trans (counted_entropy_scores den B denPos Bpos tails)
      (mul_congr (normalized_tail_count graph model z) (common_price graph model fit exactRate))
  have score : S ≤ᶜ (V+ᶜqr[6,1]*ᶜnatValue R) := by
    simpa only [S,V,tails,List.map_map,Function.comp_def,f] using
      modal_scores_le_outside graph model z fit exactRate listed large Tsmall
  have preserved : (natValue B*ᶜV) ≤ᶜ (natValue U*ᶜnatValue U-ᶜnatValue B*ᶜnatValue U) :=
    residual_scores_quadratic B Bpos (outsideWords graph) (tailAcceptedCount graph model z)
      (fun a seen => (removedCell_tickets graph model z fit exactRate listed a (outsideWord_in graph seen)).1)
  have lower := entropy_tail_accounting den B denPos Bpos h g tail H w S V U R readout hd score preserved
  have T := readMass_equiv (removedCell_tickets_sum graph model z fit exactRate listed)
  have rejected := readMass_equiv (tail_rejection_equiv graph model z listed)
  exact (le_congr (add_congr (add_congr (add_congr (equiv_refl _) T) (equiv_refl _))
    (neg_congr (mul_congr (equiv_refl _) rejected))) (equiv_refl _)).mp lower

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
