import Thesis.Probability.Distros.SharedSeedFixedRateBaseline
import Thesis.Probability.Distros.SharedSeedFixedRateTransfer
import Thesis.Probability.FiniteProductResponse

/-!
# The independent proposal kernel for the clique witness

The parity coordinates are fair, the filler coordinates are fixed at
zero, and the vertex coordinates use the supplied rational odds.
The final gate keeps proposals with a declared probability. This
kernel is used before the deterministic residual corrections.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open FiniteProbRecord FiniteProduct MotzkinStraus

local instance witnessWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) (odds : Fin n → QProb)
variable (keep : QProb)

/-- The Bernoulli probability corresponding to rational odds t. -/
def probabilityOfOdds (t : QProb) : QProb :=
  ⟨t.num,t.den+t.num,Nat.lt_of_lt_of_le t.den_pos (Nat.le_add_right _ _)⟩

theorem probabilityOfOdds_bounded (t : QProb) : QProb.LE (probabilityOfOdds t) QProb.one := by
  change t.num*1 ≤ 1*(t.den+t.num)
  omega

private abbrev Row := { p : QProb // QProb.LE p QProb.one }

private def witnessRows : Fin (dimension graph) → Row :=
  Fin.addCases (Fin.addCases (Fin.addCases (fun _ => ⟨Parity.half,by decide⟩)
    (fun i : Fin n => ⟨probabilityOfOdds (odds i),probabilityOfOdds_bounded (odds i)⟩))
    (fun _ : Fin (fillerWidth graph+fillerWidth graph) => ⟨QProb.zero,QProb.zero_le _⟩))
    (fun _ : Fin 1 => ⟨otherMass keep,otherMass_bounded _⟩)

def witnessBias (i : Fin (dimension graph)) : QProb := (witnessRows graph odds keep i).val

theorem witnessBias_bounded (i : Fin (dimension graph)) : QProb.LE (witnessBias graph odds keep i) QProb.one :=
  (witnessRows graph odds keep i).property

def witnessKernel : Protocol Unit (dimension graph) :=
  { Parity.fair (dimension graph) with
    chance := fun _ => witnessBias graph odds keep
    bounded := fun _ => witnessBias_bounded graph odds keep }

private theorem witness_component_eq {a : Nat} (p q : Protocol Unit a)
    (same : ∀ i, p.chance () i = q.chance () i) : p.component () = q.component () := by
  unfold Protocol.component
  apply congrArg (record a (fun _ => Bool))
  funext i
  simp only [same]

private theorem witness_unit_mass : (witnessKernel graph odds keep).seed.pmf () = QProb.one := by
  change ((Parity.fair (dimension graph)).seed.pmf ()) = QProb.one
  rfl

/-- All fair parity words have the same component probability, with
denominator twice the number of guarded cells. -/
theorem witness_parity_singleton (word : Word (parityFree graph+1)) :
    QProb.Equiv (((parityKernel graph (witnessKernel graph odds keep)).component ()).probVal
        (singletonEvent word))
      ⟨1,2*anchorCount graph,Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩ := by
  let kernel := parityKernel graph (witnessKernel graph odds keep)
  have parityLaw := witness_component_eq kernel (Parity.fair (parityFree graph+1)) (fun i => by
    simp only [kernel,parityKernel,project,parityIndex,witnessKernel,witnessBias,witnessRows,
      Fin.addCases_left,Parity.fair])
  rw [parityLaw]
  let row := fun (i : Fin (parityFree graph+1)) => (bitLaw Parity.half (by decide)).pmf (word i)
  have read (i : Fin (parityFree graph+1)) : QProb.Equiv (row i) Parity.half := by
    cases t : word i
    · simp only [row,t]
      exact bitLaw_pmf_false _ (by decide)
    · simp only [row,t]
      exact bitLaw_pmf_true _ (by decide)
  have repeatHalf (k : Nat) :
      QProb.Equiv (qProduct k (fun _ => Parity.half)) ⟨1,2^k,Nat.pow_pos (by decide)⟩ := by
    induction k with
    | zero => decide
    | succ k ih =>
      refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl Parity.half) ih) ?_
      simp only [QProb.Equiv,QProb.mul,Parity.half,Nat.mul_one,Nat.one_mul,Nat.pow_succ,Nat.mul_comm 2]
  have mass := QProb.equiv_trans ((Parity.fair _).component_word () word)
    (QProb.equiv_trans (qProduct_congr _ read) (repeatHalf _))
  have size : 2^(parityFree graph+1) = 2*anchorCount graph := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    rfl
  exact QProb.equiv_trans mass (by change 1*(2*anchorCount graph) = 1*2^(parityFree graph+1); rw [size])

/-- The probability of the all-zero filler block is one. -/
theorem witness_filler_zero :
    QProb.Equiv (((fillerKernel graph (witnessKernel graph odds keep)).component ()).probVal
      (singletonEvent GraphCode.zeroWord)) QProb.one := by
  let p := fillerKernel graph (witnessKernel graph odds keep)
  refine QProb.equiv_trans (p.component_word () GraphCode.zeroWord) ?_
  refine QProb.equiv_trans (qProduct_congr _ (fun i => ?_)) (qProduct_one _)
  change QProb.Equiv ((bitLaw (p.chance () i) (p.bounded () i)).pmf false) QProb.one
  refine QProb.equiv_trans (bitLaw_pmf_false _ (p.bounded () i)) ?_
  have deterministic : p.chance () i = QProb.zero := by
    simp only [p,fillerKernel,project,witnessKernel,witnessBias,witnessRows,
      Fin.addCases_left,Fin.addCases_right]
  rw [deterministic]
  decide

/-- The gate's zero event has exactly the declared keep probability. -/
theorem witness_gate_zero (keepBound : QProb.LE keep QProb.one) :
    QProb.Equiv (((gateKernel graph (witnessKernel graph odds keep)).component ()).probVal
      (singletonEvent GraphCode.zeroWord)) keep := by
  let p := gateKernel graph (witnessKernel graph odds keep)
  refine QProb.equiv_trans (p.component_word () GraphCode.zeroWord) ?_
  refine QProb.equiv_trans (QProb.mul_one ((bitLaw (p.chance () 0) (p.bounded () 0)).pmf false)) ?_
  refine QProb.equiv_trans (bitLaw_pmf_false _ (p.bounded () 0)) ?_
  have gate : p.chance () 0 = otherMass keep := by
    simp only [p,gateKernel,project,witnessKernel,witnessBias,witnessRows,Fin.addCases_right]
  rw [gate,otherMass_involutive keep keepBound]
  exact QProb.equiv_refl _

/-- The kernel gives every declared private filler word zero mass, as
that word has a one on a deterministic-zero filler coordinate. -/
theorem witness_filler_rejected (j : Fin (fillerCount graph)) :
    QProb.Equiv (((witnessKernel graph odds keep).component ()).probVal
      (singletonEvent (fillerWord graph j))) QProb.zero := by
  let p := witnessKernel graph odds keep
  let i := fillerIndex graph j
  let yes : Event (Word (dimension graph)) := fun v => singletonEvent true (v i)
  have top := (p.component ()).probVal_mono (singletonEvent (fillerWord graph j)) yes (fun w h => by
    have same : w = fillerWord graph j := of_decide_eq_true h
    simp only [yes,same,i,fillerWord_at_self,singletonEvent,decide_true])
  have measure := record_coordinate_probVal (dimension graph) Bool
    (fun j => QProb.bernoulliRecord (p.chance () j) (p.bounded () j)) i (singletonEvent true)
  have zero := QProb.equiv_trans measure (bitLaw_pmf_true _ (p.bounded () i))
  have deterministic : p.chance () i = QProb.zero := by
    simp only [p,i,witnessKernel,witnessBias,witnessRows,fillerIndex,Fin.addCases_left,Fin.addCases_right]
  rw [deterministic] at zero
  exact Nat.le_antisymm (QProb.le_congr (QProb.equiv_refl _) zero top) (QProb.zero_le _)

/-- The factor 1+t in the vertex Bernoulli normalization. Each
factor is strictly positive even at a vertex off the clique. -/
def vertexNormalizer : QProb := qProduct n (fun i => QProb.add QProb.one (odds i))

def wordOdds (word : Word n) : QProb :=
  qProduct n (fun i => if word i then odds i else QProb.one)

theorem wordOdds_zero : QProb.Equiv (wordOdds odds GraphCode.zeroWord) QProb.one :=
  qProduct_one n

/-- A word with just two set vertex bits contributes their two odds. -/
theorem wordOdds_pair (i j : Fin n) (apart : i ≠ j) :
    QProb.Equiv (wordOdds odds (GraphCode.pairWord i j)) (QProb.mul (odds i) (odds j)) := by
  let left := fun k => if k = i then odds i else QProb.one
  let right := fun k => if k = j then odds j else QProb.one
  have split : ∀ k, QProb.Equiv
      (if GraphCode.pairWord i j k then odds k else QProb.one) (QProb.mul (left k) (right k)) := by
    intro k
    by_cases ki : k = i
    · subst k
      simp only [GraphCode.pairWord,true_or,decide_true,if_true,left,right,if_neg apart]
      exact QProb.equiv_symm (QProb.mul_one _)
    · by_cases kj : k = j
      · subst k
        simp only [GraphCode.pairWord,or_true,decide_true,if_true,left,right,if_neg ki]
        exact QProb.equiv_symm (QProb.one_mul _)
      · have neither : ¬ (k = i ∨ k = j) := fun h => h.elim ki kj
        simp only [GraphCode.pairWord,decide_eq_false neither,Bool.false_eq_true,if_false,left,right,if_neg ki,if_neg kj]
        exact QProb.equiv_symm (QProb.mul_one _)
  refine QProb.equiv_trans (qProduct_congr n split) ?_
  refine QProb.equiv_trans (qProduct_pointwise_mul n left right) ?_
  exact QProb.mul_congr (qProduct_singleton n i _) (qProduct_singleton n j _)

set_option maxHeartbeats 600000 in
private theorem normalized_vertex (word : Word n) :
    QProb.Equiv
      (QProb.mul (vertexNormalizer odds)
        (((vertexKernel graph (witnessKernel graph odds keep)).component ()).probVal (singletonEvent word)))
      (wordOdds odds word) := by
  let p := vertexKernel graph (witnessKernel graph odds keep)
  let cell := fun i => (bitLaw (p.chance () i) (p.bounded () i)).pmf (word i)
  let factor := fun i => QProb.add QProb.one (odds i)
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (p.component_word () word)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (qProduct_pointwise_mul n factor cell)) ?_
  apply qProduct_congr
  intro i
  have chance : p.chance () i = probabilityOfOdds (odds i) := by
    simp only [p,vertexKernel,project,vertexIndex,witnessKernel,witnessBias,witnessRows,
      Fin.addCases_left,Fin.addCases_right]
  cases h : word i
  · dsimp only [cell]
    rw [h]
    have bit := bitLaw_pmf_false (p.chance () i) (p.bounded () i)
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (factor i)) bit) ?_
    rw [chance]
    simp only [factor,Bool.false_eq_true,if_false,QProb.Equiv,QProb.mul,QProb.one,
      QProb.add,otherMass,probabilityOfOdds,Nat.add_sub_cancel,Nat.one_mul,Nat.mul_one]
    ac_rfl
  · dsimp only [cell]
    rw [h]
    have bit := bitLaw_pmf_true (p.chance () i) (p.bounded () i)
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (factor i)) bit) ?_
    rw [chance]
    simp only [factor,if_true,QProb.Equiv,QProb.mul,QProb.one,QProb.add,
      probabilityOfOdds,Nat.one_mul,Nat.mul_one]
    ac_rfl

set_option maxHeartbeats 750000 in
/-- A calibrated gate cancels the independent vertex normalization.
For any chosen parity and vertex bits, and zero filler and gate bits,
the weighted singleton probability is the uniform cell mass times
the product of the odds on the set vertex bits. -/
theorem witness_calibrated_cell (heavy : QProb) (keepBound : QProb.LE keep QProb.one)
    (calibrated : QProb.Equiv (QProb.mul heavy keep)
      (QProb.mul (QProb.scale 2 (parityCapacity graph)) (vertexNormalizer odds)))
    (u : Word (parityFree graph+1)) (v : Word n) :
    QProb.Equiv (QProb.mul heavy ((witnessKernel graph odds keep).component () |>.probVal
      (singletonEvent (join (join (join u v) (GraphCode.zeroWord : Word (fillerWidth graph+fillerWidth graph)))
        (GraphCode.zeroWord : Word 1))))) (QProb.mul (cellMass graph) (wordOdds odds v)) := by
  let model := witnessKernel graph odds keep
  let K := QProb.scale 2 (parityCapacity graph)
  let G := vertexNormalizer odds
  let V := ((vertexKernel graph model).component ()).probVal (singletonEvent v)
  let cap : QProb := ⟨1,2*anchorCount graph,Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩
  let word := join (join (join u v) (GraphCode.zeroWord : Word (fillerWidth graph+fillerWidth graph)))
    (GraphCode.zeroWord : Word 1)
  have read := weighted_cell_blocks graph model () u v (GraphCode.zeroWord : Word (fillerWidth graph+fillerWidth graph))
    (GraphCode.zeroWord : Word 1)
  have normalization : QProb.Equiv (weightedCell graph model () word)
      ((model.component ()).probVal (singletonEvent word)) := by
    change QProb.Equiv (QProb.mul (model.seed.pmf ()) _) _
    rw [show model.seed.pmf () = QProb.one from witness_unit_mass graph odds keep]
    exact QProb.one_mul _
  have factored : QProb.Equiv ((model.component ()).probVal (singletonEvent word))
      (QProb.mul (QProb.mul cap V) keep) := by
    refine QProb.equiv_trans (QProb.equiv_symm normalization) (QProb.equiv_trans read ?_)
    rw [show model.seed.pmf () = QProb.one from witness_unit_mass graph odds keep]
    have cells := QProb.mul_congr (QProb.mul_congr (QProb.mul_congr (QProb.mul_congr
      (QProb.equiv_refl QProb.one) (witness_parity_singleton graph odds keep u))
      (QProb.equiv_refl V)) (witness_filler_zero graph odds keep))
      (witness_gate_zero graph odds keep keepBound)
    exact QProb.equiv_trans cells (by
      simp only [cap,QProb.Equiv,QProb.mul,QProb.one,Nat.one_mul,Nat.mul_one])
  have factor : QProb.Equiv (QProb.mul heavy (QProb.mul (QProb.mul cap V) keep))
      (QProb.mul (QProb.mul heavy keep) (QProb.mul cap V)) := by
    simp only [QProb.Equiv,QProb.mul]
    ac_rfl
  have cancel : QProb.Equiv (QProb.mul K cap) (cellMass graph) := by
    change ((2*(anchorCount graph*2))*1)*(3*codeSize graph) =
      2*((3*codeSize graph)*(2*anchorCount graph))
    simp only [Nat.mul_one]
    ac_rfl
  have regroup : QProb.Equiv (QProb.mul (QProb.mul K G) (QProb.mul cap V))
      (QProb.mul (QProb.mul K cap) (QProb.mul G V)) := by
    simp only [QProb.Equiv,QProb.mul]
    ac_rfl
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl heavy) factored)
    (QProb.equiv_trans factor (QProb.equiv_trans (QProb.mul_congr calibrated (QProb.equiv_refl _))
      (QProb.equiv_trans regroup (QProb.mul_congr cancel (normalized_vertex graph odds keep v)))))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
