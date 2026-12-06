import Thesis.Probability.Distros.SharedSeedCertain
import Thesis.Probability.Distros.EntropyContinuity

/-!
Exact finite entropy comparisons for a proposal and its accepted readout.
The proposal law is a marginal of the seed–word table. Grouping by words
bounds its entropy by the joint entropy; grouping the same terms by seeds
gives the seed cost plus the mean entropy of the local products. Accounting
for a rejected word never requires conditioning on a null event.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance entropyWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

theorem logSum_exchange (rows : List A) (columns : List B) (term : A → B → ExactLog) :
    ExactLog.Equiv (ExactLog.listSum (rows.map (fun x => ExactLog.listSum (columns.map (term x)))))
      (ExactLog.listSum (columns.map (fun y => ExactLog.listSum (rows.map (fun x => term x y))))) := by
  induction rows with
  | nil =>
    simp only [List.map_nil, ExactLog.listSum, ExactLog.listSum_map_zero]
    exact ExactLog.equiv_refl _
  | cons head rest ih =>
    change ExactLog.Equiv (ExactLog.add _ _) _
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) ih) ?_
    exact ExactLog.equiv_symm (ExactLog.listSum_map_add columns (term head)
      (fun y => ExactLog.listSum (rest.map (fun x => term x y))))

/-- Entropy of a finite law on the full Boolean word grid. -/
def wordEntropy (law : FiniteProbRecord (Word n)) : ExactLog :=
  (⟨law⟩ : Distro (Word n)).entropy (ExchangeableCountEntropy.binaryGrid n)
    (fun atom _ _ => ExchangeableCountEntropy.binaryGrid_complete n atom.1)

theorem wordEntropy_as_sum (law : FiniteProbRecord (Word n)) :
    wordEntropy law = entropySum ((ExchangeableCountEntropy.binaryGrid n).cells.map
      (fun word => law.probVal (singletonEvent word))) := by
  simp only [wordEntropy, Distro.entropy, entropySum, Distro.pmf, List.map_map, Function.comp_def]

/-- Group the seed–word mass table first by output and then by seed. The
first grouping can only decrease entropy. The second grouping retains
the weighted uncertainty inside the product proposals. -/
theorem Protocol.proposal_entropy_le [DecidableEq Z] (model : Protocol Z n) :
    ExactLog.LE (wordEntropy model.proposal)
      (ExactLog.add model.cost (ExactLog.listSum (model.grid.cells.map
        (fun z => ExactLog.scaleRatio (model.seed.pmf z) (wordEntropy (model.component z)))))) := by
  let words := (ExchangeableCountEntropy.binaryGrid n).cells
  let row := fun z word => (model.component z).probVal (singletonEvent word)
  let weight := model.seed.pmf
  let mass := fun z word => QProb.mul (weight z) (row z word)
  let term := fun z word => entropyTerm (mass z word)
  have grouped (word : Word n) : ExactLog.LE (entropyTerm (model.proposal.probVal (singletonEvent word)))
      (ExactLog.listSum (model.grid.cells.map (fun z => term z word))) := by
    have split := entropySum_ge_term (model.grid.cells.map (fun z => mass z word))
    rw [entropySum, List.map_map] at split
    exact (ExactLog.le_congr
      (ExactLog.equiv_symm (entropyTerm_congr (model.proposal_event (singletonEvent word))))
      (ExactLog.equiv_refl _)).mp split
  have bound := ExactLog.listSum_map_le words (fun word => entropyTerm (model.proposal.probVal (singletonEvent word)))
    (fun word => ExactLog.listSum (model.grid.cells.map (fun z => term z word))) (fun w _ => grouped w)
  have swapped := ExactLog.equiv_symm (logSum_exchange model.grid.cells words term)
  have regrouped (z : Z) :
      ExactLog.Equiv (ExactLog.listSum (words.map (term z)))
        (ExactLog.add (entropyTerm (weight z))
          (ExactLog.scaleRatio (weight z) (wordEntropy (model.component z)))) := by
    have normal := (⟨model.component z⟩ : Distro (Word n)).pmf_grid_normalization
      (ExchangeableCountEntropy.binaryGrid n)
      (fun atom _ _ => ExchangeableCountEntropy.binaryGrid_complete n atom.1)
    have identity := entropySum_scale_normalized (weight z) (words.map (row z)) normal
    rw [wordEntropy_as_sum]
    simpa only [entropySum, List.map_map, Function.comp_def] using identity
  have joined := ExactLog.equiv_trans swapped
    (ExactLog.equiv_trans (ExactLog.listSum_map_congr model.grid.cells _ _ (fun z _ => regrouped z))
      (ExactLog.listSum_map_add model.grid.cells
        (fun z => entropyTerm (weight z)) (fun z => ExactLog.scaleRatio (weight z) (wordEntropy (model.component z)))))
  exact (ExactLog.le_congr (ExactLog.equiv_refl _) joined).mp bound

private theorem product_masses (n : Nat) (masses : Fin n → Bool → QProb)
    (normal : ∀ i, QProb.Equiv (QProb.listSum [masses i false, masses i true]) QProb.one) :
    let massList := (ExchangeableCountEntropy.binaryGrid n).cells.map
      (fun word => qProduct n (fun i => masses i (word i)))
    QProb.Equiv (QProb.listSum massList) QProb.one ∧
      ExactLog.Equiv (entropySum massList)
        (ExactLog.listSum ((List.finRange n).map (fun i => entropySum [masses i false, masses i true]))) := by
  induction n with
  | zero =>
    constructor
    · exact QProb.add_zero _
    · change ExactLog.Equiv (ExactLog.add (entropyTerm QProb.one) ExactLog.zero) ExactLog.zero
      rw [ExactLog.add_zero]
      exact ExactLog.equiv_refl _
  | succ n ih =>
    let front := fun i : Fin n => masses i.castSucc
    let past := (ExchangeableCountEntropy.binaryGrid n).cells.map
        (fun word => qProduct n (fun i => front i (word i)))
    let last := [masses (Fin.last n) false, masses (Fin.last n) true]
    have before := ih front (fun i => normal i.castSucc)
    have mapped : (ExchangeableCountEntropy.binaryGrid (n + 1)).cells.map
        (fun word => qProduct (n + 1) (fun i => masses i (word i))) =
        last.flatMap (fun p => past.map (QProb.mul p)) := by
      change (([false, true] : List Bool).flatMap (fun b =>
        (ExchangeableCountEntropy.binaryGrid n).cells.map (fun word => extend b word))).map
          (fun word => qProduct (n + 1) (fun i => masses i (word i))) = _
      rw [List.map_flatMap]
      change _ = ([false, true] : List Bool).flatMap
        (fun bit => past.map (QProb.mul (masses (Fin.last n) bit)))
      apply congrArg (List.flatMap · [false, true])
      funext bit
      simp only [past, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro word _
      change QProb.mul (masses (Fin.last n) (extend (Value := fun _ => Bool) bit word (Fin.last n)))
        (qProduct n (fun i => masses i.castSucc (extend (Value := fun _ => Bool) bit word i.castSucc))) = _
      rw [extend_last]
      exact congrArg (QProb.mul (masses (Fin.last n) bit)) (congrArg (qProduct n)
        (funext fun i => congrArg (masses i.castSucc) (extend_castSucc (Value := fun _ => Bool) bit word i)))
    change QProb.Equiv (QProb.listSum (_ : List QProb)) QProb.one ∧ _
    rw [mapped]
    refine ⟨?_, ?_⟩
    · refine QProb.equiv_trans (QProb.listSum_flatMap last _) ?_
      exact QProb.equiv_trans (QProb.equiv_symm (QProb.listSum_mul_listSum last past))
        (QProb.equiv_trans (QProb.mul_congr (normal _) before.1) (QProb.one_mul _))
    · have additive := entropySum_product last past (normal _) before.1
      refine ExactLog.equiv_trans additive (ExactLog.equiv_trans (ExactLog.add_congr
        (ExactLog.equiv_refl _) before.2) ?_)
      rw [List.finRange_succ_last, List.map_append, List.map_map, ExactLog.listSum_append]
      change ExactLog.Equiv (ExactLog.add (entropySum last) _)
        (ExactLog.add _ (ExactLog.add (entropySum last) ExactLog.zero))
      rw [ExactLog.add_zero]
      exact ExactLog.add_comm _ _

/-- The entropy of each private product is the sum of its local binary
entropies, including deterministic coordinates and the empty word. -/
theorem Protocol.component_entropy [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    ExactLog.Equiv (wordEntropy (model.component z))
      (ExactLog.listSum ((List.finRange n).map (fun i => binaryEntropy (model.chance z i)))) := by
  let masses := fun i b => (bitLaw (model.chance z i) (model.bounded z i)).pmf b
  have norm (i : Fin n) : QProb.Equiv (QProb.listSum [masses i false, masses i true]) QProb.one := by
    let record := (bitLaw (model.chance z i) (model.bounded z i)).record
    exact QProb.equiv_trans (QProb.equiv_symm (record.probVal_equiv_listSum_singletons
      [false, true] (by decide) (fun b => by cases b <;> decide) topEvent)) record.normalization
  rw [wordEntropy_as_sum]
  refine ExactLog.equiv_trans (entropySum_map_congr _ _ _ (fun word _ => model.component_word z word))
    (ExactLog.equiv_trans (product_masses n masses norm).2 ?_)
  apply ExactLog.listSum_map_congr
  intro i _
  unfold entropySum binaryEntropy
  change ExactLog.Equiv (ExactLog.add (entropyTerm (masses i false)) (ExactLog.add (entropyTerm (masses i true)) ExactLog.zero)) _
  rw [ExactLog.add_zero]
  exact ExactLog.equiv_trans (ExactLog.add_congr (entropyTerm_congr (bitLaw_pmf_false _ _))
    (entropyTerm_congr (bitLaw_pmf_true _ _))) (ExactLog.add_comm _ _)

/-- The accepted part contributes at least its rate times its uniform
entropy to the unconditional output entropy. The entropy of the flag
and the rejected part are nonnegative contributions. -/
theorem Protocol.acceptance_entropy_le [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (uniform : model.UniformOnAcceptance k) :
    ExactLog.LE (ExactLog.scaleRatio (model.acceptance k) (sliceLog n k)) (wordEntropy model.proposal) := by
  let a := model.acceptance k
  let words := (ExchangeableCountEntropy.binaryGrid n).cells
  let accepted := (sliceGrid n k).cells
  let rejected := words.filter (fun word => !sliceEvent n k word)
  let pmf := fun word => model.proposal.probVal (singletonEvent word)
  let ref := (sliceGrid n k).uniform (sliceGrid_positive n k)
  have perm : (accepted ++ rejected).Perm words := List.filter_append_perm (sliceEvent n k) words
  have group : ExactLog.Equiv (ExactLog.add (entropySum (accepted.map pmf)) (entropySum (rejected.map pmf)))
      (wordEntropy model.proposal) := by
    rw [wordEntropy_as_sum, ← entropySum_append, ← List.map_append]
    exact entropySum_perm (perm.map pmf)
  have acceptedScale (word : Word n) (included : word ∈ accepted) :
      QProb.Equiv (pmf word) (QProb.mul a (ref.pmf word)) := by
    have same := uniform word included
    change (sliceGrid n k).cells.length * (pmf word).num * a.den =
      a.num * (1 * (pmf word).den) at same
    change QProb.Equiv (pmf word) (QProb.mul a (((sliceGrid n k).uniform (sliceGrid_positive n k)).pmf word))
    rw [EntropyGrid.uniform_pmf _ _ _ included]
    change (pmf word).num * (a.den * (sliceGrid n k).cells.length) =
      a.num * 1 * (pmf word).den
    rw [Nat.one_mul] at same
    rw [Nat.mul_one, ← same]
    ac_rfl
  have refNormal := ref.pmf_grid_normalization (sliceGrid n k)
    ((sliceGrid n k).uniform_support (sliceGrid_positive n k))
  have refEntropy := (sliceGrid n k).uniform_entropy (sliceGrid_positive n k)
  have refSum : ExactLog.Equiv (entropySum (accepted.map ref.pmf)) (sliceLog n k) := by
    simpa only [Distro.entropy, entropySum, List.map_map, Function.comp_def, accepted, ref] using refEntropy
  have weightedComparison := entropySum_scale_normalized a (accepted.map ref.pmf) refNormal
  have acceptedPart : ExactLog.Equiv (entropySum (accepted.map pmf))
      (ExactLog.add (entropyTerm a) (ExactLog.scaleRatio a (sliceLog n k))) := by
    refine ExactLog.equiv_trans (entropySum_map_congr accepted pmf _ acceptedScale) ?_
    rw [List.map_map] at weightedComparison
    exact ExactLog.equiv_trans weightedComparison (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.scaleRatio_value_congr a refSum))
  have nonnegOutside : ExactLog.LE ExactLog.zero (entropySum (rejected.map pmf)) := by
    simp only [entropySum, List.map_map, Function.comp_def]
    exact ExactLog.listSum_map_nonnegative _ _ (fun word _ =>
      entropyTerm_nonnegative _ (model.proposal.probVal_le_one (singletonEvent word)))
  have nonnegFlag := entropyTerm_nonnegative a (model.proposal.probVal_le_one (sliceEvent n k))
  have bound := ExactLog.le_add_of_nonneg_right (ExactLog.scaleRatio a (sliceLog n k))
    (entropyTerm a) nonnegFlag
  refine ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.equiv_symm acceptedPart))).mp bound) ?_
  exact (ExactLog.le_congr (ExactLog.equiv_refl _) group).mp
    (ExactLog.le_add_of_nonneg_right _ _ nonnegOutside)

end Thesis.Probability.Distros.SharedSeedAcceptance
