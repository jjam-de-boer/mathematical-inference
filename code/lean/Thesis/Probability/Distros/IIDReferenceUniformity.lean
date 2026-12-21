import Thesis.Probability.Distros.IIDLearnabilityDecoder
import Thesis.Probability.Distros.LearnabilityInformationKL
import Thesis.Probability.Distros.LearnabilityUniformity
import Thesis.Probability.Construction
import Thesis.Probability.Distros.IIDCountSymmetricBands

/-!
Repeated separated experiments make an information-maximizing
reference nearly uniform on the experimental classes. The theorem
uses a finite recorded transcript given by the checked decoded label
of the iid word. The claim is about the distribution on the classes.
Equivalent fine hypotheses still admit arbitrary within-class splits.
-/

namespace Thesis.Probability.Distros.StochasticStudy

open ExactLog FiniteProbRecord

variable {models : Nat} {Y : Type} [DecidableEq Y] (study : StochasticStudy (Fin models) Y)

private def classGrid (models : Nat) : EntropyGrid (Fin models) :=
  ⟨List.finRange models, finRange_nodup models⟩

private def decodedGrid (models : Nat) : TargetGrid (Fin models) (Fin models) where
  target := classGrid models
  outcomes := classGrid models
  pairs := ⟨ConstructivePermutation.pairList (List.finRange models) (List.finRange models),
    ConstructivePermutation.pairList_nodup _ _ (finRange_nodup models) (finRange_nodup models)⟩
  targetComplete := List.mem_finRange
  outcomesComplete := List.mem_finRange
  pairsComplete pair := by
    exact (ConstructivePermutation.mem_pairList pair.1 pair.2 _ _).mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

/-- The measured transcript for the repeated study is the decoded
class. The native sampling law still draws an independent word. -/
def decodedStudy (fallback : Fin models) (blocks : Nat) (positive : 0 < blocks) : StochasticStudy (Fin models) (Fin models) where
  grid := classGrid models
  row i := (iidWordDistro (study.row i) (study.repeatDesign blocks positive).trials).map
    (study.decodeRepeats fallback blocks positive)
  supports _ atom _ _ := List.mem_finRange atom.1

def decodedGain (fallback : Fin models) (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models)) : ExactLog :=
  (study.decodedStudy fallback blocks positive).targetGain id (decodedGrid models) prior

private theorem target_marginal {H : Type u} {C : Type w} {X : Type v}
    (model : StochasticStudy H X) (label : H → C) (prior : Distro H) :
    ((model.targetJoint label prior).map Prod.fst).SameLaw (prior.map label) := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal _ _ _) ?_
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event _ _ _) ?_
  let accept := fun h => event (label h)
  let score := fun h => ((model.row h).record.probVal (fun _ => accept h)).toSignedRatio
  have matched : SignedRatio.Equiv (prior.rationalExpectation score) (prior.record.probVal accept).toSignedRatio := by
    refine SignedRatio.equiv_trans (prior.rationalExpectation_congr _ _ (fun h => ?_))
      (prior.rationalExpectation_indicator accept)
    cases hit : accept h
    · simp only [score, hit, Bool.false_eq_true, if_false]
      exact QProb.toSignedRatio_congr (model.row h).record.probVal_false
    · simp only [score, hit, if_true]
      exact QProb.toSignedRatio_congr (model.row h).normalization
  refine SignedRatio.equiv_trans ?_ (SignedRatio.equiv_trans matched
    (QProb.toSignedRatio_congr (QProb.equiv_symm (prior.map_probVal label event))))
  apply prior.rationalExpectation_congr
  intro h
  exact QProb.toSignedRatio_congr ((model.row h).map_probVal _ _)

private theorem decoded_joint_error (different : study.RowsSeparated) (fallback : Fin models)
    (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models)) :
    let joint := (study.decodedStudy fallback blocks positive).targetJoint id prior
    QProb.LE (joint.record.probVal (fun pair => decide (pair.1 ≠ pair.2)))
      ⟨study.grid.cells.length * study.blockSize, blocks, positive⟩ := by
  let model := study.decodedStudy fallback blocks positive
  let err : Event (Fin models × Fin models) := fun pair => decide (pair.1 ≠ pair.2)
  let bound : QProb := ⟨study.grid.cells.length * study.blockSize, blocks, positive⟩
  let install := fun i : Fin models => ((model.row i).map (fun value => (i, value))).record
  have pointwise (i : Fin models) : QProb.LE ((install i).probVal err) bound := by
    have swap : (fun word => err (i, study.decodeRepeats fallback blocks positive word)) =
        fun word => decide (study.decodeRepeats fallback blocks positive word ≠ i) := by
      funext word
      apply Bool.eq_iff_iff.mpr
      simp only [err, decide_eq_true_eq]
      exact ⟨Ne.symm, Ne.symm⟩
    have mapping := QProb.equiv_trans ((model.row i).map_probVal (fun value => (i,value)) err) <|
      (iidWordDistro (study.row i) (study.repeatDesign blocks positive).trials).map_probVal (study.decodeRepeats fallback blocks positive) _
    rw [swap] at mapping
    exact QProb.le_congr (QProb.equiv_symm mapping) (QProb.equiv_refl _)
      (study.decodeRepeats_error different fallback i blocks positive)
  apply (SignedRatio.toSignedRatio_le_iff _ _).mp
  have affine := RecordMixture.ofSelector_event prior.record install err
  have mono := prior.rationalExpectation_mono (fun i => ((install i).probVal err).toSignedRatio)
    (fun _ => bound.toSignedRatio) (fun atom _ _ => (SignedRatio.toSignedRatio_le_iff _ _).mpr (pointwise atom.1))
  exact (SignedRatio.le_congr (SignedRatio.equiv_symm affine) (prior.rationalExpectation_constant _)).mp mono

/-- A sufficient number of independent blocks for the decoded
experiment to lose at most twice the requested per-entropy tolerance
from the entropy of an arbitrary prior over classes. -/
def referenceBlocks (tolerance : QProb) : Nat :=
  let grid := decodedGrid models
  study.grid.cells.length * study.blockSize *
    max (grid.target.continuityThreshold tolerance).den (grid.pairs.continuityThreshold tolerance).den + 1

set_option maxHeartbeats 700000 in
theorem decodedGain_near_entropy (different : study.RowsSeparated) (fallback : Fin models)
    (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models))
    (tolerance : QProb) (tolerancePositive : 0 < tolerance.num)
    (enough : study.referenceBlocks tolerance ≤ blocks) :
    let grid := decodedGrid models
    LE (prior.entropy grid.target (fun atom _ _ => grid.targetComplete atom.1))
      (add (study.decodedGain fallback blocks positive prior) (add (ofSignedRatio tolerance.toSignedRatio)
        (ofSignedRatio tolerance.toSignedRatio))) := by
  let grid := decodedGrid models
  let experiment := study.decodedStudy fallback blocks positive
  let joint := experiment.targetJoint id prior
  let bound : QProb := ⟨study.grid.cells.length * study.blockSize, blocks, positive⟩
  have averaged := study.decoded_joint_error different fallback blocks positive prior
  have close (limit : QProb) (unit : limit.num = 1) (small : limit.den ≤
      max (grid.target.continuityThreshold tolerance).den (grid.pairs.continuityThreshold tolerance).den) :
      QProb.LE (joint.record.probVal (fun pair => decide (pair.1 ≠ pair.2))) limit := by
    refine QProb.le_trans averaged ?_
    change bound.num * limit.den ≤ limit.num * blocks
    rw [unit, Nat.one_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left bound.num small) (Nat.le_trans (Nat.le_succ _) enough)
  have learn := grid.information_of_decoder joint id grid.pairs grid.pairsComplete tolerance tolerancePositive
    (close _ rfl (Nat.le_max_left _ _)) (close _ rfl (Nat.le_max_right _ _))
  have own : (joint.map Prod.fst).SameLaw prior := by
    have projected := target_marginal experiment id prior
    rw [Distro.map_id] at projected
    exact projected
  have same := Distro.entropy_sameLaw own grid.target
    (fun atom _ _ => grid.targetComplete atom.1) (fun atom _ _ => grid.targetComplete atom.1)
  exact (le_congr same (equiv_refl _)).mp learn

/-- A rational finite-sample certificate for learnability reference
weights on experimental classes at any block count above the bound.
An exact maximizing prior may take `loss = 0`; certified near-optima
use their objective error. Taking both tolerances to zero forces
convergence in total variation to the uniform class law. -/
theorem decoded_reference_uniform (different : study.RowsSeparated) (fallback : Fin models)
    (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models))
    (tolerance : QProb) (tolerancePositive : 0 < tolerance.num) (enough : study.referenceBlocks tolerance ≤ blocks)
    (loss : ExactLog)
    (near : LE (study.decodedGain fallback blocks positive ((classGrid models).uniform
        (by simpa only [classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt)))
      (add (study.decodedGain fallback blocks positive prior) loss)) :
    let nonempty : 0 < (classGrid models).cells.length := by
      simpa only [classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt
    let uniform := (classGrid models).uniform nonempty
    let tv := ConstructiveReal.ofSignedRatio (prior.totalVariation uniform (classGrid models)).toSignedRatio
    let error := add (ofSignedRatio tolerance.toSignedRatio) (ofSignedRatio tolerance.toSignedRatio)
    ConstructiveReal.LE (ConstructiveReal.mul tv tv)
      (ConstructiveReal.mul (add loss error).interpret
        (ConstructiveReal.mul ConstructiveReal.lnTwo (ConstructiveReal.ofSignedRatio ⟨1, 2, by decide⟩))) := by
  let grid := decodedGrid models
  have nonempty : 0 < grid.target.cells.length := by
    simpa only [grid, decodedGrid, classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt
  let uniform := grid.target.uniform nonempty
  have lower := study.decodedGain_near_entropy different fallback blocks positive uniform tolerance tolerancePositive enough
  dsimp only at lower
  have lowerBits := (le_congr (grid.target.uniform_entropy nonempty) (equiv_refl _)).mp lower
  let experiment := study.decodedStudy fallback blocks positive
  let joint := experiment.targetJoint id prior
  have projected := target_marginal experiment id prior
  rw [Distro.map_id] at projected
  have upper := (le_congr (equiv_refl _) (Distro.entropy_sameLaw projected grid.target
      (fun atom _ _ => grid.targetComplete atom.1) (fun atom _ _ => grid.targetComplete atom.1))).mp
    (grid.information_le_target joint)
  exact uniform_classes_of_information_bounds grid.target nonempty prior (fun atom _ _ => grid.targetComplete atom.1)
    _ _ _ loss lowerBits near upper

private def encodeWord (default : Y) (length : Nat) (word : List Y) : Fin length → Y :=
  fun i => word.getD i.val default

omit [DecidableEq Y] in
private theorem restoreWord (default : Y) (length : Nat) (word : List Y) (sized : word.length = length) :
    List.ofFn (encodeWord default length word) = word := by
  subst length
  have asGet : encodeWord default word.length word = fun i => word[i.val] := by
    funext i
    exact (List.getElem_eq_getD (h := i.isLt) default).symm
  rw [asGet, List.ofFn_getElem]

private def wordEq (length : Nat) : DecidableEq (Fin length → Y) :=
  FiniteProduct.assignmentDecidableEq length (fun _ => Y) (fun _ => inferInstance)

/-- This version records the full fixed-size word. The outcome type
has an explicit finite enumeration, even when some words have zero
mass under every hypothesis. -/
def fullRepeatStudy (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (blocks : Nat) (positive : 0 < blocks) :
    StochasticStudy (Fin models) (Fin (study.repeatDesign blocks positive).trials → Y) := by
  let length := (study.repeatDesign blocks positive).trials
  letI := wordEq (Y := Y) length
  let words := FiniteProduct.enumeration length (fun _ => Y) (fun _ => study.grid.cells)
  let grid : EntropyGrid (Fin length → Y) := ⟨deduplicate words, deduplicate_nodup _⟩
  have complete (word : Fin length → Y) : word ∈ grid.cells := by
    apply (mem_deduplicate _ _).mpr
    exact FiniteProduct.enumeration_complete length (fun _ => Y) (fun _ => study.grid.cells)
      (fun _ => alphabetComplete) word
  exact ⟨grid, (fun i => (iidWordDistro (study.row i) length).map (encodeWord default length)),
    (fun _ atom _ _ => complete atom.1)⟩

private theorem fullRepeat_complete (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (blocks : Nat) (positive : 0 < blocks) (word : Fin (study.repeatDesign blocks positive).trials → Y) :
    word ∈ (study.fullRepeatStudy alphabetComplete default blocks positive).grid.cells := by
  let length := (study.repeatDesign blocks positive).trials
  letI : DecidableEq (FiniteProduct.Assignment length (fun _ => Y)) := wordEq (Y := Y) length
  change word ∈ deduplicate (FiniteProduct.enumeration length (fun _ => Y) (fun _ => study.grid.cells))
  apply (mem_deduplicate _ _).mpr
  exact FiniteProduct.enumeration_complete _ (fun _ => Y) (fun _ => study.grid.cells)
    (fun _ => alphabetComplete) word

def fullRepeatGrid (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (blocks : Nat) (positive : 0 < blocks) : TargetGrid (Fin models) (Fin (study.repeatDesign blocks positive).trials → Y) :=
  let length := (study.repeatDesign blocks positive).trials
  letI := wordEq (Y := Y) length
  let full := study.fullRepeatStudy alphabetComplete default blocks positive
  { target := classGrid models
    outcomes := full.grid
    pairs := ⟨ConstructivePermutation.pairList (List.finRange models) full.grid.cells,
      ConstructivePermutation.pairList_nodup _ _ (finRange_nodup models) full.grid.distinct⟩
    targetComplete := List.mem_finRange
    outcomesComplete := study.fullRepeat_complete alphabetComplete default blocks positive
    pairsComplete := fun pair =>
      (ConstructivePermutation.mem_pairList pair.1 pair.2 _ _).mpr
        ⟨List.mem_finRange _, study.fullRepeat_complete alphabetComplete default blocks positive pair.2⟩ }

def fullRepeatGain (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models)) : ExactLog :=
  letI := wordEq (Y := Y) (study.repeatDesign blocks positive).trials
  (study.fullRepeatStudy alphabetComplete default blocks positive).targetGain id
    (study.fullRepeatGrid alphabetComplete default blocks positive) prior

private theorem decoded_is_readout (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (fallback : Fin models) (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models)) :
    let full := study.fullRepeatStudy alphabetComplete default blocks positive
    let decode := fun word => study.decodeRepeats fallback blocks positive (List.ofFn word)
    ((full.targetJoint id prior).map (fun z => (z.1, decode z.2))).SameLaw
      ((study.decodedStudy fallback blocks positive).targetJoint id prior) := by
  let length := (study.repeatDesign blocks positive).trials
  let full := study.fullRepeatStudy alphabetComplete default blocks positive
  let decode := fun word : Fin length → Y => study.decodeRepeats fallback blocks positive (List.ofFn word)
  let processed := study.decodedStudy fallback blocks positive
  dsimp only
  intro event
  refine QProb.equiv_trans (Distro.map_probVal _ _ _) ?_
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event _ _ _) <|
    SignedRatio.equiv_trans (prior.rationalExpectation_congr _ _ (fun i => ?_))
      (SignedRatio.equiv_symm (RecordMixture.ofSelector_event _ _ _))
  apply QProb.toSignedRatio_congr
  refine QProb.equiv_trans ((full.row i).map_probVal _ _ ) <|
    QProb.equiv_trans (Distro.map_probVal _ _ _) <|
      QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.equiv_trans ((processed.row i).map_probVal _ _) (Distro.map_probVal _ _ _)))
  apply Distro.probVal_congr_positive
  intro atom seen _
  have sized := iidWordDistro_atom_length (study.row i) length atom.1 atom.2 seen
  change event (i, study.decodeRepeats fallback blocks positive (List.ofFn (encodeWord default length atom.1))) =
    event (i, study.decodeRepeats fallback blocks positive atom.1)
  rw [restoreWord default length atom.1 sized]

/-- Retaining the entire repeated transcript provides at least the
information of the decoded label. This comparison uses actual IID
word laws and a certified finite recoding. -/
theorem decoded_below_full (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y)
    (fallback : Fin models) (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models)) :
    LE (study.decodedGain fallback blocks positive prior)
      (study.fullRepeatGain alphabetComplete default blocks positive prior) := by
  let length := (study.repeatDesign blocks positive).trials
  letI := wordEq (Y := Y) length
  let grid := study.fullRepeatGrid alphabetComplete default blocks positive
  let model := study.fullRepeatStudy alphabetComplete default blocks positive
  let decode := fun word : Fin length → Y => study.decodeRepeats fallback blocks positive (List.ofFn word)
  have process := grid.information_readout_le (decodedGrid models) (model.targetJoint id prior) decode
  have matchLaws := study.decoded_is_readout alphabetComplete default fallback blocks positive prior
  have equal := (decodedGrid models).information_sameLaw matchLaws
  exact (le_congr equal (equiv_refl _)).mp process

/-- Uniform class masses are approached by near-optimal priors even
when the objective is information in the entire repeated transcript.
All tolerances and the sufficient number of independent blocks are
explicit. -/
theorem full_repeat_reference_uniform (different : study.RowsSeparated)
    (alphabetComplete : ∀ y, y ∈ study.grid.cells) (default : Y) (fallback : Fin models)
    (blocks : Nat) (positive : 0 < blocks) (prior : Distro (Fin models))
    (tolerance : QProb) (tolerancePositive : 0 < tolerance.num) (enough : study.referenceBlocks tolerance ≤ blocks)
    (loss : ExactLog)
    (near : LE (study.fullRepeatGain alphabetComplete default blocks positive ((classGrid models).uniform
        (by simpa only [classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt)))
      (add (study.fullRepeatGain alphabetComplete default blocks positive prior) loss)) :
    let nonempty : 0 < (classGrid models).cells.length := by
      simpa only [classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt
    let uniform := (classGrid models).uniform nonempty
    let tv := ConstructiveReal.ofSignedRatio (prior.totalVariation uniform (classGrid models)).toSignedRatio
    let error := add (ofSignedRatio tolerance.toSignedRatio) (ofSignedRatio tolerance.toSignedRatio)
    ConstructiveReal.LE (ConstructiveReal.mul tv tv)
      (ConstructiveReal.mul (add loss error).interpret
        (ConstructiveReal.mul ConstructiveReal.lnTwo (ConstructiveReal.ofSignedRatio ⟨1, 2, by decide⟩))) := by
  let length := (study.repeatDesign blocks positive).trials
  letI := wordEq (Y := Y) length
  let grid := study.fullRepeatGrid alphabetComplete default blocks positive
  let model := study.fullRepeatStudy alphabetComplete default blocks positive
  have nonempty : 0 < grid.target.cells.length := by
    simpa only [grid, fullRepeatGrid, classGrid, List.length_finRange] using Nat.lt_of_le_of_lt (Nat.zero_le fallback.val) fallback.isLt
  let uniform := grid.target.uniform nonempty
  have lower := study.decodedGain_near_entropy different fallback blocks positive uniform tolerance tolerancePositive enough
  dsimp only at lower
  have decoded := (le_congr (grid.target.uniform_entropy nonempty) (equiv_refl _)).mp lower
  have lowerFull := le_trans decoded <| (add_le_add_right_iff _ _ _).mpr
    (study.decoded_below_full alphabetComplete default fallback blocks positive uniform)
  let joint := model.targetJoint id prior
  have projected := target_marginal model id prior
  rw [Distro.map_id] at projected
  have upper := (le_congr (equiv_refl _) (Distro.entropy_sameLaw projected grid.target
      (fun atom _ _ => grid.targetComplete atom.1) (fun atom _ _ => grid.targetComplete atom.1))).mp
      (grid.information_le_target joint)
  exact uniform_classes_of_information_bounds grid.target nonempty prior (fun atom _ _ => grid.targetComplete atom.1)
    _ _ _ loss lowerFull near upper

end Thesis.Probability.Distros.StochasticStudy
