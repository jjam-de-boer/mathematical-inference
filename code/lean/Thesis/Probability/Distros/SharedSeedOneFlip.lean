import Thesis.Probability.Distros.SharedSeedNearCertain
import Thesis.Probability.FiniteRecordCatalogue

/-!
A rational upper construction for every slice with a coordinate to flip.
Give each slice word unconditional accepted mass `a/N`. Assign all of the
rejection budget `1-a` to a single favoured seed label, inflating its mass
to `a/N + 1-a`. At that label only, one coordinate sometimes flips. Its
flipped word is rejected, and every other generator is deterministic.
The seed law has exactly the declared slice labels even though the
favoured label has two occurrences in the ticket presentation.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance flipWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (k : Fin (n + 1)) (favoured : Word n)
    (rate : QProb) (positive : 0 < rate.num) (bounded : QProb.LE rate QProb.one)

private def card := (sliceGrid n k).cells.length
private def extra := card k * (rate.den - rate.num)
private def original := card k * rate.den

private def flipSeed (within : QProb.LE rate QProb.one) : Distro (Word n) :=
  ⟨{
    atoms := (favoured, extra k rate) :: FiniteRecordCatalogue.weightedAtoms (sliceGrid n k).cells (fun _ => rate.num)
    den := original k rate
    den_pos := Nat.mul_pos (sliceGrid_positive n k) rate.den_pos
    total_mass := by
      change extra k rate + totalMass (FiniteRecordCatalogue.weightedAtoms (sliceGrid n k).cells (fun _ => rate.num)) =
        original k rate
      rw [FiniteRecordCatalogue.totalMass_weightedAtoms, List.map_const', List.sum_replicate_nat]
      simp only [extra, original, card, ← Nat.mul_add,
        Nat.sub_add_cancel (num_le_den within)]
  }⟩

/-- Mass assigned to one declared seed word by the one-flip construction. -/
def oneFlipSeedMass (z : Word n) : QProb :=
  ⟨(if z = favoured then extra k rate else 0) + rate.num, original k rate,
    Nat.mul_pos (sliceGrid_positive n k) rate.den_pos⟩

private theorem flipSeed_pmf
    (z : Word n) (inGrid : z ∈ (sliceGrid n k).cells) :
    (flipSeed k favoured rate bounded).pmf z = oneFlipSeedMass k favoured rate z := by
  have count := FiniteRecordCatalogue.eventMass_weightedAtoms_singleton (sliceGrid n k).cells
    (sliceGrid n k).distinct (fun _ => rate.num) z
  rw [if_pos inGrid] at count
  unfold flipSeed oneFlipSeedMass Distro.pmf
  change (⟨eventMass
    ((favoured, extra k rate) :: FiniteRecordCatalogue.weightedAtoms (sliceGrid n k).cells (fun _ => rate.num))
    (singletonEvent z), _, _⟩ : QProb) = _
  rw [eventMass, count]
  by_cases same : z = favoured
  · subst z
    simp only [singletonEvent, decide_true, if_true]
  · simp only [singletonEvent, decide_eq_false (Ne.symm same), Bool.false_eq_true, if_false, if_neg same,
      Nat.zero_add]

private def retain : QProb :=
  ⟨rate.num, rate.num + extra k rate, Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _)⟩

private theorem retain_bounded : QProb.LE (retain k rate positive) QProb.one := by
  change rate.num * 1 ≤ 1 * (rate.num + extra k rate)
  omega

/-- All the rejected mass is sent to one neighbour of a declared slice word.
There is one such construction at every positive rational target rate. -/
def oneFlipWitness (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) : Protocol (Word n) n where
  seed := flipSeed k favoured rate bounded
  grid := sliceGrid n k
  support := by
    intro atom member _
    rcases List.mem_cons.mp member with rfl | rest
    · exact listed
    · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp rest
      exact inside
  chance := fun z i =>
    let keeps := if z = favoured ∧ i = pivot then retain k rate positive else QProb.one
    if z i then keeps else otherMass keeps
  bounded := by
    intro z i
    cases bit : z i
    · simp only [Bool.false_eq_true, if_false]
      exact otherMass_bounded _
    · simp only [if_true]
      split
      · exact retain_bounded k rate positive
      · exact QProb.le_refl _

private theorem local_match (listed : favoured ∈ (sliceGrid n k).cells) (pivot j : Fin n)
    (z : Word n) :
    let model := oneFlipWitness k favoured rate positive bounded listed pivot
    QProb.Equiv ((bitLaw (model.chance z j) (model.bounded z j)).pmf (z j))
      (if z = favoured ∧ j = pivot then retain k rate positive else QProb.one) := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  let keep := if z = favoured ∧ j = pivot then retain k rate positive else QProb.one
  have within : QProb.LE keep QProb.one := by
    unfold keep
    split
    · exact retain_bounded k rate positive
    · exact QProb.le_refl _
  cases bit : z j
  · have eq : model.chance z j = otherMass keep := by
      simp only [model, oneFlipWitness, bit, Bool.false_eq_true, if_false, keep]
    refine QProb.equiv_trans (bitLaw_pmf_false _ _) ?_
    rw [eq, otherMass_involutive keep within]
    exact QProb.equiv_refl _
  · have eq : model.chance z j = keep := by simp only [model, oneFlipWitness, bit, if_true, keep]
    refine QProb.equiv_trans (bitLaw_pmf_true _ _) ?_
    rw [eq]
    exact QProb.equiv_refl _

private theorem copied_away (listed : favoured ∈ (sliceGrid n k).cells) (pivot j : Fin n)
    (away : j ≠ pivot) (z word : Word n) :
    let model := oneFlipWitness k favoured rate positive bounded listed pivot
    (model.component z).EventPositive (singletonEvent word) → word j = z j := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  change (model.component z).EventPositive (singletonEvent word) → word j = z j
  intro supported
  have liveBit := (model.component_word_positive z word).mp supported j
  have unchanged : model.chance z j = if z j then QProb.one else QProb.zero := by
    simp only [model, oneFlipWitness, away, and_false, if_false]
    rfl
  by_cases same : word j = z j
  · exact same
  · have impossible : QProb.Equiv ((bitLaw (model.chance z j) (model.bounded z j)).pmf (word j))
        QProb.zero := by
      cases bit : word j <;> cases target : z j
      · exact False.elim (same (bit.trans target.symm))
      · refine QProb.equiv_trans (bitLaw_pmf_false _ _) ?_
        rw [unchanged, target]
        exact QProb.equiv_refl QProb.zero
      · refine QProb.equiv_trans (bitLaw_pmf_true _ _) ?_
        rw [unchanged, target]
        exact QProb.equiv_refl QProb.zero
      · exact False.elim (same (bit.trans target.symm))
    exact False.elim (Nat.not_lt_zero _ ((QProb.equiv_num_pos_iff impossible).mp liveBit))

private theorem component_slice (listed : favoured ∈ (sliceGrid n k).cells)
    (pivot : Fin n) (seed word : Word n) (seedIn : seed ∈ (sliceGrid n k).cells)
    (wordIn : word ∈ (sliceGrid n k).cells) :
    let model := oneFlipWitness k favoured rate positive bounded listed pivot
    QProb.Equiv ((model.component seed).probVal (singletonEvent word))
      (if seed = word then (if seed = favoured then retain k rate positive else QProb.one) else QProb.zero) := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  let record := model.component seed
  let matching : Event Bool := fun bit => decide (bit = seed pivot)
  have read := (⟨record⟩ : Distro (Word n)).probVal_congr_positive (singletonEvent word)
    (fun output => decide (seed = word) && matching (output pivot)) (by
      intro entry present live
      have supported : record.EventPositive (singletonEvent entry.1) :=
        (eventMass_pos_iff_exists_atom record.atoms (singletonEvent entry.1)).mpr
          ⟨entry, present, live, decide_eq_true rfl⟩
      by_cases sameBit : entry.1 pivot = seed pivot
      · have equal : entry.1 = seed := by
          funext j
          by_cases here : j = pivot
          · subst j; exact sameBit
          · exact copied_away k favoured rate positive bounded listed pivot j here seed entry.1 supported
        simp only [equal, matching, decide_true, Bool.and_true, singletonEvent]
      · have changed : entry.1 = flipAt pivot seed := by
          funext j
          by_cases here : j = pivot
          · subst j
            rw [flipAt_here]
            cases first : entry.1 pivot <;> cases second : seed pivot <;> simp_all
          · rw [flipAt_else _ _ _ here]
            exact copied_away k favoured rate positive bounded listed pivot j here seed entry.1 supported
        have different : entry.1 ≠ word := by
          intro same
          have rejects := flipAt_excluded pivot seed k ((mem_sliceGrid seed k).mp seedIn)
          have accepts := (mem_sliceGrid _ k).mp wordIn
          rw [← same, changed, rejects] at accepts
          cases accepts
        simp only [singletonEvent, decide_eq_false different, matching, decide_eq_false sameBit, Bool.and_false])
  by_cases same : seed = word
  · subst word
    simp only [decide_true, Bool.true_and] at read
    simp only [if_true]
    refine QProb.equiv_trans read (QProb.equiv_trans (record_coordinate_probVal n Bool
      (fun j => QProb.bernoulliRecord (model.chance seed j) (model.bounded seed j)) pivot matching) ?_)
    have retained := local_match k favoured rate positive bounded listed pivot pivot seed
    simpa only [and_true] using retained
  · simp only [decide_eq_false same, Bool.false_and] at read
    simp only [if_neg same]
    exact QProb.equiv_trans read record.probVal_false

/-- Unconditional proposal mass of each accepted word in the construction. -/
def oneFlipCellMass : QProb := ⟨rate.num, original k rate, Nat.mul_pos (sliceGrid_positive n k) rate.den_pos⟩

theorem oneFlip_slice_pmf (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n)
    (word : Word n) (wordIn : word ∈ (sliceGrid n k).cells) :
    QProb.Equiv ((oneFlipWitness k favoured rate positive bounded listed pivot).proposal.probVal (singletonEvent word))
      (oneFlipCellMass k rate) := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  let p := oneFlipCellMass k rate
  have terms (z : Word n) (included : z ∈ (sliceGrid n k).cells) :
      QProb.Equiv (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word)))
        (if z = word then p else QProb.zero) := by
    rw [show model.seed.pmf z = oneFlipSeedMass k favoured rate z from flipSeed_pmf k favoured rate bounded z included]
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      (component_slice k favoured rate positive bounded listed pivot z word included wordIn)) ?_
    by_cases same : z = word
    · subst z
      simp only [if_true]
      by_cases special : word = favoured
      · rw [if_pos special]
        unfold oneFlipSeedMass p oneFlipCellMass retain
        simp only [if_pos special, QProb.Equiv, QProb.mul]
        ac_rfl
      · rw [if_neg special]
        unfold oneFlipSeedMass p oneFlipCellMass
        simp only [if_neg special, Nat.zero_add]
        exact QProb.mul_one _
    · simp [if_neg same, QProb.Equiv, QProb.mul, QProb.zero]
  refine QProb.equiv_trans (model.proposal_event (singletonEvent word)) ?_
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem _ _ _ terms) ?_
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum, List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr (sliceGrid n k).cells _
    (fun z => if z = word then p.toSignedRatio else SignedRatio.zero) (fun z => ?_))
    (SignedRatio.listSum_list_select (sliceGrid n k).cells word (fun _ => p.toSignedRatio)
      (sliceGrid n k).distinct wordIn)
  by_cases same : z = word
  · simp only [Function.comp_apply, if_pos same]
    exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply, if_neg same, QProb.toSignedRatio_zero]
    exact SignedRatio.equiv_refl _

theorem oneFlipWitness_rate (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    QProb.Equiv ((oneFlipWitness k favoured rate positive bounded listed pivot).acceptance k) rate := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  let cells := (sliceGrid n k).cells
  let total := original k rate
  let totalPos := Nat.mul_pos (sliceGrid_positive n k) rate.den_pos
  have mass := model.proposal.probVal_equiv_listSum_singletons (ExchangeableCountEntropy.binaryGrid n).cells
    (ExchangeableCountEntropy.binaryGrid n).distinct (ExchangeableCountEntropy.binaryGrid_complete n) (sliceEvent n k)
  refine QProb.equiv_trans mass (QProb.equiv_trans (qprob_listSum_map_congr_on_mem cells _ _
    (oneFlip_slice_pmf k favoured rate positive bounded listed pivot)) ?_)
  have scale := QProb.listSum_mk_same_den total totalPos (cells.map fun _ => rate.num)
  rw [List.map_map] at scale
  refine QProb.equiv_trans scale ?_
  simp only [List.map_const', List.sum_replicate_nat, QProb.Equiv, total, original, card, cells]
  ac_rfl

theorem oneFlipWitness_feasible (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    (oneFlipWitness k favoured rate positive bounded listed pivot).Feasible k rate := by
  have accepts := oneFlipWitness_rate k favoured rate positive bounded listed pivot
  refine ⟨positive, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm accepts) (QProb.le_refl _), ?_⟩
  intro word included
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
    (oneFlip_slice_pmf k favoured rate positive bounded listed pivot word included)) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm accepts)
  simp only [QProb.Equiv, QProb.ofNat, QProb.mul, oneFlipCellMass, original, card, Nat.one_mul]
  ac_rfl

/-- The witness's exact (unconditional) entropy, with one seed label of
mass `a/N + 1-a` and every other label at `a/N`. -/
theorem oneFlipWitness_cost (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    ExactLog.Equiv (oneFlipWitness k favoured rate positive bounded listed pivot).cost
      (ExactLog.listSum ((sliceGrid n k).cells.map (fun z => entropyTerm (oneFlipSeedMass k favoured rate z)))) := by
  apply ExactLog.listSum_map_congr
  intro z member
  rw [← flipSeed_pmf k favoured rate bounded z member]
  exact ExactLog.equiv_refl _

/-- On a nonsingleton slice the concentrated rejection witness saves
strictly positive seed entropy whenever its target is below certainty.
Its favoured label then has strictly greater mass than the uniform
reference, so the equality case of the finite Shannon bound excludes
cost `log₂ N`. -/
theorem oneFlipWitness_strict_saving (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n)
    (nonsingleton : 1 < (sliceGrid n k).cells.length) (rejects : rate.num < rate.den) :
    ¬ ExactLog.LE (sliceLog n k) (oneFlipWitness k favoured rate positive bounded listed pivot).cost := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  intro reverse
  have lower := model.seed.entropy_le_log_card model.grid model.support (sliceGrid_positive n k)
  have equal := (ExactLog.equiv_iff_le _ _).mpr ⟨lower, reverse⟩
  have same := (model.seed.entropy_eq_log_card_iff model.grid model.support (sliceGrid_positive n k)).mp equal
  have evaluated := same (singletonEvent favoured)
  change QProb.Equiv (model.seed.pmf favoured)
    (((sliceGrid n k).uniform (sliceGrid_positive n k)).pmf favoured) at evaluated
  rw [show model.seed.pmf favoured = oneFlipSeedMass k favoured rate favoured from
    flipSeed_pmf k favoured rate bounded favoured listed,
    EntropyGrid.uniform_pmf _ _ _ listed] at evaluated
  let size := (sliceGrid n k).cells.length
  let misses := rate.den - rate.num
  have split : misses + rate.num = rate.den := Nat.sub_add_cancel (num_le_den bounded)
  have large : 1 * misses < size * misses :=
    Nat.mul_lt_mul_of_pos_right nonsingleton (Nat.sub_pos_of_lt rejects)
  have heavy : rate.den < size * misses + rate.num := by omega
  simp only [oneFlipSeedMass, extra, original, card, QProb.Equiv, Nat.one_mul] at evaluated
  change (size * misses + rate.num) * size = size * rate.den at evaluated
  have cancelled := Nat.eq_of_mul_eq_mul_right (sliceGrid_positive n k)
    (evaluated.trans (Nat.mul_comm size rate.den))
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance
