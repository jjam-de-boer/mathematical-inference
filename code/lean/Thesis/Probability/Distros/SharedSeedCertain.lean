import Thesis.Probability.Distros.SharedSeedSliceGeometry
import Thesis.Probability.Distros.SharedSeedJoint

/-!
# Certain acceptance on a Hamming slice

A positive seed component cannot put any probability outside the
slice. If it allows both values of a coordinate, flipping that bit
in a supported word yields another supported word of a different
weight. Each live component therefore produces a single word.
Uniformity caps the shared mass of each seed label by the probability
of that word, even if several seed labels produce the same word.
The uniform seed whose labels are the slice words attains the bound.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

local instance certainWordDecEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Cost of choosing a word uniformly from the entire slice. -/
def sliceLog (n : Nat) (k : Fin (n + 1)) : ExactLog :=
  ExactLog.log (PositiveRatio.ofNat (sliceGrid n k).cells.length (sliceGrid_positive n k))

theorem sliceLog_eq_binom (n : Nat) (k : Fin (n + 1)) :
    ExactLog.Equiv (sliceLog n k) (ExactLog.log (PositiveRatio.ofNat (Combinatorics.binom n k.val)
      (binom_pos_of_le n k.val (Nat.le_of_lt_succ k.isLt)))) := by
  apply (ExactLog.log_equiv_log_iff _ _).mpr
  change (sliceGrid n k).cells.length * 1 = Combinatorics.binom n k.val * 1
  rw [sliceGrid_length]

/-- Every normalized conditional record has a supported word. Two
supported words of an always-accepted product component cannot differ. -/
theorem Protocol.certain_component [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (certain : QProb.Equiv (model.acceptance k) QProb.one)
    (z : Z) (listed : z ∈ model.grid.cells) (live : 0 < (model.seed.pmf z).num) :
    ∃ word ∈ (sliceGrid n k).cells,
      ∀ candidate, (model.component z).EventPositive (singletonEvent candidate) → candidate = word := by
  let joint := model.tagged
  let accepted : Event (Z × Word n) := fun pair => sliceEvent n k pair.2
  have partition := eventMass_add_complement joint.atoms accepted
  rw [joint.total_mass] at partition
  have combined := QProb.equiv_trans (model.tagged_output (sliceEvent n k)) certain
  change eventMass joint.atoms accepted * 1 = 1 * joint.den at combined
  simp only [Nat.one_mul, Nat.mul_one] at combined
  have noReject : eventMass joint.atoms (fun pair => !accepted pair) = 0 := by omega
  have covered (candidate : Word n)
      (possible : (model.component z).EventPositive (singletonEvent candidate)) :
      candidate ∈ (sliceGrid n k).cells := by
    apply (mem_sliceGrid candidate k).mpr
    cases decision : sliceEvent n k candidate
    · have product := model.tagged_seed_event z listed (singletonEvent candidate)
      have positive := (QProb.equiv_num_pos_iff product).mpr (Nat.mul_pos live possible)
      have below : eventMass joint.atoms (fun pair => singletonEvent z pair.1 &&
          singletonEvent candidate pair.2) ≤ eventMass joint.atoms (fun pair => !accepted pair) := by
        apply eventMass_mono
        intro pair included
        have same : pair.2 = candidate := of_decide_eq_true (Bool.and_eq_true_iff.mp included).2
        simp only [accepted, same, decision, Bool.not_false]
      change 0 < eventMass joint.atoms (fun pair =>
        singletonEvent z pair.1 && singletonEvent candidate pair.2) at positive
      exact False.elim (Nat.not_lt_of_ge (noReject ▸ below) positive)
    · rfl
  have nonempty : 0 < eventMass (model.component z).atoms topEvent := by
    rw [eventMass_top, (model.component z).total_mass]
    exact (model.component z).den_pos
  obtain ⟨entry, member, weight, _⟩ :=
    (eventMass_pos_iff_exists_atom (model.component z).atoms topEvent).mp nonempty
  have possible : (model.component z).EventPositive (singletonEvent entry.1) :=
    (eventMass_pos_iff_exists_atom (model.component z).atoms (singletonEvent entry.1)).mpr
      ⟨entry, member, weight, decide_eq_true rfl⟩
  refine ⟨entry.1, covered entry.1 possible, fun candidate candidatePossible => ?_⟩
  funext i
  by_cases same : candidate i = entry.1 i
  · exact same
  · have opposite : (!entry.1 i) = candidate i := by
      cases a : entry.1 i <;> cases b : candidate i <;> simp_all
    have switched : (model.component z).EventPositive (singletonEvent (flipAt i entry.1)) := by
      apply (model.component_word_positive z (flipAt i entry.1)).mpr
      intro j
      by_cases chosen : j = i
      · subst j
        rw [flipAt_here, opposite]
        exact (model.component_word_positive z candidate).mp candidatePossible i
      · rw [flipAt_else _ _ _ chosen]
        exact (model.component_word_positive z entry.1).mp possible j
    have rejects := flipAt_excluded i entry.1 k ((mem_sliceGrid _ k).mp (covered entry.1 possible))
    have accepts := (mem_sliceGrid _ k).mp (covered _ switched)
    rw [rejects] at accepts
    cases accepts

private theorem event_of_single_supported_word (record : FiniteProbRecord (Word n)) (word : Word n)
    (unique : ∀ candidate, record.EventPositive (singletonEvent candidate) → candidate = word)
    (event : Event (Word n)) :
    QProb.Equiv (record.probVal event) (if event word then QProb.one else QProb.zero) := by
  have same := (⟨record⟩ : Distro (Word n)).probVal_congr_positive event
    (fun _ => event word) (by
      intro atom listed weight
      have positive : record.EventPositive (singletonEvent atom.1) :=
        (eventMass_pos_iff_exists_atom record.atoms (singletonEvent atom.1)).mpr
          ⟨atom, listed, weight, decide_eq_true rfl⟩
      rw [unique atom.1 positive])
  cases included : event word
  · rw [included] at same
    exact QProb.equiv_trans same record.probVal_false
  · rw [included] at same
    exact QProb.equiv_trans same record.normalization

/-- Uniform certain acceptance gives the exact lower bound on
unconditional seed entropy for any finite seed law. -/
theorem Protocol.certain_cost_lower [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (certain : QProb.Equiv (model.acceptance k) QProb.one)
    (uniform : model.UniformOnAcceptance k) : ExactLog.LE (sliceLog n k) model.cost := by
  let card := (sliceGrid n k).cells.length
  let cap : QProb := ⟨1, card, sliceGrid_positive n k⟩
  have lower := model.log_inv_cap_le_cost cap Nat.zero_lt_one
  apply lower
  intro z listed
  by_cases live : 0 < (model.seed.pmf z).num
  · obtain ⟨word, contained, unique⟩ := model.certain_component k certain z listed live
    have deterministic := event_of_single_supported_word (model.component z) word unique (singletonEvent word)
    have trueHere : singletonEvent word word = true := decide_eq_true rfl
    simp only [trueHere, if_true] at deterministic
    have pair := model.tagged_seed_event z listed (singletonEvent word)
    have oneCell := QProb.equiv_trans pair
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) deterministic) (QProb.mul_one _))
    let selected : Event (Z × Word n) := fun pair => singletonEvent z pair.1 && singletonEvent word pair.2
    let output : Event (Z × Word n) := fun pair => singletonEvent word pair.2
    have bounded : QProb.LE (model.tagged.probVal selected) (model.tagged.probVal output) := by
      apply Nat.mul_le_mul_right
      exact eventMass_mono _ _ _ (fun entry included => (Bool.and_eq_true_iff.mp included).2)
    have outputMass : QProb.Equiv (model.proposal.probVal (singletonEvent word)) cap := by
      have onSlice := QProb.equiv_trans (uniform word contained) certain
      change card * (model.proposal.probVal (singletonEvent word)).num * 1 =
        1 * (1 * (model.proposal.probVal (singletonEvent word)).den) at onSlice
      simp only [Nat.mul_one, Nat.one_mul] at onSlice
      change (model.proposal.probVal (singletonEvent word)).num * card =
        1 * (model.proposal.probVal (singletonEvent word)).den
      rw [Nat.mul_comm, onSlice, Nat.one_mul]
    exact QProb.le_congr oneCell
      (QProb.equiv_trans (model.tagged_output (singletonEvent word)) outputMass) bounded
  · have zero := Nat.eq_zero_of_not_pos live
    simp only [QProb.LE, zero, Nat.zero_mul, Nat.zero_le]

/-- A deterministic output word at each seed is the special case with only
zero and one Bernoulli factors. The grid retains the original seed labels
and may include zeros or different labels with the same output word. -/
def Protocol.deterministic [DecidableEq Z] (law : Distro Z)
    (grid : EntropyGrid Z) (support : law.AlmostSurely (fun z => z ∈ grid.cells))
    (readout : Z → Word n) : Protocol Z n where
  seed := law
  grid := grid
  support := support
  chance := fun z i => if readout z i then QProb.one else QProb.zero
  bounded := by intro z i; cases readout z i <;> decide

theorem Protocol.deterministic_component [DecidableEq Z] (law : Distro Z)
    (grid : EntropyGrid Z) (support : law.AlmostSurely (fun z => z ∈ grid.cells))
    (readout : Z → Word n) (z : Z) (event : Event (Word n)) :
    QProb.Equiv (((Protocol.deterministic law grid support readout).component z).probVal event)
      (if event (readout z) then QProb.one else QProb.zero) := by
  let model := Protocol.deterministic law grid support readout
  apply event_of_single_supported_word
  intro candidate possible
  funext i
  have localPositive := (model.component_word_positive z candidate).mp possible i
  cases value : readout z i <;> cases other : candidate i
  · rfl
  · have zero : QProb.Equiv ((bitLaw (model.chance z i) (model.bounded z i)).pmf true)
        QProb.zero := by
      have chance : model.chance z i = QProb.zero := by simp [model, Protocol.deterministic, value]
      exact QProb.equiv_trans (bitLaw_pmf_true _ _) (by rw [chance]; exact QProb.equiv_refl _)
    rw [other] at localPositive
    exact False.elim (Nat.not_lt_zero _ ((QProb.equiv_num_pos_iff zero).mp localPositive))
  · have zero : QProb.Equiv ((bitLaw (model.chance z i) (model.bounded z i)).pmf false)
        QProb.zero := by
      have chance : model.chance z i = QProb.one := by simp [model, Protocol.deterministic, value]
      exact QProb.equiv_trans (bitLaw_pmf_false _ _) (by rw [chance]; exact QProb.equiv_refl _)
    rw [other] at localPositive
    exact False.elim (Nat.not_lt_zero _ ((QProb.equiv_num_pos_iff zero).mp localPositive))
  · rfl

/-- The actual product-mixture proposal law of a deterministic protocol
is the pushforward of its seed law. -/
theorem Protocol.deterministic_sameLaw [DecidableEq Z] (law : Distro Z)
    (grid : EntropyGrid Z) (support : law.AlmostSurely (fun z => z ∈ grid.cells))
    (readout : Z → Word n) :
    (⟨(Protocol.deterministic law grid support readout).proposal⟩ : Distro (Word n)).SameLaw
      (law.map readout) := by
  intro event
  let model := Protocol.deterministic law grid support readout
  refine QProb.equiv_trans ((QProb.toSignedRatio_equiv_iff _ _).mp ?_)
    (QProb.equiv_symm (law.record.map_probVal readout event))
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event model.seed.record model.component event) ?_
  refine SignedRatio.equiv_trans (law.rationalExpectation_congr _ _ (fun z => ?_))
    (law.rationalExpectation_indicator (fun z => event (readout z)))
  have simple := QProb.toSignedRatio_congr (Protocol.deterministic_component law grid support readout z event)
  cases decision : event (readout z) <;>
    simpa only [decision, Bool.false_eq_true, if_false, if_true, QProb.toSignedRatio_zero,
      QProb.toSignedRatio_one] using simple

/-- Choose a uniformly random slice word as the shared seed, then copy
each coordinate using a deterministic Bernoulli record. -/
def certainWitness (n : Nat) (k : Fin (n + 1)) : Protocol (Word n) n :=
  Protocol.deterministic ((sliceGrid n k).uniform (sliceGrid_positive n k)) (sliceGrid n k)
    ((sliceGrid n k).uniform_support (sliceGrid_positive n k)) id

theorem certainWitness_sameLaw (n : Nat) (k : Fin (n + 1)) :
    (⟨(certainWitness n k).proposal⟩ : Distro (Word n)).SameLaw (certainWitness n k).seed := by
  intro event
  let uniform := (sliceGrid n k).uniform (sliceGrid_positive n k)
  exact QProb.equiv_trans (Protocol.deterministic_sameLaw uniform _ ((sliceGrid n k).uniform_support _)
    id event) (uniform.record.map_probVal id event)

theorem certainWitness_rate (n : Nat) (k : Fin (n + 1)) :
    QProb.Equiv ((certainWitness n k).acceptance k) QProb.one := by
  let model := certainWitness n k
  refine QProb.equiv_trans (certainWitness_sameLaw n k (sliceEvent n k)) ?_
  refine QProb.equiv_trans (model.seed.probVal_congr_positive (sliceEvent n k) topEvent ?_)
    model.seed.record.normalization
  intro atom member live
  exact (mem_sliceGrid _ k).mp (model.support atom member live)

theorem certainWitness_feasible (n : Nat) (k : Fin (n + 1)) (threshold : QProb)
    (positive : 0 < threshold.num) (bounded : QProb.LE threshold QProb.one) :
    (certainWitness n k).Feasible k threshold := by
  let model := certainWitness n k
  have chance := certainWitness_rate n k
  refine ⟨positive, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm chance) bounded, ?_⟩
  intro word contained
  have uniform := (sliceGrid n k).uniform_pmf (sliceGrid_positive n k) word contained
  have pmf := QProb.equiv_trans (certainWitness_sameLaw n k (singletonEvent word))
    (by
      change QProb.Equiv (((sliceGrid n k).uniform (sliceGrid_positive n k)).pmf word) _
      rw [uniform]
      exact QProb.equiv_refl _)
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) pmf)
    (QProb.equiv_trans ?_ (QProb.equiv_symm chance))
  simp [QProb.Equiv, QProb.mul, QProb.ofNat, QProb.one]

theorem certainWitness_cost (n : Nat) (k : Fin (n + 1)) :
    ExactLog.Equiv (certainWitness n k).cost (sliceLog n k) :=
  (sliceGrid n k).uniform_entropy (sliceGrid_positive n k)

theorem sliceLog_zero_of_boundary (n : Nat) (k : Fin (n + 1)) (boundary : k.val = 0 ∨ k.val = n) :
    ExactLog.Equiv (sliceLog n k) ExactLog.zero := by
  have count := sliceGrid_length n k
  have single : (sliceGrid n k).cells.length = 1 := by
    rcases boundary with bottom | top
    · simpa only [bottom, Combinatorics.binom_zero_right] using count
    · simpa only [top, Combinatorics.binom_self] using count
  apply (ExactLog.log_equiv_log_iff _ _).mpr
  change (sliceGrid n k).cells.length * 1 = 1 * 1
  rw [single]

/-- A singleton slice needs no shared entropy at any positive threshold
up to one. The same witness accepts with probability one. -/
theorem singletonSlice_attained (n : Nat) (k : Fin (n + 1)) (threshold : QProb)
    (positive : 0 < threshold.num) (bounded : QProb.LE threshold QProb.one)
    (boundary : k.val = 0 ∨ k.val = n) :
    (certainWitness n k).Feasible k threshold ∧ ExactLog.Equiv (certainWitness n k).cost ExactLog.zero :=
  ⟨certainWitness_feasible n k threshold positive bounded,
    ExactLog.equiv_trans (certainWitness_cost n k) (sliceLog_zero_of_boundary n k boundary)⟩

end Thesis.Probability.Distros.SharedSeedAcceptance
