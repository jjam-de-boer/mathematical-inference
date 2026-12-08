import Thesis.Probability.AffineInterval
import Thesis.Probability.Distros.EntropyUniform
import Thesis.Probability.Distros.FiniteGridMoments
import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.Distros.PositiveSupport
import Thesis.Probability.ExchangeableCountEntropy
import Thesis.Probability.FiniteProductExtensional

/-!
# Shared seeds, independent bits and a fixed acceptance event

There is one draw of the seed per proposal. Conditional on the seed, each
coordinate uses its own Bernoulli record. The test only sees the output;
in particular it may create dependence between bits that were independent
before the test. The cost is the entropy of the seed law before the test.
Repeated occurrences of one seed label contribute to the same seed mass.

The seed carrier need not be finite: its finite record and declared grid
carry all the mass. Zero-weight entries and deterministic factors are
allowed. Neither the carrier nor the grid has a prescribed size.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

/-- An output word is a finite assignment of Boolean labels. -/
abbrev Word (n : Nat) := Fin n → Bool

/-- A seed law with a finite entropy grid, and the same family of product
components for every choice of acceptance threshold. -/
structure Protocol (Z : Type u) (n : Nat) [DecidableEq Z] where
  seed : Distro Z
  grid : EntropyGrid Z
  support : seed.AlmostSurely (fun z => z ∈ grid.cells)
  chance : Z → Fin n → QProb
  bounded : ∀ z i, QProb.LE (chance z i) QProb.one

/-- The probability record for one proposal given a particular seed. -/
def Protocol.component [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    FiniteProbRecord (Word n) :=
  FiniteProduct.record n (fun _ => Bool)
    (fun i => QProb.bernoulliRecord (model.chance z i) (model.bounded z i))

/-- The output law before acceptance, obtained by actually drawing the
seed and then drawing from its product of local records. -/
def Protocol.proposal [DecidableEq Z] (model : Protocol Z n) : FiniteProbRecord (Word n) :=
  (RecordMixture.ofSelector model.seed.record model.component).law

/-- Unconditional seed entropy in bits, paid once per proposal. -/
def Protocol.cost [DecidableEq Z] (model : Protocol Z n) : ExactLog :=
  model.seed.entropy model.grid model.support

/-- Accept exactly the words of weight `k`. The test has no seed input. -/
def sliceEvent (n : Nat) (k : Fin (n + 1)) : Event (Word n) :=
  fun word => decide (ExchangeableCountEntropy.count n word = k)

/-- All words on the requested slice, with one entry per distinct word. -/
def sliceGrid (n : Nat) (k : Fin (n + 1)) : EntropyGrid (Word n) :=
  ⟨(ExchangeableCountEntropy.binaryGrid n).cells.filter (sliceEvent n k),
    (ExchangeableCountEntropy.binaryGrid n).distinct.filter _⟩

theorem mem_sliceGrid (word : Word n) (k : Fin (n + 1)) :
    word ∈ (sliceGrid n k).cells ↔ sliceEvent n k word = true := by
  simp only [sliceGrid, List.mem_filter]
  exact ⟨And.right, fun accepted => ⟨ExchangeableCountEntropy.binaryGrid_complete n word, accepted⟩⟩

/-- The entropy and frontier formulas use the cardinality of the slice,
including the two singleton boundary slices. -/
theorem sliceGrid_length (n : Nat) (k : Fin (n + 1)) :
    (sliceGrid n k).cells.length = Combinatorics.binom n k.val := by
  rw [← ExchangeableCountEntropy.countBinom_eq]
  exact (ExchangeableCountEntropy.multiplicity_is_fiber_size n k).symm

theorem sliceGrid_positive (n : Nat) (k : Fin (n + 1)) :
    0 < (sliceGrid n k).cells.length := by
  rw [sliceGrid_length]
  exact binom_pos_of_le n k.val (Nat.le_of_lt_succ k.isLt)

def Protocol.acceptance [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1)) : QProb :=
  model.proposal.probVal (sliceEvent n k)

/-- For a word on the slice, conditioning divides its unconditional mass
by the acceptance mass. We express equality to the uniform law by cross
multiplication. The positive threshold makes this conditioning supported.
Rejected outputs have zero mass *in the conditioned law*, even when their
proposal probabilities are positive. -/
def Protocol.UniformOnAcceptance [DecidableEq Z] (model : Protocol Z n)
    (k : Fin (n + 1)) : Prop :=
  letI : DecidableEq (Word n) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool)
    (fun _ => inferInstance)
  ∀ word ∈ (sliceGrid n k).cells,
    QProb.Equiv (QProb.mul (QProb.ofNat (sliceGrid n k).cells.length)
      (model.proposal.probVal (singletonEvent word))) (model.acceptance k)

/-- The constraint uses **at least** the stated rational rate. A construction
may overshoot it, including on the zero-cost branch of the frontier. -/
structure Protocol.Feasible [DecidableEq Z] (model : Protocol Z n)
    (k : Fin (n + 1)) (threshold : QProb) : Prop where
  positive : 0 < threshold.num
  accepted : QProb.LE threshold (model.acceptance k)
  uniform : model.UniformOnAcceptance k

/-- The lower acceptance constraint supplies the positivity required for
the repository's proof-carrying conditioning operation. -/
theorem Protocol.Feasible.supported [DecidableEq Z] {model : Protocol Z n}
    {k : Fin (n + 1)} {threshold : QProb} (fit : model.Feasible k threshold) :
    model.proposal.EventPositive (sliceEvent n k) := by
  change 0 < (model.acceptance k).num
  have positive := Nat.mul_pos fit.positive (model.acceptance k).den_pos
  exact Nat.pos_of_ne_zero (fun zero => by
    have ordered := fit.accepted
    unfold QProb.LE at ordered
    rw [zero, Nat.zero_mul] at ordered
    exact (Nat.not_lt_of_ge ordered) positive)

/-- The weighted event law integrates seed labels against their actual
PMF, including when a label occurs more than once in the ticket record.
Null labels outside the grid contribute nothing. -/
theorem Protocol.proposal_event [DecidableEq Z] (model : Protocol Z n) (event : Event (Word n)) :
    QProb.Equiv (model.proposal.probVal event)
      (QProb.listSum (model.grid.cells.map (fun z =>
        QProb.mul (model.seed.pmf z) ((model.component z).probVal event)))) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum]
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event model.seed.record model.component event) ?_
  refine SignedRatio.equiv_trans (model.seed.rationalExpectation_grid_pmf model.grid.cells
    model.grid.distinct model.support _) ?_
  rw [List.map_map]
  apply SignedRatio.listSum_map_congr
  intro z
  rw [Function.comp_apply, QProb.toSignedRatio_mul]
  exact SignedRatio.equiv_refl _

/-- Cross multiplication verifies exactly uniformity of any declared
finite accepted set, including when off-set singletons have positive
unconditional proposal mass. Keep the evidence proof explicit. -/
theorem Protocol.conditionOn_uniform_grid [DecidableEq Z] (model : Protocol Z n)
    (grid : EntropyGrid (Word n)) (positive : 0 < grid.cells.length) (accept : Event (Word n))
    (members : ∀ word, accept word = true ↔ word ∈ grid.cells)
    (supported : model.proposal.EventPositive accept) :
    (letI : DecidableEq (Word n) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool)
      (fun _ => inferInstance)
     ∀ word ∈ grid.cells,
      QProb.Equiv (QProb.mul (QProb.ofNat grid.cells.length)
        (model.proposal.probVal (singletonEvent word))) (model.proposal.probVal accept)) ↔
      (⟨model.proposal.conditionOn accept supported⟩ : Distro (Word n)).SameLaw
        (grid.uniform positive) := by
  letI : DecidableEq (Word n) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool)
    (fun _ => inferInstance)
  let uniform := grid.uniform positive
  let accepted := model.proposal.conditionOn accept supported
  have filtered (word : Word n) (selected : accept word = true) :
      eventMass accepted.atoms (singletonEvent word) =
        eventMass model.proposal.atoms (singletonEvent word) := by
    change eventMass (model.proposal.atoms.filter (fun atom => accept atom.1)) _ = _
    rw [eventMass_filter_event]
    apply eventMass_congr
    intro x
    by_cases same : x = word
    · subst x
      simp only [selected, Bool.true_and]
    · simp [singletonEvent, same]
  have equivalence (word : Word n) (listed : word ∈ grid.cells) :
      QProb.Equiv (QProb.mul (QProb.ofNat grid.cells.length)
        (model.proposal.probVal (singletonEvent word))) (model.proposal.probVal accept) ↔
      QProb.Equiv (accepted.probVal (singletonEvent word)) (uniform.pmf word) := by
    rw [EntropyGrid.uniform_pmf _ _ _ listed]
    have same := filtered word ((members word).mpr listed)
    change
      grid.cells.length * eventMass model.proposal.atoms (singletonEvent word) *
          model.proposal.den = eventMass model.proposal.atoms accept *
          (1 * model.proposal.den) ↔
        eventMass accepted.atoms (singletonEvent word) * grid.cells.length =
          1 * eventMass model.proposal.atoms accept
    rw [same, Nat.one_mul, Nat.one_mul,
      Nat.mul_comm grid.cells.length (eventMass model.proposal.atoms (singletonEvent word))]
    exact ⟨Nat.eq_of_mul_eq_mul_right model.proposal.den_pos,
      fun equal => congrArg (· * model.proposal.den) equal⟩
  constructor
  · intro fit
    apply Distro.sameLaw_of_pmf
    intro word
    by_cases listed : word ∈ grid.cells
    · exact (equivalence word listed).mp (fit word listed)
    · have rejected : accept word = false :=
        Bool.eq_false_iff.mpr (fun selected => listed ((members word).mp selected))
      have impossible : eventMass accepted.atoms (singletonEvent word) = 0 := by
        change eventMass (model.proposal.atoms.filter (fun atom => accept atom.1)) _ = _
        rw [eventMass_filter_event, ← eventMass_false model.proposal.atoms]
        apply eventMass_congr
        intro x
        by_cases same : x = word
        · subst x
          simp only [rejected, Bool.false_and]
        · simp [singletonEvent, same]
      have absent : QProb.Equiv (uniform.pmf word) QProb.zero :=
        uniform.pmf_zero_of_almostSure_ne word
          (fun atom member weight equal => listed (equal ▸ grid.uniform_support
            positive atom member weight))
      have zero : QProb.Equiv (accepted.probVal (singletonEvent word)) QProb.zero := by
        simp [QProb.Equiv, probVal, impossible, QProb.zero]
      exact QProb.equiv_trans zero (QProb.equiv_symm absent)
  · intro same word listed
    exact (equivalence word listed).mpr (same (singletonEvent word))

/-- A fixed-weight slice is a special case of the finite uniformity test. -/
theorem Protocol.conditionOn_uniform [DecidableEq Z] (model : Protocol Z n)
    (k : Fin (n + 1)) (supported : model.proposal.EventPositive (sliceEvent n k)) :
    model.UniformOnAcceptance k ↔
      (⟨model.proposal.conditionOn (sliceEvent n k) supported⟩ : Distro (Word n)).SameLaw
        ((sliceGrid n k).uniform (sliceGrid_positive n k)) :=
  model.conditionOn_uniform_grid (sliceGrid n k) (sliceGrid_positive n k) (sliceEvent n k)
    (fun word => (mem_sliceGrid word k).symm) supported

/-- The singleton mass of a proposal conditional on its seed is the
product of the singleton masses of the independent Booleans. -/
theorem Protocol.component_word [DecidableEq Z] (model : Protocol Z n) (z : Z) (word : Word n) :
    letI : DecidableEq (Word n) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool)
      (fun _ => inferInstance)
    QProb.Equiv ((model.component z).probVal (singletonEvent word))
      (FiniteProduct.qProduct n (fun i =>
        (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).probVal
          (singletonEvent (word i)))) := by
  let decEq (_ : Fin n) : DecidableEq Bool := inferInstance
  have product := FiniteProduct.record_rectangular_probVal n (fun _ => Bool)
    (fun i => QProb.bernoulliRecord (model.chance z i) (model.bounded z i))
    (fun i value => @decide (value = word i) (decEq i _ _))
  rw [FiniteProduct.rectangularEvent_assignment_singleton decEq word] at product
  exact product

end Thesis.Probability.Distros.SharedSeedAcceptance
