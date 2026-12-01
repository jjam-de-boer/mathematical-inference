import Thesis.Causality.SymmetryEntropy
import Thesis.Probability.Distros.EntropyDataProcessing

/-!
# Finite orbit probabilities and their uniform lift

An orbit label can be supplied by a direct computation such as Hamming
weight. A representative and a proof that equal labels are exactly the
common orbits make that computation a verified quotient. The proof
layer lists the underlying finite states. Reduced algorithms can keep
only labels, orbit sizes and moment rows.

Compression is an ordinary pushforward. The uniform lift samples the
representative of each reduced state and averages it over the supplied
action. This leaves the label mass unchanged and ensures equal mass
within each orbit. The entropy of the lift is the reduced Shannon entropy
plus the mean log orbit cardinality. A zero-mass orbit still has its
actual cardinality, and contributes zero to both terms.
-/

namespace Thesis.Causality.FiniteSymmetry

open Probability Probability.Distros FiniteProbRecord

/-- A finite orbit presentation with explicit representatives. The
labels may be computed independently of any orbit enumeration. -/
structure OrbitQuotient (G : Group) (A : Type u) (B : Type v) [DecidableEq A] where
  action : Action G A
  source : EntropyGrid A
  sourceComplete : ∀ value, value ∈ source.cells
  target : EntropyGrid B
  targetComplete : ∀ orbit, orbit ∈ target.cells
  label : A → B
  representative : B → A
  covers : ∀ orbit, label (representative orbit) = orbit
  sameOrbit : ∀ base value, label value = label base ↔ action.orbitEvent base value = true

namespace OrbitQuotient

variable {G : Group} {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem label_invariant (quotient : OrbitQuotient G A B) (g : G.Carrier) (value : A) :
    quotient.label (quotient.action.act g value) = quotient.label value :=
  (quotient.sameOrbit value (quotient.action.act g value)).mpr
    ((quotient.action.orbitEvent_true_iff ..).mpr ⟨g, rfl⟩)

omit [DecidableEq B] in
theorem source_stable (quotient : OrbitQuotient G A B) (g : G.Carrier) (value : A)
    (_ : value ∈ quotient.source.cells) : quotient.action.act g value ∈ quotient.source.cells :=
  quotient.sourceComplete _

def sourceSupport (quotient : OrbitQuotient G A B) (law : Distro A) :
    law.AlmostSurely (fun value => value ∈ quotient.source.cells) :=
  fun atom _ _ => quotient.sourceComplete atom.1

def targetSupport (quotient : OrbitQuotient G A B) (law : Distro B) :
    law.AlmostSurely (fun value => value ∈ quotient.target.cells) :=
  fun atom _ _ => quotient.targetComplete atom.1

/-- Each fiber is a nonempty finite set of distinct microstates. -/
def fiberGrid (quotient : OrbitQuotient G A B) (orbit : B) : EntropyGrid A :=
  ⟨quotient.source.fiber quotient.label orbit, quotient.source.fiber_nodup quotient.label orbit⟩

theorem mem_fiberGrid (quotient : OrbitQuotient G A B) (orbit : B) (value : A) :
    value ∈ (quotient.fiberGrid orbit).cells ↔ quotient.label value = orbit := by
  simp [fiberGrid, EntropyGrid.fiber, quotient.sourceComplete]

def orbitSize (quotient : OrbitQuotient G A B) (orbit : B) : Nat :=
  (quotient.fiberGrid orbit).cells.length

theorem orbitSize_positive (quotient : OrbitQuotient G A B) (orbit : B) :
    0 < quotient.orbitSize orbit :=
  List.length_pos_of_mem ((quotient.mem_fiberGrid orbit (quotient.representative orbit)).mpr (quotient.covers orbit))

theorem orbitCells_eq (quotient : OrbitQuotient G A B) (base : A) :
    quotient.action.orbitCells quotient.source base = (quotient.fiberGrid (quotient.label base)).cells := by
  unfold Action.orbitCells fiberGrid EntropyGrid.fiber
  congr 1
  funext value
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (quotient.sameOrbit base value).symm

def compress (quotient : OrbitQuotient G A B) (law : Distro A) : Distro B :=
  law.map quotient.label

/-- Lift each orbit's mass uniformly, without any condition that its
mass be positive. The intermediate representatives are concrete data. -/
def lift (quotient : OrbitQuotient G A B) (law : Distro B) : Distro A :=
  quotient.action.average (law.map quotient.representative)

omit [DecidableEq B] in
theorem compress_invariant (quotient : OrbitQuotient G A B) (law : Distro A) :
    (quotient.compress (quotient.action.average law)).SameLaw (quotient.compress law) := by
  intro event
  refine QProb.equiv_trans ((quotient.action.average law).map_probVal quotient.label event) ?_
  refine QProb.equiv_trans (quotient.action.average_event law (fun value => event (quotient.label value))
    (fun g value => congrArg event (quotient.label_invariant g value))) ?_
  exact QProb.equiv_symm (law.map_probVal quotient.label event)

omit [DecidableEq B] in
theorem compress_lift (quotient : OrbitQuotient G A B) (law : Distro B) :
    (quotient.compress (quotient.lift law)).SameLaw law := by
  refine (quotient.compress_invariant (law.map quotient.representative)).trans ?_
  intro event
  exact QProb.equiv_trans ((law.map quotient.representative).map_probVal quotient.label event)
    (QProb.equiv_trans (law.map_probVal quotient.representative _)
      (law.record.probVal_congr _ _ (fun orbit => congrArg event (quotient.covers orbit))))

theorem compress_pmf (quotient : OrbitQuotient G A B) (law : Distro A) (base : A) :
    QProb.Equiv ((quotient.compress law).pmf (quotient.label base))
      (law.record.probVal (quotient.action.orbitEvent base)) := by
  refine QProb.equiv_trans (law.map_pmf quotient.label _) (law.record.probVal_congr _ _ ?_)
  intro value
  apply Bool.eq_iff_iff.mpr
  simpa only [singletonEvent, decide_eq_true_eq] using quotient.sameOrbit base value

theorem average_pmf (quotient : OrbitQuotient G A B) (law : Distro A) (base : A) :
    QProb.Equiv ((quotient.action.average law).pmf base)
      (QProb.mul ((quotient.compress law).pmf (quotient.label base))
        ⟨1, quotient.orbitSize (quotient.label base), quotient.orbitSize_positive _⟩) := by
  have size := quotient.action.average_pmf_mul_orbitSize law quotient.source
    quotient.source_stable base (quotient.sourceComplete base)
  rw [quotient.orbitCells_eq base] at size
  have mass := QProb.equiv_trans size (QProb.equiv_symm (quotient.compress_pmf law base))
  simp only [QProb.Equiv, QProb.scale, QProb.mul, Nat.mul_one] at mass ⊢
  simpa only [orbitSize, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using mass

theorem lift_pmf (quotient : OrbitQuotient G A B) (law : Distro B) (value : A) :
    QProb.Equiv ((quotient.lift law).pmf value)
      (QProb.mul (law.pmf (quotient.label value))
        ⟨1, quotient.orbitSize (quotient.label value), quotient.orbitSize_positive _⟩) := by
  refine QProb.equiv_trans (quotient.average_pmf (law.map quotient.representative) value) ?_
  have same := quotient.compress_lift law (singletonEvent (quotient.label value))
  have before := quotient.compress_invariant (law.map quotient.representative) (singletonEvent (quotient.label value))
  exact QProb.mul_congr (QProb.equiv_trans (QProb.equiv_symm before) same) (QProb.equiv_refl _)

theorem lift_compress (quotient : OrbitQuotient G A B) (law : Distro A) :
    (quotient.lift (quotient.compress law)).SameLaw (quotient.action.average law) := by
  apply Distro.sameLaw_of_pmf
  intro value
  exact QProb.equiv_trans (quotient.lift_pmf (quotient.compress law) value)
    (QProb.equiv_symm (quotient.average_pmf law value))

/-- Objective on the reduced law. The scale of each count is part of
the physical state space rather than the atom representation of the law. -/
def entropyObjective (quotient : OrbitQuotient G A B) (law : Distro B) : ExactLog :=
  ExactLog.add (law.entropy quotient.target (quotient.targetSupport law))
    (law.gridLogExpectation quotient.target (fun orbit =>
      ExactLog.log (PositiveRatio.ofNat (quotient.orbitSize orbit) (quotient.orbitSize_positive orbit))))

/-- The uniform lift has the reduced entropy plus the expected log
orbit cardinality. The grouping proof works at zero orbit masses. -/
theorem entropy_lift (quotient : OrbitQuotient G A B) (law : Distro B) :
    ExactLog.Equiv ((quotient.lift law).entropy quotient.source (quotient.sourceSupport _))
      (quotient.entropyObjective law) := by
  refine ExactLog.equiv_trans ((quotient.lift law).entropy_fiber_regroup quotient.label
    quotient.source quotient.target (quotient.sourceSupport _) quotient.targetComplete) ?_
  let score := fun orbit => ExactLog.scaleRatio (law.pmf orbit)
    (ExactLog.log (PositiveRatio.ofNat (quotient.orbitSize orbit) (quotient.orbitSize_positive orbit)))
  have inner (orbit : B) :
      ExactLog.Equiv (entropySum (((quotient.fiberGrid orbit).cells).map (quotient.lift law).pmf))
        (ExactLog.add (entropyTerm (law.pmf orbit)) (score orbit)) := by
    let cells := quotient.fiberGrid orbit
    let positive := quotient.orbitSize_positive orbit
    let uniform := cells.uniform positive
    have factor (value : A) (listed : value ∈ cells.cells) :
        QProb.Equiv ((quotient.lift law).pmf value) (QProb.mul (law.pmf orbit) (uniform.pmf value)) := by
      have label := (quotient.mem_fiberGrid orbit value).mp listed
      have valueMass := quotient.lift_pmf law value
      rw [label] at valueMass
      rw [cells.uniform_pmf positive value listed]
      exact valueMass
    have normalized := uniform.pmf_grid_normalization cells (cells.uniform_support positive)
    have scaling := entropySum_scale_normalized (law.pmf orbit) (cells.cells.map uniform.pmf) normalized
    rw [List.map_map] at scaling
    have uniformEntropy : ExactLog.Equiv (entropySum (cells.cells.map uniform.pmf))
        (ExactLog.log (PositiveRatio.ofNat (quotient.orbitSize orbit) positive)) := by
      simpa only [Distro.entropy, entropySum, List.map_map, Function.comp_def] using cells.uniform_entropy positive
    refine ExactLog.equiv_trans (entropySum_map_congr cells.cells (quotient.lift law).pmf
      (fun value => QProb.mul (law.pmf orbit) (uniform.pmf value)) factor) ?_
    exact ExactLog.equiv_trans scaling
      (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.scaleRatio_value_congr _ uniformEntropy))
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr quotient.target.cells _ _
    (fun orbit _ => inner orbit)) ?_
  exact ExactLog.listSum_map_add quotient.target.cells (fun orbit => entropyTerm (law.pmf orbit)) score

/-- Compressing followed by uniform lifting can only increase entropy,
and does so exactly by the KL loss from symmetry averaging. -/
theorem entropy_le_compress_objective (quotient : OrbitQuotient G A B) (law : Distro A) :
    ExactLog.LE (law.entropy quotient.source (quotient.sourceSupport law))
      (quotient.entropyObjective (quotient.compress law)) := by
  have increased := quotient.action.entropy_le_average law quotient.source (quotient.sourceSupport law)
    quotient.source_stable
  have liftEqual := Distro.entropy_sameLaw (quotient.lift_compress law) quotient.source
    (quotient.sourceSupport _) (quotient.sourceSupport _)
  exact (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.equiv_trans (ExactLog.equiv_symm liftEqual) (quotient.entropy_lift (quotient.compress law)))).mp increased

end OrbitQuotient

end Thesis.Causality.FiniteSymmetry
