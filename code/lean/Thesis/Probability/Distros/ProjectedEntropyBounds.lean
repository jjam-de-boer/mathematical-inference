import Thesis.Probability.Distros.ProjectedEntropyBoxes
import Thesis.Probability.ExactLogRationalArithmetic

/-!
# Certified two-sided entropy bounds for finite readouts

The evidence is a rational linear problem on source laws. Entropy is
evaluated on their pushforward by a separately declared finite readout.
Select the least and greatest entropy among one witness per feasible
readout box. Uniform entropy continuity then bounds both extrema over
the entire rational feasible class. Finally enclose the witness entropies
with rational endpoints. Half of the requested width is assigned to box
approximation, and half to enclosing the logarithms.

Both returned witnesses satisfy the original source evidence exactly.
One may use them to realize the endpoints in an application, even if
the ideal maximum is irrational. An incompatible source problem carries
its original linear refutation instead of a vacuous pair of bounds.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

open ExactLog

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
private theorem readoutSupport (readout : A → B) (grid : EntropyGrid B)
    (covers : ∀ a, readout a ∈ grid.cells) (law : Distro A) :
    (law.map readout).AlmostSurely (fun cell => cell ∈ grid.cells) := by
  intro atom member _
  change atom ∈ law.record.atoms.map (fun original => (readout original.1, original.2)) at member
  rcases List.mem_map.mp member with ⟨original, _, rfl⟩
  exact covers original.1

/-- The entropy of the readout, with all of its declared cells retained
and duplicate source atoms combined by the map. -/
def readoutEntropy (readout : A → B) (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells)
    (law : Distro A) : ExactLog :=
  (law.map readout).entropy grid (readoutSupport readout grid covers law)

private structure ReadoutEntropyApproximation (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells) (tolerance : QProb) where
  least : problem.CompatibleLaw
  greatest : problem.CompatibleLaw
  close : ∀ law, problem.Admissible law →
    LE (readoutEntropy readout grid covers least.distro)
      (add (readoutEntropy readout grid covers law) (ofQProb tolerance)) ∧
    LE (readoutEntropy readout grid covers law)
      (add (readoutEntropy readout grid covers greatest.distro) (ofQProb tolerance))

private def approximateReadoutEntropy (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells) (initial : problem.CompatibleLaw)
    (tolerance : QProb) (positive : 0 < tolerance.num) :
    ReadoutEntropyApproximation problem readout grid covers tolerance := by
  have nonempty := grid.nonempty_of_support (initial.distro.map readout) (readoutSupport readout grid covers _)
  let universal := log (PositiveRatio.ofNat grid.cells.length nonempty)
  -- A singleton readout already has entropy zero. More generally the
  -- log-cardinality estimate can certify both endpoints at coarse tolerance.
  if enough : LE universal (ofQProb tolerance) then
    refine ⟨initial, initial, ?_⟩
    intro law _
    have bounded (source : Distro A) : LE (readoutEntropy readout grid covers source) (ofQProb tolerance) :=
      le_trans ((source.map readout).entropy_le_log_card grid (readoutSupport readout grid covers _) nonempty) enough
    have extend (source : Distro A) : LE (ofQProb tolerance)
        (add (readoutEntropy readout grid covers source) (ofQProb tolerance)) := by
      have nonnegative := (source.map readout).entropy_nonnegative grid (readoutSupport readout grid covers _)
      have added := (add_le_add_right_iff _ _ (ofQProb tolerance)).mpr nonnegative
      rwa [zero_add] at added
    exact ⟨le_trans (bounded initial.distro) (extend law),
      le_trans (bounded law) (extend initial.distro)⟩
  else
    let threshold := grid.continuityThreshold tolerance
    let candidates := problem.readoutBoxCandidates readout grid threshold.den threshold.den_pos
    let score := fun candidate : problem.CompatibleLaw => readoutEntropy readout grid covers candidate.distro
    let least := selectScoreMaximum (fun candidate => neg (score candidate)) initial candidates
    let greatest := selectScoreMaximum score initial candidates
    refine ⟨least, greatest, ?_⟩
    intro law valid
    obtain ⟨witness, member, close⟩ := problem.readoutBoxCandidates_cover readout grid
      threshold.den threshold.den_pos law valid
    have continuity := (law.map readout).entropy_uniform_continuity (witness.distro.map readout)
      grid (readoutSupport readout grid covers law) (readoutSupport readout grid covers witness.distro)
      tolerance positive (fun cell listed => (close cell listed).1) (fun cell listed => (close cell listed).2)
    have lowest : LE (score least) (score witness) :=
      (neg_le_neg_iff _ _).mp ((selectScoreMaximum_bounds (fun candidate => neg (score candidate)) initial candidates).2 witness member)
    have highest : LE (score witness) (score greatest) :=
      (selectScoreMaximum_bounds score initial candidates).2 witness member
    exact ⟨le_trans lowest continuity.2,
      le_trans continuity.1 ((add_le_add_right_iff _ _ _).mpr highest)⟩

/-- Certified rational lower and upper entropy bounds for every compatible
law, with a witness within the requested gap at each endpoint. A signed
lower endpoint permits outward rounding below zero when the minimum
entropy is small. Source probability weights remain nonnegative. -/
structure ReadoutEntropyBounds (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells) (tolerance : QProb) where
  least : problem.CompatibleLaw
  greatest : problem.CompatibleLaw
  lower : SignedRatio
  upper : QProb
  bounds : ∀ law, problem.Admissible law →
    LE (ofSignedRatio lower) (readoutEntropy readout grid covers law) ∧
    LE (readoutEntropy readout grid covers law) (ofQProb upper)
  lowerGap : LE (readoutEntropy readout grid covers least.distro)
    (add (ofSignedRatio lower) (ofQProb tolerance))
  upperGap : LE (ofQProb upper)
    (add (readoutEntropy readout grid covers greatest.distro) (ofQProb tolerance))

private theorem rational_sub (left right : SignedRatio) :
    Equiv (sub (ofSignedRatio left) (ofSignedRatio right)) (ofSignedRatio (SignedRatio.sub left right)) := by
  unfold sub SignedRatio.sub
  rw [← ofSignedRatio_neg]
  exact ofSignedRatio_add _ _

private theorem sub_add_restore (x error : ExactLog) : Equiv (add (sub x error) error) x :=
  equiv_trans (add_comm _ _) (add_sub_cancel _ _)

/-- Convert both symbolic endpoint approximations into rational bounds.
The exact witnesses are returned together with their separate errors. -/
def certifyReadoutEntropy (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells) (initial : problem.CompatibleLaw)
    (tolerance : QProb) (positive : 0 < tolerance.num) : ReadoutEntropyBounds problem readout grid covers tolerance := by
  let half : QProb := ⟨tolerance.num, 2 * tolerance.den, Nat.mul_pos (by decide) tolerance.den_pos⟩
  let error := ofQProb half
  let approximate := approximateReadoutEntropy problem readout grid covers initial half positive
  let loLaw := approximate.least.distro
  let hiLaw := approximate.greatest.distro
  let lo := encloseNonnegative (readoutEntropy readout grid covers loLaw)
    ((loLaw.map readout).entropy_nonnegative grid (readoutSupport readout grid covers loLaw)) half positive
  let hi := encloseNonnegative (readoutEntropy readout grid covers hiLaw)
    ((hiLaw.map readout).entropy_nonnegative grid (readoutSupport readout grid covers hiLaw)) half positive
  let lower := SignedRatio.sub lo.lower.toSignedRatio half.toSignedRatio
  let upper := QProb.add hi.upper half
  have halves : QProb.Equiv (QProb.add half half) tolerance := by
    refine QProb.equiv_trans (QProb.add_mk_same_den (2 * tolerance.den)
      (Nat.mul_pos (by decide) tolerance.den_pos) tolerance.num tolerance.num) ?_
    simp only [QProb.Equiv, Nat.add_mul, Nat.two_mul, Nat.mul_add]
  have fullError : Equiv (add error error) (ofQProb tolerance) := by
    change Equiv (add (ofQProb half) (ofQProb half)) (ofQProb tolerance)
    rw [ofQProb_add]
    exact (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr halves)
  have lowerShift : Equiv (add (ofSignedRatio lower) error) (ofQProb lo.lower) :=
    equiv_trans (add_congr (equiv_symm (rational_sub _ _)) (equiv_refl _)) (sub_add_restore _ _)
  have upperShift : add (ofQProb hi.upper) error = ofQProb upper :=
    ofQProb_add _ _
  refine ⟨approximate.least, approximate.greatest, lower, upper, ?_, ?_, ?_⟩
  · intro law valid
    have near := approximate.close law valid
    refine ⟨?_, le_trans near.2 ?_⟩
    · apply (add_le_add_right_iff _ _ error).mp
      exact (le_congr lowerShift (equiv_refl _)).mpr (le_trans lo.lower_bound near.1)
    · rw [← upperShift]
      exact (add_le_add_right_iff _ _ error).mpr hi.upper_bound
  · have width := (ofQProb_le_iff _ _).mpr lo.width_bound
    rw [← ofQProb_add] at width
    have combined : Equiv (add (ofQProb lo.lower) error) (add (ofSignedRatio lower) (ofQProb tolerance)) := by
      refine equiv_trans (add_congr (equiv_symm lowerShift) (equiv_refl _)) ?_
      rw [add_assoc]
      exact add_congr (equiv_refl _) fullError
    exact (le_congr (equiv_refl _) combined).mp (le_trans lo.upper_bound width)
  · have width := (ofQProb_le_iff _ _).mpr hi.width_bound
    rw [← ofQProb_add] at width
    rw [← upperShift]
    have rounded := (add_le_add_right_iff _ _ error).mpr (le_trans width
      ((add_le_add_right_iff _ _ error).mpr hi.lower_bound))
    rw [add_assoc] at rounded
    exact (le_congr (equiv_refl _) (add_congr (equiv_refl _) fullError)).mp rounded

inductive ReadoutEntropyResult (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells) (tolerance : QProb) where
  | feasible : ReadoutEntropyBounds problem readout grid covers tolerance →
      ReadoutEntropyResult problem readout grid covers tolerance
  | infeasible : RationalLinear.Infeasibility problem.cells.length problem.rows →
      ReadoutEntropyResult problem readout grid covers tolerance

/-- Exact feasibility followed by two-sided entropy certification. The
finite box reference algorithm may be expensive at fine tolerances. -/
def solveReadoutEntropy (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (covers : ∀ a, readout a ∈ grid.cells)
    (tolerance : QProb) (positive : 0 < tolerance.num) :
    ReadoutEntropyResult problem readout grid covers tolerance :=
  match problem.solve with
  | .feasible initial => .feasible (certifyReadoutEntropy problem readout grid covers initial tolerance positive)
  | .infeasible certificate => .infeasible certificate

end Thesis.Probability.Distros.PartialMomentProblem
