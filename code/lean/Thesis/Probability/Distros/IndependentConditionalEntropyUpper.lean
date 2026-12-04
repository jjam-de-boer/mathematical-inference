import Thesis.Probability.Distros.IndependentConditionalNet
import Thesis.Probability.Distros.IndependentConditionalEntropy
import Thesis.Probability.Distros.EntropyContinuity
import Thesis.Probability.ExactLogEnclosure

/-!
# Certified sharp upper endpoint for conditional entropy

Coverage is in conditional probability coordinates, so it remains
valid near models with null evidence. Entropy continuity turns a
covered readout into one half of the error budget. The other half
pays for exact rational enclosures used to compare net witnesses.
We maximize the lower ends of those enclosures. The reported upper
endpoint adds the whole budget to the winning lower end, leaving
room for both errors and retaining an actual supported rational law.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct FiniteProbRecord

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)
variable (evidence : Event (Assignment n Value))
variable {B : Type v} [DecidableEq B] (readout : Assignment n Value → B) (grid : EntropyGrid B)
variable (complete : ∀ value, value ∈ grid.cells)
variable (tolerance : QProb)

/-- Sound rational endpoints and a supported tolerance witness, without
an attainment condition for the supremum. -/
structure SharpConditionalEntropyUpper where
  witness : SupportedFactors evidence
  fits : problem.Fits witness.val
  lower : SignedRatio
  upper : SignedRatio
  lower_bound : ExactLog.LE (ExactLog.ofSignedRatio lower) (witness.readoutEntropy evidence readout grid complete)
  upper_bound : ∀ point : SupportedFactors evidence, problem.Fits point.val →
    ExactLog.LE (point.readoutEntropy evidence readout grid complete) (ExactLog.ofSignedRatio upper)
  width : SignedRatio.LE (SignedRatio.sub upper lower) tolerance.toSignedRatio

inductive ConditionalEntropyUpperResult where
  | unsupported (excluded : ∀ point : SupportedFactors evidence, ¬ problem.Fits point.val)
  | bounded (sharp : problem.SharpConditionalEntropyUpper evidence readout grid complete tolerance)

private def halfTolerance (tolerance : QProb) : QProb :=
  ⟨tolerance.num, tolerance.den * 2, Nat.mul_pos tolerance.den_pos (by decide)⟩

private theorem halfTolerance_double (tolerance : QProb) :
    QProb.Equiv (QProb.add (halfTolerance tolerance) (halfTolerance tolerance)) tolerance := by
  simp only [halfTolerance, QProb.Equiv, QProb.add, Nat.mul_add, Nat.add_mul, Nat.mul_two]
  ac_rfl

private theorem covered_entropy (point next : SupportedFactors evidence)
    (positive : 0 < tolerance.num)
    (close : ∀ event,
      QProb.LE (point.conditionalValue event) (QProb.add (next.conditionalValue event) (grid.continuityThreshold tolerance)) ∧
      QProb.LE (next.conditionalValue event) (QProb.add (point.conditionalValue event) (grid.continuityThreshold tolerance))) :
    ExactLog.LE (point.readoutEntropy evidence readout grid complete)
      (ExactLog.add (next.readoutEntropy evidence readout grid complete) (ExactLog.ofSignedRatio tolerance.toSignedRatio)) := by
  let first := conditionalReadout (record n Value point.val) evidence point.property readout
  let second := conditionalReadout (record n Value next.val) evidence next.property readout
  have pmf (p : SupportedFactors evidence) (b : B) :
      QProb.Equiv ((conditionalReadout (record n Value p.val) evidence p.property readout).pmf b)
        (p.conditionalValue (fun x => singletonEvent b (readout x))) :=
    ((record n Value p.val).conditionOn evidence p.property).map_probVal readout (singletonEvent b)
  have bound := Distro.entropy_uniform_continuity first second grid (fun atom _ _ => complete atom.1)
    (fun atom _ _ => complete atom.1) tolerance positive
    (fun b _ => QProb.le_congr (QProb.equiv_symm (pmf point b))
      (QProb.add_congr (QProb.equiv_symm (pmf next b)) (QProb.equiv_refl _)) (close _).1)
    (fun b _ => QProb.le_congr (QProb.equiv_symm (pmf next b))
      (QProb.add_congr (QProb.equiv_symm (pmf point b)) (QProb.equiv_refl _)) (close _).2)
  exact bound.1

/-- Unreduced counts may have huge common factors after multiplying
district records. Remove each fraction's common factor before raising
it to powers in an entropy enclosure. The exact law and bound are
unchanged even when the fraction is zero. -/
private def reduceMass (mass : QProb) : QProb :=
  let divisor := Nat.gcd mass.num mass.den
  ⟨mass.num / divisor, mass.den / divisor,
    Nat.div_pos (Nat.le_of_dvd mass.den_pos (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ mass.den_pos)⟩

private theorem reduceMass_same (mass : QProb) : QProb.Equiv (reduceMass mass) mass := by
  let divisor := Nat.gcd mass.num mass.den
  have num : mass.num / divisor * divisor = mass.num := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have den : mass.den / divisor * divisor = mass.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change mass.num / divisor * mass.den = mass.num * (mass.den / divisor)
  calc
    mass.num / divisor * mass.den = mass.num / divisor * (mass.den / divisor * divisor) := by rw [den]
    _ = (mass.num / divisor * divisor) * (mass.den / divisor) := by ac_rfl
    _ = mass.num * (mass.den / divisor) := by rw [num]

private def reducedEntropy (point : SupportedFactors evidence) : ExactLog :=
  let law := conditionalReadout (record n Value point.val) evidence point.property readout
  ExactLog.listSum (grid.cells.map fun cell => entropyTerm (reduceMass (law.pmf cell)))

private theorem reducedEntropy_same (point : SupportedFactors evidence) :
    ExactLog.Equiv (reducedEntropy evidence readout grid point)
      (point.readoutEntropy evidence readout grid complete) := by
  apply ExactLog.listSum_map_congr
  intro cell _
  exact entropyTerm_congr (reduceMass_same _)

private def lowerOfEnclosure {x : ExactLog} {radius : QProb} (approximation : ExactLog.Enclosure x radius) : SignedRatio :=
  ⟨approximation.lower, approximation.den, approximation.den_pos⟩

private theorem enclosure_score_le {x : ExactLog} {radius : QProb} (approximation : ExactLog.Enclosure x radius) :
    ExactLog.LE x (ExactLog.add (ExactLog.ofSignedRatio (lowerOfEnclosure approximation))
      (ExactLog.ofSignedRatio radius.toSignedRatio)) := by
  let upper := SignedRatio.add (lowerOfEnclosure approximation)
    ⟨(approximation.width : Int), approximation.den, approximation.den_pos⟩
  have same : SignedRatio.Equiv ⟨approximation.lower + (approximation.width : Int), approximation.den, approximation.den_pos⟩ upper := by
    simp only [upper, lowerOfEnclosure, SignedRatio.Equiv, SignedRatio.add, Int.natCast_mul, Int.add_mul]
    ac_rfl
  have width : SignedRatio.LE ⟨(approximation.width : Int), approximation.den, approximation.den_pos⟩ radius.toSignedRatio := by
    apply (SignedRatio.le_iff_cross _ _).mpr
    simpa only [QProb.toSignedRatio, ← Int.natCast_mul, Int.ofNat_le] using Nat.le_of_lt approximation.width_lt
  exact ExactLog.le_trans
    ((ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.ofSignedRatio_congr same)).mp approximation.upper_bound)
    (ExactLog.le_trans
      ((ExactLog.le_congr (ExactLog.ofSignedRatio_add _ _) (ExactLog.equiv_refl _)).mp (ExactLog.le_refl _))
      (ExactLog.add_le_add (ExactLog.le_refl _) ((ExactLog.ofSignedRatio_le_iff _ _).mpr ((SignedRatio.le_iff_cross _ _).mp width))))

/-- Finite search with a coverage certificate over the entire fitted
product family. The support branch is exact because an empty net
would contradict coverage of any supported input. -/
def solveConditionalEntropyUpper (positive : 0 < tolerance.num) :
    problem.ConditionalEntropyUpperResult evidence readout grid complete tolerance := by
  let half := halfTolerance tolerance
  let threshold := grid.continuityThreshold half
  have thresholdPositive : 0 < threshold.num := Nat.zero_lt_one
  let net := problem.conditionalNet evidence threshold
  cases all : net with
  | nil =>
    apply ConditionalEntropyUpperResult.unsupported
    intro point fit
    obtain ⟨candidate, listed, _⟩ := problem.conditionalNet_covers evidence threshold thresholdPositive point fit
    change candidate ∈ net at listed
    rw [all] at listed
    exact List.not_mem_nil listed
  | cons first later =>
    let score := fun p : {point : SupportedFactors evidence // problem.Fits point.val} =>
      reducedEntropy evidence readout grid p.val
    let enclose := fun p => (score p).enclose half positive
    let lower := fun p => lowerOfEnclosure (enclose p)
    let best := maximizing lower first later
    let left := lower best.val
    let right := SignedRatio.add left tolerance.toSignedRatio
    apply ConditionalEntropyUpperResult.bounded
    have winning := (ExactLog.le_congr (ExactLog.equiv_refl _)
      (reducedEntropy_same evidence readout grid complete best.val.val)).mp (enclose best.val).lower_bound
    refine ⟨best.val.val, best.val.property, left, right, winning, ?_, ?_⟩
    · intro point fit
      obtain ⟨candidate, listed, covered⟩ := problem.conditionalNet_covers evidence threshold thresholdPositive point fit
      have near := covered_entropy evidence readout grid complete half point candidate.val positive covered
      change candidate ∈ net at listed
      rw [all] at listed
      have bestLower := best.property.2 candidate listed
      have better := (ExactLog.ofSignedRatio_le_iff _ _).mpr ((SignedRatio.le_iff_cross _ _).mp bestLower)
      have enclosed := (ExactLog.le_congr (reducedEntropy_same evidence readout grid complete candidate.val)
        (ExactLog.equiv_refl _)).mp (enclosure_score_le (enclose candidate))
      have scoreBound := ExactLog.le_trans enclosed (ExactLog.add_le_add better (ExactLog.le_refl _))
      refine ExactLog.le_trans near (ExactLog.le_trans (ExactLog.add_le_add scoreBound (ExactLog.le_refl _)) ?_)
      rw [ExactLog.add_assoc]
      have halves := ExactLog.equiv_trans (ExactLog.ofSignedRatio_add half.toSignedRatio half.toSignedRatio)
        (ExactLog.ofSignedRatio_congr
          (QProb.toSignedRatio_add half half ▸ QProb.toSignedRatio_congr (halfTolerance_double tolerance)))
      exact (ExactLog.le_congr
        (ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) halves) (ExactLog.ofSignedRatio_add _ _))
        (ExactLog.equiv_refl _)).mpr (ExactLog.le_refl _)
    · apply (SignedRatio.sub_le_iff_le_add _ _ _).mpr
      exact (SignedRatio.le_congr (SignedRatio.add_comm _ _) (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _)

end Thesis.Probability.Distros.IndependentMomentProblem
