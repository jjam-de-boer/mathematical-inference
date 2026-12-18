import Thesis.Probability.Distros.RationalConditionalBounds
import Thesis.Probability.Distros.RationalClearing
import Thesis.Probability.Distros.RationalSimplex

/-!
# Attained posterior means over a closed rational family of priors

Likelihoods and signed readouts are supplied as rational tables with a
positive common denominator for each table. This represents every finite
rational table. A declared finite interval enclosing the readouts lets
the existing unit-interval fractional solver handle a signed mean.

The original prior simplex is kept in the linear program. An affine
change of the objective and a positive common scaling of the unknowns
clear all rational coefficients. Supported evidence is decided by
separate exact feasibility of the normalized rows.
-/

namespace Thesis.Causality.CataloguePosteriorBounds

open Probability Probability.Distros.RationalLinear
open Probability.Distros.RationalLinear.Conditional
open Probability.SignedRatio

/-- All rows apply to the prior itself. Equalities such as symmetry or
fixed moments use two opposite inequalities. The likelihood table has
entries `evidenceCount / evidenceDen` and the readout table has entries
`score / scoreDen`. The latter may be negative. -/
structure Problem (models : Nat) where
  constraints : List (Inequality models)
  evidenceCount : Fin models → Nat
  evidenceDen : Nat
  evidenceDen_pos : 0 < evidenceDen
  evidenceBound : ∀ i, evidenceCount i ≤ evidenceDen
  score : Fin models → Int
  scoreDen : Nat
  scoreDen_pos : 0 < scoreDen
  scoreMin : Int
  scoreSpan : Nat
  scoreSpan_pos : 0 < scoreSpan
  scoreLower : ∀ i, scoreMin ≤ score i
  scoreUpper : ∀ i, score i ≤ scoreMin + (scoreSpan : Int)

namespace Problem

variable {models : Nat} (P : Problem models)

def rows : List (Inequality models) := simplexRows models ++ P.constraints

abbrev Prior := {p : Fin models → SignedRatio // Satisfies P.rows p}

def likelihood (i : Fin models) : QProb := ⟨P.evidenceCount i, P.evidenceDen, P.evidenceDen_pos⟩

def readout (i : Fin models) : SignedRatio := ⟨P.score i, P.scoreDen, P.scoreDen_pos⟩

private def tableAtoms (models : Nat) : List (Fin models × Nat) :=
  (List.finRange models).map (fun i => (i, 1))

private theorem tableAtom_mem (i : Fin models) : (i, 1) ∈ tableAtoms models :=
  List.mem_map_of_mem (List.mem_finRange i)

private theorem le_sum_of_member {value : Nat} {entries : List Nat} (member : value ∈ entries) :
    value ≤ entries.sum := by
  induction entries with
  | nil => cases member
  | cons first rest ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

open Probability.Distros in
/-- Compile arbitrary rational likelihood and signed-readout tables to the
integer-backed presentation. No choice of a bounding interval is required
from the caller. A span of at least one also covers constant readouts. -/
def ofTables (constraints : List (Inequality models)) (likelihood : Fin models → QProb)
    (bounded : ∀ i, QProb.LE (likelihood i) QProb.one) (readout : Fin models → SignedRatio) : Problem models := by
  let atoms := tableAtoms models
  let evidenceDen := observableDenominator atoms likelihood
  let evidenceCount := fun i => (likelihood i).num * (evidenceDen / (likelihood i).den)
  let scoreDen := ratioObservableDenominator atoms readout
  let score := ratioObservableNumerator scoreDen readout
  let radius := ((List.finRange models).map (fun i => (score i).natAbs)).sum
  have within (i : Fin models) : ((score i).natAbs : Int) ≤ (radius : Int) :=
    Int.ofNat_le.mpr (le_sum_of_member (List.mem_map_of_mem (List.mem_finRange i)))
  refine ⟨constraints, evidenceCount, evidenceDen, observableDenominator_pos _ _, ?_,
    score, scoreDen, ratioObservableDenominator_pos _ _, -(radius : Int),
    2 * radius + 1, by omega, ?_, ?_⟩
  · intro i
    have divides : (likelihood i).den ∣ evidenceDen :=
      observableDenominator_dvd atoms likelihood (i, 1) (tableAtom_mem i)
    have numeratorBound : (likelihood i).num ≤ (likelihood i).den := by
      simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using bounded i
    exact Nat.le_trans (Nat.mul_le_mul_right _ numeratorBound) (by
      rw [Nat.mul_comm, Nat.div_mul_cancel divides]
      exact Nat.le_refl _)
  · intro i
    have lower := Int.le_trans (Int.le_natAbs (a := -(score i))) (by simpa only [Int.natAbs_neg] using within i)
    omega
  · intro i
    have upper := Int.le_trans (Int.le_natAbs (a := score i)) (within i)
    omega

open Probability.Distros in
theorem ofTables_likelihood (constraints : List (Inequality models)) (likelihood : Fin models → QProb)
    (bounded : ∀ i, QProb.LE (likelihood i) QProb.one) (readout : Fin models → SignedRatio) (i : Fin models) :
    QProb.Equiv ((ofTables constraints likelihood bounded readout).likelihood i) (likelihood i) := by
  let denominator := observableDenominator (tableAtoms models) likelihood
  have divides := observableDenominator_dvd (tableAtoms models) likelihood (i, 1) (tableAtom_mem i)
  change (likelihood i).num * (denominator / (likelihood i).den) * (likelihood i).den =
    (likelihood i).num * denominator
  rw [Nat.mul_assoc, Nat.div_mul_cancel divides]

open Probability.Distros in
theorem ofTables_readout (constraints : List (Inequality models)) (likelihood : Fin models → QProb)
    (bounded : ∀ i, QProb.LE (likelihood i) QProb.one) (readout : Fin models → SignedRatio) (i : Fin models) :
    Equiv ((ofTables constraints likelihood bounded readout).readout i) (readout i) :=
  equiv_symm (ratioObservable_cleared (tableAtoms models) readout (i, 1) (tableAtom_mem i))

private def scale : Nat := P.evidenceDen * P.scoreSpan

private theorem scale_pos : 0 < P.scale := Nat.mul_pos P.evidenceDen_pos P.scoreSpan_pos

private def scaledRows : List (Inequality models) :=
  P.rows.map fun row => ⟨fun i => (P.scale : Int) * row.coefficients i, row.bound⟩

private def inflate (x : Fin models → SignedRatio) (i : Fin models) := scaleInt (P.scale : Int) (x i)

private def deflate (p : Fin models → SignedRatio) (i : Fin models) := divideNat (p i) P.scale P.scale_pos

private theorem inflate_deflate (p : Fin models → SignedRatio) (i : Fin models) :
    Equiv (P.inflate (P.deflate p) i) (p i) :=
  scaleInt_divideNat (p i) P.scale P.scale_pos

private theorem deflate_inflate (x : Fin models → SignedRatio) (i : Fin models) :
    Equiv (P.deflate (P.inflate x) i) (x i) := by
  simp only [deflate, inflate, Equiv, divideNat, scaleInt, mul, Nat.one_mul, Int.natCast_mul]
  ac_rfl

private theorem dot_scaled (c : Fin models → Int) (x : Fin models → SignedRatio) :
    Equiv (dot models (fun i => (P.scale : Int) * c i) x) (dot models c (P.inflate x)) :=
  equiv_trans (dot_scale_coefficients models (P.scale : Int) c x)
    (equiv_symm (dot_mul_values models c x ⟨P.scale, 1, Nat.zero_lt_one⟩))

private theorem scaledRows_iff (x : Fin models → SignedRatio) :
    Satisfies P.scaledRows x ↔ Satisfies P.rows (P.inflate x) := by
  constructor
  · intro valid row member
    exact (le_congr (P.dot_scaled row.coefficients x) (equiv_refl _)).mp (valid _ (List.mem_map_of_mem member))
  · intro valid row member
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    exact (le_congr (P.dot_scaled original.coefficients x) (equiv_refl _)).mpr (valid original listed)

private theorem deflated_valid (p : P.Prior) : Satisfies P.scaledRows (P.deflate p.val) :=
  (P.scaledRows_iff _).mpr (fun row member =>
    (le_congr (dot_congr models row.coefficients _ _ (P.inflate_deflate p.val)) (equiv_refl _)).mpr
      (p.property row member))

private theorem dot_coeff_mono (n : Nat) (left right : Fin n → Int) (x : Fin n → SignedRatio)
    (nonnegative : ∀ i, Nonnegative (x i)) (order : ∀ i, left i ≤ right i) :
    LE (dot n left x) (dot n right x) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
      apply add_le_add
      · rw [le_iff_cross]
        simp only [scaleInt, mul, Nat.one_mul]
        change left (Fin.last n) * (x (Fin.last n)).num * ((x (Fin.last n)).den : Int) ≤
          right (Fin.last n) * (x (Fin.last n)).num * ((x (Fin.last n)).den : Int)
        exact Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_right (order _) (nonnegative _)) (Int.natCast_nonneg _)
      · exact ih (fun i => left i.castSucc) (fun i => right i.castSucc) (fun i => x i.castSucc)
          (fun i => nonnegative i.castSucc) (fun i => order i.castSucc)

private def denominator (i : Fin models) : Int := (P.evidenceCount i : Int) * (P.scoreSpan : Int)

private def numerator (i : Fin models) : Int := (P.evidenceCount i : Int) * (P.score i - P.scoreMin)

private theorem denominator_le_scale (i : Fin models) : P.denominator i ≤ (P.scale : Int) := by
  rw [scale, Int.natCast_mul]
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (P.evidenceBound i)) (Int.natCast_nonneg _)

private theorem numerator_nonnegative (i : Fin models) : 0 ≤ P.numerator i :=
  Int.mul_nonneg (Int.natCast_nonneg _) (Int.sub_nonneg.mpr (P.scoreLower i))

private theorem numerator_le_denominator (i : Fin models) : P.numerator i ≤ P.denominator i :=
  Int.mul_le_mul_of_nonneg_left (by have h := P.scoreUpper i; omega) (Int.natCast_nonneg _)

private theorem scaled_nonnegative (x : Fin models → SignedRatio) (valid : Satisfies P.scaledRows x) :
    ∀ i, Nonnegative (x i) := by
  have simplex := (satisfies_simplex_iff _ (P.inflate x)).mp
    (fun row member => (P.scaledRows_iff x).mp valid row (List.mem_append_left _ member))
  intro i
  have nonneg := simplex.1 i
  change 0 ≤ (P.scale : Int) * (x i).num at nonneg
  exact Int.nonneg_of_mul_nonneg_right nonneg (by have h := P.scale_pos; omega)

private theorem evidence_bounded (x : Fin models → SignedRatio) (valid : Satisfies P.scaledRows x) :
    LE (dot models P.denominator x) one := by
  have simplex := (satisfies_simplex_iff _ (P.inflate x)).mp
    (fun row member => (P.scaledRows_iff x).mp valid row (List.mem_append_left _ member))
  have top : Equiv (dot models (fun _ => (P.scale : Int)) x) one :=
    equiv_trans (by simpa only [Int.mul_one] using P.dot_scaled (fun _ => 1) x) simplex.2
  exact (le_congr (equiv_refl _) top).mp
    (dot_coeff_mono models _ _ x (P.scaled_nonnegative x valid) P.denominator_le_scale)

/-- Evidence in the stated prior. The unit span cancels the scale of
the encoded masses, leaving the declared likelihood. -/
def evidence (p : P.Prior) : SignedRatio := dot models P.denominator (P.deflate p.val)

private theorem clear_weighted_dot (coefficients : Fin models → Int) (p : Fin models → SignedRatio) :
    Equiv (scaleInt (P.scoreSpan : Int) (dot models coefficients (P.deflate p)))
      (divideNat (dot models coefficients p) P.evidenceDen P.evidenceDen_pos) := by
  let factor : SignedRatio := ⟨1, P.scale, P.scale_pos⟩
  have asProduct (i : Fin models) : Equiv (P.deflate p i) (mul factor (p i)) := by
    simp only [deflate, factor, Equiv, divideNat, mul, Int.one_mul, Int.natCast_mul]
    ac_rfl
  have factored := equiv_trans (dot_congr models coefficients _ _ asProduct)
    (dot_mul_values models coefficients p factor)
  refine equiv_trans (scaleInt_congr _ factored) ?_
  simp only [Equiv, scaleInt, mul, factor, scale, divideNat, Int.one_mul, Nat.one_mul, Int.natCast_mul]
  ac_rfl

/-- The probability of the evidence is the original likelihood table
integrated against the original prior coordinates. -/
theorem evidence_formula (p : P.Prior) :
    Equiv (P.evidence p) (divideNat (dot models (fun i => (P.evidenceCount i : Int)) p.val)
      P.evidenceDen P.evidenceDen_pos) := by
  refine equiv_trans ?_ (P.clear_weighted_dot (fun i => (P.evidenceCount i : Int)) p.val)
  have coefficients : P.denominator = fun i => (P.scoreSpan : Int) * (P.evidenceCount i : Int) :=
    funext (fun i => Int.mul_comm _ _)
  unfold evidence
  rw [coefficients]
  exact dot_scale_coefficients models (P.scoreSpan : Int) (fun i => (P.evidenceCount i : Int)) (P.deflate p.val)

private def supportedOfPrior (p : P.Prior) (live : 0 < (P.evidence p).num) :
    SupportedAssignment P.scaledRows P.denominator :=
  ⟨P.deflate p.val, P.deflated_valid p, live, P.evidence_bounded _ (P.deflated_valid p)⟩

private def unitValue (source : SupportedAssignment P.scaledRows P.denominator) :
    UnitValueAssignment P.scaledRows P.denominator P.numerator := by
  let factor := positiveInverse source.evidence source.positive
  have nonnegative : Nonnegative factor := Int.natCast_nonneg _
  have masses := P.scaled_nonnegative source.values source.feasible
  have lower := dot_coeff_mono models (fun _ => 0) P.numerator source.values masses P.numerator_nonnegative
  have upper := dot_coeff_mono models P.numerator P.denominator source.values masses P.numerator_le_denominator
  refine ⟨source, ?_, ?_⟩
  · have compared := mul_le_mul_nonnegative nonnegative
      ((le_congr (dot_zero models source.values) (equiv_refl _)).mp lower)
    exact (le_congr (mul_zero _) (equiv_refl _)).mp compared
  · have compared := mul_le_mul_nonnegative nonnegative upper
    exact (le_congr (equiv_refl _) (equiv_trans (mul_comm _ _)
      (mul_positiveInverse source.evidence source.positive))).mp compared

/-- Transform the normalized fraction back to the signed score units. -/
def decodeReadout (fraction : SignedRatio) : SignedRatio :=
  divideNat (add ⟨P.scoreMin, 1, Nat.zero_lt_one⟩ (scaleInt (P.scoreSpan : Int) fraction))
    P.scoreDen P.scoreDen_pos

private theorem decodeReadout_mono (x y : SignedRatio) (compared : LE x y) :
    LE (P.decodeReadout x) (P.decodeReadout y) := by
  have scale := (scaleInt_le_iff (P.scoreSpan : Int) (by have h := P.scoreSpan_pos; omega) x y).mpr compared
  have shifted := add_le_add (le_refl ⟨P.scoreMin, 1, Nat.zero_lt_one⟩) scale
  rw [le_iff_cross] at shifted ⊢
  simp only [decodeReadout, divideNat, Int.natCast_mul]
  simpa only [← Int.mul_assoc] using Int.mul_le_mul_of_nonneg_right shifted (Int.natCast_nonneg P.scoreDen)

/-- Posterior mean on the original supported prior. The shift and
normalization are undone before reporting a value. -/
def value (p : P.Prior) (live : 0 < (P.evidence p).num) : SignedRatio :=
  P.decodeReadout ((P.supportedOfPrior p live).conditionalValue P.numerator)

def jointScore (p : P.Prior) : SignedRatio :=
  divideNat (dot models (fun i => (P.evidenceCount i : Int) * P.score i) p.val)
    P.evidenceDen P.evidenceDen_pos

private theorem restore_joint (p : P.Prior) :
    Equiv (add (scaleInt P.scoreMin (P.evidence p))
      (scaleInt (P.scoreSpan : Int) (dot models P.numerator (P.deflate p.val)))) (P.jointScore p) := by
  let x := P.deflate p.val
  let weights := fun i => (P.evidenceCount i : Int) * P.score i
  have coefficients : (fun i => P.scoreMin * P.denominator i + (P.scoreSpan : Int) * P.numerator i) =
      fun i => (P.scoreSpan : Int) * weights i := by
    funext i
    unfold denominator numerator weights
    calc
      _ = ((P.scoreSpan : Int) * (P.evidenceCount i : Int)) * P.scoreMin +
          ((P.scoreSpan : Int) * (P.evidenceCount i : Int)) * (P.score i - P.scoreMin) := by ac_rfl
      _ = ((P.scoreSpan : Int) * (P.evidenceCount i : Int)) * (P.scoreMin + (P.score i - P.scoreMin)) :=
        (Int.mul_add _ _ _).symm
      _ = ((P.scoreSpan : Int) * (P.evidenceCount i : Int)) * P.score i := by
        congr 1
        omega
      _ = _ := by ac_rfl
  have combined := equiv_trans (dot_add_coefficients models
      (fun i => P.scoreMin * P.denominator i) (fun i => (P.scoreSpan : Int) * P.numerator i) x)
    (add_congr (dot_scale_coefficients models P.scoreMin P.denominator x)
      (dot_scale_coefficients models (P.scoreSpan : Int) P.numerator x))
  rw [coefficients] at combined
  exact equiv_trans (equiv_symm combined)
    (equiv_trans (dot_scale_coefficients models (P.scoreSpan : Int) weights x)
      (P.clear_weighted_dot weights p.val))

/-- The reported signed value is the evidence-weighted readout sum
divided by the evidence probability. The score denominator converts
the stored integer numerators into the original readout units. -/
theorem value_formula (p : P.Prior) (live : 0 < (P.evidence p).num) :
    Equiv (P.value p live) (divideNat (mul (positiveInverse (P.evidence p) live) (P.jointScore p))
      P.scoreDen P.scoreDen_pos) := by
  let e := P.evidence p
  let inverse := positiveInverse e live
  let low : SignedRatio := ⟨P.scoreMin, 1, Nat.zero_lt_one⟩
  let n := dot models P.numerator (P.deflate p.val)
  have constant : Equiv low (mul inverse (scaleInt P.scoreMin e)) := by
    apply equiv_symm
    refine equiv_trans (show Equiv (mul inverse (scaleInt P.scoreMin e)) (mul low (mul e inverse)) from ?_) ?_
    · simp only [scaleInt, low, Equiv, mul, Nat.one_mul, Int.natCast_mul]
      ac_rfl
    · exact equiv_trans (mul_congr (equiv_refl _) (mul_positiveInverse e live)) (mul_one _)
  have shifted : Equiv (scaleInt (P.scoreSpan : Int) (mul inverse n))
      (mul inverse (scaleInt (P.scoreSpan : Int) n)) := by
    simp only [scaleInt, Equiv, mul, Nat.one_mul, Int.natCast_mul]
    ac_rfl
  apply divideNat_congr
  exact equiv_trans (add_congr constant shifted)
    (equiv_trans (equiv_symm (mul_add _ _ _)) (mul_congr (equiv_refl _) (P.restore_joint p)))

private def priorOfSupported (source : SupportedAssignment P.scaledRows P.denominator) : P.Prior :=
  ⟨P.inflate source.values, (P.scaledRows_iff _).mp source.feasible⟩

private theorem priorOfSupported_live (source : SupportedAssignment P.scaledRows P.denominator) :
    0 < (P.evidence (P.priorOfSupported source)).num := by
  have equal := dot_congr models P.denominator _ source.values (P.deflate_inflate source.values)
  exact (num_pos_iff_of_equiv equal).mpr source.positive

private theorem priorOfSupported_value (source : SupportedAssignment P.scaledRows P.denominator) :
    Equiv (P.value (P.priorOfSupported source) (P.priorOfSupported_live source))
      (P.decodeReadout (source.conditionalValue P.numerator)) := by
  have fraction := (P.supportedOfPrior (P.priorOfSupported source) (P.priorOfSupported_live source)).conditionalValue_congr
    P.numerator source.evidence (dot models P.numerator source.values) source.positive
    (dot_congr models P.denominator _ _ (P.deflate_inflate source.values))
    (dot_congr models P.numerator _ _ (P.deflate_inflate source.values))
  exact divideNat_congr (add_congr (equiv_refl _) (scaleInt_congr _ fraction)) _ _

structure SupportedPrior where
  prior : P.Prior
  live : 0 < (P.evidence prior).num

def SupportedPrior.mean (point : P.SupportedPrior) : SignedRatio := P.value point.prior point.live

structure SharpRange where
  lower : P.SupportedPrior
  upper : P.SupportedPrior
  bounds : ∀ point : P.SupportedPrior,
    LE (SupportedPrior.mean P lower) (SupportedPrior.mean P point) ∧
      LE (SupportedPrior.mean P point) (SupportedPrior.mean P upper)

/-- All supported priors give the same answer exactly when the two
witnessed endpoints agree. An unsupported catalogue is reported separately. -/
theorem SharpRange.identified_iff (range : P.SharpRange) :
    Equiv (SupportedPrior.mean P range.lower) (SupportedPrior.mean P range.upper) ↔
      ∀ left right : P.SupportedPrior, Equiv (SupportedPrior.mean P left) (SupportedPrior.mean P right) := by
  constructor
  · intro equal left right
    have common (point : P.SupportedPrior) : Equiv (SupportedPrior.mean P point) (SupportedPrior.mean P range.lower) :=
      equiv_of_le_of_le ((le_congr (equiv_refl _) (equiv_symm equal)).mp (range.bounds point).2)
        (range.bounds point).1
    exact equiv_trans (common left) (equiv_symm (common right))
  · intro identifies
    exact identifies range.lower range.upper

private def attainedRange (reference : SupportedAssignment P.scaledRows P.denominator) : P.SharpRange := by
  let range := fractionalRange (P.unitValue reference)
  let low := range.lower.source
  let high := range.upper.source
  refine ⟨⟨P.priorOfSupported low, P.priorOfSupported_live low⟩,
    ⟨P.priorOfSupported high, P.priorOfSupported_live high⟩, ?_⟩
  intro point
  have compared := range.bounds (P.unitValue (P.supportedOfPrior point.prior point.live))
  exact ⟨(le_congr (P.priorOfSupported_value low) (equiv_refl _)).mpr (P.decodeReadout_mono _ _ compared.1),
    (le_congr (equiv_refl _) (P.priorOfSupported_value high)).mpr (P.decodeReadout_mono _ _ compared.2)⟩

inductive Result where
  | incompatible (refute : P.Prior → False)
  | unsupported (witness : P.Prior) (excludes : P.SupportedPrior → False)
  | bounded (range : P.SharpRange)

inductive Verdict where
  | incompatible
  | unsupported
  | identified
  | variableAnswer
  deriving DecidableEq

def Result.verdict : P.Result → Verdict
  | .incompatible _ => .incompatible
  | .unsupported .. => .unsupported
  | .bounded range =>
      if Equiv (SupportedPrior.mean P range.lower) (SupportedPrior.mean P range.upper)
      then .identified else .variableAnswer

def solve : P.Result :=
  match solvePruned models P.rows with
  | .infeasible no =>
      .incompatible (fun p => no.not_exists ⟨p.val, p.property⟩)
  | .feasible values valid =>
      match solvePruned (models + 1) (normalizedRows P.scaledRows P.denominator) with
      | .infeasible no =>
          .unsupported ⟨values, valid⟩ (fun point => by
            let normalized := (P.supportedOfPrior point.prior point.live).normalize
            exact no.not_exists ⟨normalized.values, normalized.feasible⟩)
      | .feasible scaled fits =>
          let witness : NormalizedAssignment P.scaledRows P.denominator := ⟨scaled, fits⟩
          .bounded (P.attainedRange witness.toSupported)

end Problem

end Thesis.Causality.CataloguePosteriorBounds
