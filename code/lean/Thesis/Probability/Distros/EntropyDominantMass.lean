import Thesis.Probability.ConstructiveRealDifferenceLimits
import Thesis.Probability.ConstructiveRealEntropyVectorConcavity
import Thesis.Probability.ConstructiveRealUniformLogarithm
import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.ExactLogInterpretation

/-!
A finite rational unit mass `p` has surprisal at least `1 - p` bits.
Use the constructive logarithm increment on `[p, 1]`, where its slope
in bits is at least one, and reflect this order into the exact
logarithmic representation. Zero masses never take this logarithm.
-/

namespace Thesis.Probability.ExactLog

/-- The probability missing from a positive unit mass is a lower bound
on its surprisal. This particular bound is in bits. -/
theorem missing_mass_le_surprisal (mass : PositiveRatio) (bounded : QProb.LE mass.toQProb QProb.one) :
    LE (ofSignedRatio (SignedRatio.sub SignedRatio.one mass.toSignedRatio)) (log mass.inv) := by
  let x := ConstructiveReal.ofSignedRatio mass.toSignedRatio
  have unit : ConstructiveReal.LE x ConstructiveReal.one :=
    (ConstructiveReal.ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr bounded)
  have estimate := ConstructiveReal.positiveLog2_increment_lower x ConstructiveReal.one mass
    (ConstructiveReal.le_refl _) unit unit (ConstructiveReal.le_refl _)
  have logarithm := ConstructiveReal.positiveLog2_ofPositiveRatio mass mass (ConstructiveReal.le_refl _)
  have atOne := ConstructiveReal.positiveLog2_one mass unit
  have left := ConstructiveReal.equiv_symm (ConstructiveReal.ofSignedRatio_sub SignedRatio.one mass.toSignedRatio)
  have right : ConstructiveReal.Equiv
      (ConstructiveReal.sub (ConstructiveReal.one.positiveLog2 mass unit)
        (x.positiveLog2 mass (ConstructiveReal.le_refl _))) (log mass.inv).interpret := by
    rw [log_inv]
    exact ConstructiveReal.equiv_trans
      (ConstructiveReal.add_congr atOne (ConstructiveReal.neg_congr logarithm))
      (ConstructiveReal.equiv_trans (ConstructiveReal.zero_add _) (ConstructiveReal.equiv_symm
        (interpret_neg _)))
  apply (interpret_le_iff _ _).mp
  exact (ConstructiveReal.le_congr (ConstructiveReal.equiv_trans left
    (ConstructiveReal.equiv_symm (interpret_ofSignedRatio _))) right).mp estimate

end Thesis.Probability.ExactLog


/-!
# Entropy inside a fibre controls its nondominant mass

When `m` is the mass of a finite group of seed labels and `c` is the
largest mass within it, its contribution to conditional entropy is at
least `m-c` in bits. The proof uses the surprisal bound with cap `c` and
then the finite logarithm increment on `[c/m,1]`. It never uses the number
of positive labels or a lower bound on their denominators. A null fibre
contributes zero and is treated before any division or logarithm.
-/

namespace Thesis.Probability

open Distros

theorem entropySum_cap (masses : List QProb) (cap : PositiveRatio)
    (bounded : ∀ p ∈ masses, QProb.LE p cap.toQProb) :
    ExactLog.LE (ExactLog.scaleRatio (QProb.listSum masses) (ExactLog.log cap.inv)) (entropySum masses) := by
  have pieces (p : QProb) (listed : p ∈ masses) :
      ExactLog.LE (ExactLog.scaleRatio p (ExactLog.log cap.inv)) (entropyTerm p) := by
    by_cases live : 0 < p.num
    · simp only [entropyTerm, live, ↓reduceDIte]
      apply ExactLog.scaleRatio_mono
      apply (ExactLog.log_le_log_iff _ _).mpr
      change cap.den * p.num ≤ p.den * cap.num
      simpa only [QProb.LE, PositiveRatio.toQProb, Nat.mul_comm] using bounded p listed
    · have zero := Nat.eq_zero_of_not_pos live
      rw [entropyTerm_zero_num _ zero]
      have same : QProb.Equiv p QProb.zero := by simp only [QProb.Equiv, zero, QProb.zero, Nat.zero_mul]
      exact ((ExactLog.equiv_iff_le _ _).mp (ExactLog.equiv_trans
        (ExactLog.scaleRatio_weight_congr same _) (ExactLog.scaleRatio_zero_weight _))).1
  have sum : ExactLog.LE (ExactLog.listSum (masses.map (fun p => ExactLog.scaleRatio p (ExactLog.log cap.inv))))
      (entropySum masses) := by
    induction masses with
    | nil => exact ExactLog.le_refl _
    | cons mass tail ih =>
      refine ExactLog.add_le_add (pieces mass (.head _)) (ih ?_ ?_)
      · exact fun p listed => bounded p (.tail _ listed)
      · exact fun p listed => pieces p (.tail _ listed)
  exact (ExactLog.le_congr (ExactLog.listSum_scaleRatio_weights masses (ExactLog.log cap.inv))
    (ExactLog.equiv_refl _)).mp sum

private theorem sum_zero_of_members_zero (masses : List QProb)
    (vanished : ∀ p ∈ masses, p.num = 0) : (QProb.listSum masses).num = 0 := by
  induction masses with
  | nil => rfl
  | cons p tail ih =>
    change p.num * (QProb.listSum tail).den + (QProb.listSum tail).num * p.den = 0
    rw [vanished p (.head _), ih (fun q listed => vanished q (.tail _ listed))]
    simp only [Nat.zero_mul, Nat.add_zero]

/-- The non-dominant mass in a finite group is bounded by the grouping
entropy contribution. `cap` may be any mass at least every cell and at
most the total, so the lemma does not prescribe a search or tie rule. -/
theorem entropy_grouping_ge_mass (masses : List QProb) (cap : QProb)
    (bounded : ∀ p ∈ masses, QProb.LE p cap) (cap_le_total : QProb.LE cap (QProb.listSum masses)) :
    let total := QProb.listSum masses
    ConstructiveReal.LE
      (ConstructiveReal.ofSignedRatio (SignedRatio.sub total.toSignedRatio cap.toSignedRatio))
      (ExactLog.sub (entropySum masses) (entropyTerm total)).interpret := by
  let total := QProb.listSum masses
  by_cases live : 0 < total.num
  · have capPos : 0 < cap.num := by
      apply Nat.pos_of_ne_zero
      intro capZero
      have allZero (p : QProb) (listed : p ∈ masses) : p.num = 0 := by
        have ordered := bounded p listed
        change p.num * cap.den ≤ cap.num * p.den at ordered
        rw [capZero, Nat.zero_mul] at ordered
        exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero ordered)).resolve_right (Nat.ne_of_gt cap.den_pos)
      exact (Nat.ne_of_gt live) (sum_zero_of_members_zero masses allZero)
    let M : PositiveRatio := ⟨total.num, total.den, live, total.den_pos⟩
    let C : PositiveRatio := ⟨cap.num, cap.den, capPos, cap.den_pos⟩
    let fraction := C.mul M.inv
    have unit : QProb.LE fraction.toQProb QProb.one := by
      change cap.num * total.den * 1 ≤ 1 * (cap.den * total.num)
      simpa only [QProb.LE, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using cap_le_total
    have scale := ExactLog.scaleRatio_mono (q := total) (ExactLog.missing_mass_le_surprisal fraction unit)
    have base := entropySum_cap masses C bounded
    have cancel := ExactLog.add_le_add base (ExactLog.le_refl (ExactLog.neg (entropyTerm total)))
    have totalTerm : entropyTerm total = ExactLog.scaleRatio total (ExactLog.log M.inv) := by
      simp only [entropyTerm, live, ↓reduceDIte]
      rfl
    have combine : ExactLog.Equiv
        (ExactLog.add (ExactLog.scaleRatio total (ExactLog.log C.inv)) (ExactLog.neg (entropyTerm total)))
        (ExactLog.scaleRatio total (ExactLog.log fraction.inv)) := by
      rw [totalTerm, ← ExactLog.scaleRatio_neg, ← ExactLog.log_inv, PositiveRatio.inv_inv]
      refine ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_value _ _ _)) ?_
      change ExactLog.Equiv (ExactLog.scaleRatio total (ExactLog.add (ExactLog.log C.inv) (ExactLog.log M)))
        (ExactLog.scaleRatio total (ExactLog.log (C.mul M.inv).inv))
      rw [ExactLog.log_mul, PositiveRatio.inv_mul, PositiveRatio.inv_inv]
      exact ExactLog.equiv_refl _
    have entropy := ExactLog.interpret_mono (ExactLog.le_trans scale
      ((ExactLog.le_congr combine (ExactLog.equiv_refl _)).mp cancel))
    have convert : ConstructiveReal.Equiv
        (ExactLog.scaleRatio total (ExactLog.ofSignedRatio (SignedRatio.sub SignedRatio.one fraction.toSignedRatio))).interpret
        (ConstructiveReal.ofSignedRatio (SignedRatio.sub total.toSignedRatio cap.toSignedRatio)) := by
      apply ConstructiveReal.equiv_trans (ExactLog.interpret_scaleRatio _ _)
      apply ConstructiveReal.equiv_trans
        (ConstructiveReal.scaleRatio_congr (ExactLog.interpret_ofSignedRatio _) total)
      refine ConstructiveReal.equiv_trans (ConstructiveReal.scaleRatio_mul _ _) ?_
      apply ConstructiveReal.equiv_trans (ConstructiveReal.ofSignedRatio_mul _ _)
      apply (ConstructiveReal.ofSignedRatio_equiv_iff _ _).mpr
      -- Denominators are retained. The next equality cancels the exact
      -- ratio `total * (cap / total)` by multiplying them out.
      simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.sub, SignedRatio.add,
        SignedRatio.neg, SignedRatio.one, fraction, M, C, PositiveRatio.toSignedRatio,
        PositiveRatio.toQProb, PositiveRatio.mul, PositiveRatio.inv, QProb.toSignedRatio,
        Int.natCast_mul, Int.natCast_one, Nat.one_mul, Int.one_mul,
        Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul]
      ac_rfl
    exact (ConstructiveReal.le_congr convert (ConstructiveReal.equiv_refl _)).mp entropy
  · have totalZero := Nat.eq_zero_of_not_pos live
    have capZero : cap.num = 0 := by
      change cap.num * total.den ≤ total.num * cap.den at cap_le_total
      rw [totalZero, Nat.zero_mul] at cap_le_total
      exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero cap_le_total)).resolve_right (Nat.ne_of_gt total.den_pos)
    have none : SignedRatio.Equiv (SignedRatio.sub total.toSignedRatio cap.toSignedRatio) SignedRatio.zero := by
      simp only [SignedRatio.Equiv, SignedRatio.sub, SignedRatio.add, SignedRatio.neg, SignedRatio.zero,
        QProb.toSignedRatio, totalZero, capZero, Int.natCast_zero, Int.neg_zero, Int.zero_mul, Int.add_zero]
    have h := ExactLog.interpret_mono ((ExactLog.zero_le_sub_iff _ _).mpr (entropySum_ge_term masses))
    exact (ConstructiveReal.le_congr (ConstructiveReal.equiv_trans (ExactLog.interpret_ofSignedRatio _)
      (ConstructiveReal.equiv_symm ((ConstructiveReal.ofSignedRatio_equiv_iff _ _).mpr none)))
      (ConstructiveReal.equiv_refl _)).mp h

/-- The sum of the mass outside the largest seed label of each fibre is
bounded by the conditional entropy of the readout map. The target grid
may retain null fibres. At an empty fibre the only permitted cap is zero. -/
theorem Distros.Distro.conditionalEntropyMap_ge_outside [DecidableEq A] [DecidableEq B]
    (seed : Distro A) (f : A → B) (source : EntropyGrid A) (target : EntropyGrid B)
    (cap : B → QProb)
    (bounded : ∀ value ∈ target.cells, ∀ label ∈ source.fiber f value, QProb.LE (seed.pmf label) (cap value))
    (cap_le_total : ∀ value ∈ target.cells,
      QProb.LE (cap value) (QProb.listSum ((source.fiber f value).map seed.pmf))) :
    let fibre := fun value => (source.fiber f value).map seed.pmf
    ConstructiveReal.LE
      (ConstructiveReal.listSum (target.cells.map (fun value => ConstructiveReal.ofSignedRatio
        (SignedRatio.sub (QProb.listSum (fibre value)).toSignedRatio (cap value).toSignedRatio))))
      (seed.conditionalEntropyMap f source target).interpret := by
  let fibre := fun value => (source.fiber f value).map seed.pmf
  let contribution := fun value => ExactLog.sub (entropySum (fibre value)) (entropyTerm (QProb.listSum (fibre value)))
  have rows := ConstructiveReal.listSum_map_mono target.cells
    (fun value => ConstructiveReal.ofSignedRatio
      (SignedRatio.sub (QProb.listSum (fibre value)).toSignedRatio (cap value).toSignedRatio))
    (fun value => (contribution value).interpret) (fun value listed =>
      entropy_grouping_ge_mass (fibre value) (cap value) (fun p occurs => by
        obtain ⟨label, member, rfl⟩ := List.mem_map.mp occurs
        exact bounded value listed label member) (cap_le_total value listed))
  have aggregate := ExactLog.interpret_listSum (target.cells.map contribution)
  rw [List.map_map] at aggregate
  exact (ConstructiveReal.le_congr (ConstructiveReal.equiv_refl _) (ConstructiveReal.equiv_symm aggregate)).mp rows

end Thesis.Probability