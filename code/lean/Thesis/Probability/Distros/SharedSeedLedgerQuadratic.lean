import Thesis.Probability.Distros.SharedSeedModalQuadratic
import Thesis.Probability.ConstructiveRealEntropyTaylorMoments
import Thesis.Probability.Distros.RationalCovarianceAlgebra

/-!
The uniform modal distribution is normalizedRatio primarily by rejection.
Replacing the actual modal law by its accepted-cell baseline plus
the rejection ledger changes each cell by at most the accepted
transfer budget. The perturbation of a square then costs at most
this budget times the first-order displacement.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance ledgerQuadraticWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def scaled (size : Nat) (p : QProb) : QProb := QProb.mul (QProb.ofNat size) p

/-- Exact signed ratio for the normalized cell deviation `N p - 1`. -/
def normalizedRatio (size : Nat) (p : QProb) : SignedRatio :=
  SignedRatio.sub (scaled size p).toSignedRatio SignedRatio.one

private def squareTerm (t : SignedRatio) : ConstructiveReal :=
  mul (mul (ofSignedRatio t) (ofSignedRatio t)) (ofSignedRatio ⟨1,2,by decide⟩)

private theorem qreal_le {a b : QProb} (ordered : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_mul (a b : QProb) : Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- The signed-ratio and constructive-real normalized deviations agree. -/
theorem normalizedRatio_real (N : Nat) (p : QProb) :
    Equiv (ofSignedRatio (normalizedRatio N p)) (EntropyTaylor.normalizedDeviation N p) :=
  equiv_trans (equiv_symm (ofSignedRatio_sub _ _))
    (equiv_trans (add_congr (equiv_symm (qreal_mul (QProb.ofNat N) p)) (equiv_refl _))
      (equiv_symm (EntropyTaylor.normalizedDeviation_formula N p)))

private theorem rational_difference_bound {p q error : QProb}
    (upper : QProb.LE p (QProb.add q error)) (lower : QProb.LE q (QProb.add p error)) :
    QProb.LE (SignedRatio.sub p.toSignedRatio q.toSignedRatio).magnitude error := by
  apply (SignedRatio.magnitude_sub_le_iff _ _ _).mpr
  rw [← QProb.toSignedRatio_add, ← QProb.toSignedRatio_add]
  exact ⟨(SignedRatio.toSignedRatio_le_iff _ _).mpr upper,
    (SignedRatio.toSignedRatio_le_iff _ _).mpr lower⟩

private theorem displaced_pair (N : Nat) (p q : QProb) :
    SignedRatio.Equiv (SignedRatio.sub (normalizedRatio N p) (normalizedRatio N q))
      (SignedRatio.sub (scaled N p).toSignedRatio (scaled N q).toSignedRatio) := by
  apply SignedRatio.equiv_trans (SignedRatio.sub_add_sub _ _ _ _)
  exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _)
    ((SignedRatio.sub_equiv_zero_iff _ _).mpr (SignedRatio.equiv_refl _))) (SignedRatio.add_zero _)

private theorem displaced_close (N : Nat) {p q error : QProb}
    (upper : QProb.LE p (QProb.add q error)) (lower : QProb.LE q (QProb.add p error)) :
    QProb.LE (SignedRatio.sub (normalizedRatio N p) (normalizedRatio N q)).magnitude (scaled N error) := by
  have scaled_le {a b : QProb} (h : QProb.LE a (QProb.add b error)) :
      QProb.LE (scaled N a) (QProb.add (scaled N b) (scaled N error)) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
      (QProb.mul_le_mul (QProb.le_refl (QProb.ofNat N)) h)
  exact QProb.le_congr (QProb.equiv_symm (SignedRatio.magnitude_congr (displaced_pair N p q)))
    (QProb.equiv_refl _) (rational_difference_bound (scaled_le upper) (scaled_le lower))

/-- A two-sided probability error bounds the signed normalized deviation. -/
theorem normalizedRatio_from_uniform (N : Nat) (positive : 0 < N) {p error : QProb}
    (upper : QProb.LE p (QProb.add ⟨1,N,positive⟩ error))
    (lower : QProb.LE ⟨1,N,positive⟩ (QProb.add p error)) :
    QProb.LE (normalizedRatio N p).magnitude (scaled N error) := by
  let base : QProb := ⟨1,N,positive⟩
  have unit : QProb.Equiv (scaled N base) QProb.one := by
    simp [scaled, QProb.Equiv, QProb.mul, QProb.ofNat, QProb.one, base]
  have rewrite : SignedRatio.Equiv (SignedRatio.sub (normalizedRatio N p) (normalizedRatio N base)) (normalizedRatio N p) :=
    SignedRatio.equiv_trans (displaced_pair N p base)
      (SignedRatio.add_congr (SignedRatio.equiv_refl _) (SignedRatio.neg_congr (QProb.toSignedRatio_congr unit)))
  exact QProb.le_congr (SignedRatio.magnitude_congr rewrite) (QProb.equiv_refl _)
    (displaced_close N upper lower)

private theorem rejection_budget (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.LE (code.rejectionAt model word) (code.rejection model) :=
  QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
    (QProb.le_listSum_of_mem _ (List.mem_map_of_mem listed))

/-- The uniform accepted baseline, summed over all cells, complements rejection. -/
theorem baseline_complement :
    QProb.Equiv (QProb.add (scaled code.grid.cells.length (code.baseline model)) (code.rejection model))
      QProb.one := by
  let acceptance := model.proposal.probVal code.accept
  have base : QProb.Equiv (scaled code.grid.cells.length (code.baseline model)) acceptance := by
    simp only [scaled, QProb.Equiv, QProb.mul, QProb.ofNat, baseline, acceptance, Nat.one_mul]
    ac_rfl
  exact QProb.equiv_trans (QProb.add_congr base (QProb.equiv_refl _))
    ((⟨model.proposal⟩ : Distro (Word n)).probVal_complement_balance code.accept)

private def accounted (word : Word n) : QProb :=
  QProb.add (code.baseline model) (code.rejectionAt model word)

private theorem accounted_displaced (word : Word n) :
    SignedRatio.Equiv (normalizedRatio code.grid.cells.length (code.accounted model word))
      (SignedRatio.sub (scaled code.grid.cells.length (code.rejectionAt model word)).toSignedRatio
        (code.rejection model).toSignedRatio) := by
  let base := (scaled code.grid.cells.length (code.baseline model)).toSignedRatio
  let reject := (code.rejection model).toSignedRatio
  let cell := (scaled code.grid.cells.length (code.rejectionAt model word)).toSignedRatio
  have unit := QProb.toSignedRatio_congr (code.baseline_complement model)
  rw [QProb.toSignedRatio_add] at unit
  have multiply := QProb.toSignedRatio_congr (QProb.mul_add_distrib (QProb.ofNat code.grid.cells.length)
    (code.baseline model) (code.rejectionAt model word))
  rw [QProb.toSignedRatio_add] at multiply
  have split : SignedRatio.Equiv (normalizedRatio code.grid.cells.length (code.accounted model word))
      (SignedRatio.sub (SignedRatio.add cell base) (SignedRatio.add reject base)) :=
    SignedRatio.add_congr (SignedRatio.equiv_trans multiply (SignedRatio.add_comm _ _))
      (SignedRatio.neg_congr (SignedRatio.equiv_trans (SignedRatio.equiv_symm unit) (SignedRatio.add_comm _ _)))
  exact SignedRatio.equiv_trans split (SignedRatio.equiv_trans (SignedRatio.sub_add_sub _ _ _ _)
    (SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _)
      ((SignedRatio.sub_equiv_zero_iff _ _).mpr (SignedRatio.equiv_refl _))) (SignedRatio.add_zero _)))

private theorem accounted_bound (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.LE (normalizedRatio code.grid.cells.length (code.accounted model word)).magnitude
      (scaled code.grid.cells.length (code.rejection model)) := by
  let d := code.rejection model
  let size := code.grid.cells.length
  have small : QProb.LE (scaled size (code.rejectionAt model word)) (scaled size d) :=
    QProb.mul_le_mul (QProb.le_refl _) (code.rejection_budget model word listed)
  have sizeLe : QProb.LE d (scaled size d) := by
    have order : QProb.LE QProb.one (QProb.ofNat size) := by
      change 1 * 1 ≤ size * 1
      simpa only [Nat.mul_one] using code.positive
    exact QProb.le_congr (QProb.one_mul _) (QProb.equiv_refl _)
      (QProb.mul_le_mul order (QProb.le_refl d))
  apply QProb.le_congr (QProb.equiv_symm (SignedRatio.magnitude_congr (code.accounted_displaced model word)))
    (QProb.equiv_refl _)
  exact rational_difference_bound (QProb.le_trans small (QProb.le_add_right _ _))
    (QProb.le_trans sizeLe (QProb.le_add_right _ _))

/-- The modal quadratic equals the corresponding rejection second
moment, up to a perturbation bounded by the accepted transfer mass
times a first-order displacement. A precise second moment is retained
for the subsequent concentration argument. -/
theorem modalQuadratic_rejection_bound {threshold : QProb} (fit : code.Feasible model threshold) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let mass := fun word => qreal (code.rejectionAt model word)
    let half := ofSignedRatio ⟨1,2,by decide⟩
    let leading := sub (mul (mul (qreal (QProb.ofNat N)) half) (listSum (code.grid.cells.map
        (fun word => mul (mass word) (mass word))))) (mul (mul (qreal d) (qreal d)) half)
    let perturbation := mul (qreal (QProb.mul (scaled N (code.transfer model))
      (QProb.add (scaled N (QProb.scale (n+2) d)) (scaled N d)))) half
    LE (EntropyTaylor.uniformQuadratic code.grid code.positive (model.seed.map (code.modal model)))
      (add leading perturbation) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let modal := fun word => normalizedRatio N (code.modalMass model word)
  let nominal := fun word => normalizedRatio N (code.accounted model word)
  let actualSize := scaled N (QProb.scale (n+2) d)
  let nominalSize := scaled N d
  let error := scaled N (code.transfer model)
  have close (word : Word n) (listed : word ∈ code.grid.cells) :
      QProb.LE (SignedRatio.sub (modal word) (nominal word)).magnitude error := by
    have bounds := code.modal_cell_bounds model fit word listed
    exact displaced_close N bounds.1 bounds.2
  have actualBounds (word : Word n) (listed : word ∈ code.grid.cells) :
      QProb.LE (modal word).magnitude actualSize := by
    have bounds := code.modal_pmf_error model fit word listed
    exact normalizedRatio_from_uniform N code.positive bounds.1 bounds.2
  have compared := EntropyTaylor.average_quadratic_le_of_perturbation code.grid.cells code.positive
    modal nominal actualSize nominalSize error actualBounds (code.accounted_bound model) close
  let inverse := ofSignedRatio ⟨1,N,code.positive⟩
  have agrees : Equiv (EntropyTaylor.average code.grid.cells code.positive (fun word => squareTerm (modal word)))
      (EntropyTaylor.uniformQuadratic code.grid code.positive (model.seed.map (code.modal model))) := by
    apply mul_congr (equiv_refl inverse)
    apply listSum_map_congr
    intro word _
    have same := normalizedRatio_real N (code.modalMass model word)
    exact mul_congr (mul_congr same same) (equiv_refl _)
  have nominalValue (word : Word n) : Equiv (ofSignedRatio (nominal word))
      (sub (mul (qreal (QProb.ofNat N)) (qreal (code.rejectionAt model word))) (qreal d)) :=
    equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr (code.accounted_displaced model word))
      (equiv_trans (equiv_symm (ofSignedRatio_sub _ _))
        (add_congr (equiv_symm (qreal_mul (QProb.ofNat N) (code.rejectionAt model word))) (equiv_refl _)))
  have accountedTerms := mul_congr (equiv_refl inverse) (listSum_map_congr code.grid.cells
    (fun word => squareTerm (nominal word)) _ (fun word _ =>
      mul_congr (mul_congr (nominalValue word) (nominalValue word)) (equiv_refl (ofSignedRatio ⟨1,2,by decide⟩))))
  have accountedSum := EntropyTaylor.rejection_quadratic_identity code.grid.cells code.positive
    (code.rejectionAt model) d (code.rejectionAt_sum model)
  exact (le_congr agrees (add_congr (equiv_trans accountedTerms accountedSum) (equiv_refl _))).mp compared

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
