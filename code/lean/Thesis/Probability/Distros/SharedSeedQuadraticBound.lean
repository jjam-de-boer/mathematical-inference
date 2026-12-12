import Thesis.Probability.Distros.SharedSeedLedgerQuadratic
import Thesis.Probability.Distros.SharedSeedGeneralBound

/-!
# Sharp quadratic converse for any separated code

Once the rejected mass is partitioned by modal word, the leading
coefficient is the variance of that ledger after centering. Its largest
possible second moment puts the entire rejection budget in one cell.
Errors from accepted transfers and from the cubic Taylor terms enter
one order later. This converse holds for every finite rational seed
presentation and requires no minimizer.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance quadraticBoundWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def halfReal : ConstructiveReal := ofSignedRatio ⟨1,2,by decide⟩

private def cq (x : ConstructiveReal) := mul x (mul x x)

private def qwidth : Nat := code.grid.cells.length * (n+2)
private def qlocal : Nat := n*n*(4*code.grid.cells.length)
/-- Coefficient of the quadratic transfer bound, independent of the seed size. -/
def quadraticTransferConstant : Nat := 15 * code.qwidth * code.qwidth + code.qlocal

/-- An explicit rational constant (here integral) for the error in
the finite quadratic converse, in natural entropy units. -/
def quadraticErrorConstant : Nat :=
  code.grid.cells.length * (code.qwidth + code.grid.cells.length) * code.quadraticTransferConstant +
    10 * code.qwidth * code.qwidth * code.qwidth

/-- The quadratic coefficient in natural entropy units is `(N-1)/2`.
Multiplying bit entropy by `lnTwo` lets the statement use rational
coefficients and an explicit rational error constant. -/
def quadraticLeading (d : QProb) : ConstructiveReal :=
  mul (qreal ⟨code.grid.cells.length - 1,2,by decide⟩) (mul (qreal d) (qreal d))

def naturalSaving : ConstructiveReal :=
  mul (ExactLog.sub code.logSize model.cost).interpret lnTwo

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

private theorem qreal_add (a b : QProb) : Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem radius_below_width :
    QProb.LE (code.modalTaylorRadius model) (QProb.scale code.qwidth (code.rejection model)) := by
  let d := code.rejection model
  change (code.grid.cells.length * ((n+2)*d.num))*d.den ≤
    ((code.grid.cells.length*(n+2))*d.num)*(2*d.den)
  rw [← Nat.mul_assoc code.grid.cells.length (n+2) d.num]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The normalized error radius fits the entropy Taylor interval. -/
theorem modal_taylor_radius_small (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    QProb.LE (code.modalTaylorRadius model) ⟨1,4,by decide⟩ := by
  let N := code.grid.cells.length
  let d := code.rejection model
  have large : 4 * (code.qwidth * d.num) ≤ d.den := by
    change d.num * (60 * N * N * (n+2)) ≤ 1 * d.den at near
    have qpos : 1 ≤ N := code.positive
    have wide := Nat.mul_le_mul_right (n+2) (Nat.mul_le_mul_right N (show 4 ≤ 60*N by omega))
    have times := Nat.mul_le_mul_right d.num wide
    exact Nat.le_trans (by
      simpa only [qwidth, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using times)
      (by simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using near)
  have simple : QProb.LE (QProb.scale code.qwidth d) ⟨1,4,by decide⟩ := by
    change (code.qwidth*d.num)*4 ≤ 1*d.den
    simpa only [Nat.one_mul, Nat.mul_comm] using large
  exact QProb.le_trans (code.radius_below_width model) simple

/-- Uniform quadratic bound for total accepted transfer in a competitive protocol. -/
theorem transfer_le_scaled_square (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    QProb.LE (code.transfer model) (QProb.scale code.quadraticTransferConstant (QProb.mul (code.rejection model) (code.rejection model))) := by
  let d := code.rejection model
  let r := code.modalTaylorRadius model
  let k := code.qwidth
  have raw := code.transfer_le_quadratic model fit competitive near
  have enlarge := QProb.scale_le_scale 15 (QProb.mul_le_mul
    (code.radius_below_width model) (code.radius_below_width model))
  have collect : QProb.Equiv
      (QProb.add (QProb.scale 15 (QProb.mul (QProb.scale k d) (QProb.scale k d)))
        (QProb.scale code.qlocal (QProb.mul d d)))
      (QProb.scale code.quadraticTransferConstant (QProb.mul d d)) := by
    simp only [QProb.Equiv, quadraticTransferConstant, QProb.add, QProb.scale, QProb.mul, Nat.add_mul]
    simp only [k, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact QProb.le_trans raw (QProb.le_congr (QProb.equiv_refl _) collect
    (QProb.add_le_add enlarge (QProb.le_refl _)))

private theorem rational_cubic_embedded (factor : Nat) (d : QProb) :
    Equiv (mul (qreal (QProb.ofNat factor)) (cq (qreal d)))
      (qreal (QProb.scale factor (QProb.mul d (QProb.mul d d)))) := by
  let product := QProb.mul d (QProb.mul d d)
  have triple : Equiv (cq (qreal d)) (qreal product) :=
    equiv_trans (mul_congr (equiv_refl _) (qreal_mul d d)) (qreal_mul d (QProb.mul d d))
  refine equiv_trans (mul_congr (equiv_refl _) triple) (equiv_trans (qreal_mul (QProb.ofNat factor) product)
    (qreal_equiv ?_))
  simp only [QProb.Equiv, QProb.mul, QProb.scale, QProb.ofNat, product, Nat.one_mul]

/-- The fully concentrated rejection ledger gives the one-flip quadratic. -/
theorem quadraticLeading_value (d : QProb) :
    Equiv
      (sub (mul (mul (qreal (QProb.ofNat code.grid.cells.length)) halfReal) (mul (qreal d) (qreal d)))
        (mul (mul (qreal d) (qreal d)) halfReal))
      (code.quadraticLeading d) := by
  let j := code.grid.cells.length - 1
  let m := qreal (QProb.ofNat j)
  let x := qreal d
  have count : code.grid.cells.length = j+1 := (Nat.sub_add_cancel code.positive).symm
  have sized : Equiv (qreal (QProb.ofNat code.grid.cells.length)) (add m one) := by
    refine equiv_trans ?_ (equiv_symm (ofSignedRatio_add _ _))
    apply (ofSignedRatio_equiv_iff _ _).mpr
    have cast : (code.grid.cells.length : Int) = (j : Int) + 1 := by
      simpa only [Int.natCast_add, Int.natCast_one] using congrArg (fun a : Nat => (a : Int)) count
    simp [QProb.ofNat, QProb.toSignedRatio, SignedRatio.Equiv, SignedRatio.add, SignedRatio.one, cast]
  have factor : Equiv (mul m halfReal) (qreal ⟨j,2,by decide⟩) :=
    equiv_trans (qreal_mul (QProb.ofNat j) ⟨1,2,by decide⟩) (qreal_equiv (by
      simp only [QProb.Equiv, QProb.ofNat, QProb.mul, Nat.one_mul, Nat.mul_one]))
  refine equiv_trans (add_congr (mul_congr (mul_congr sized (equiv_refl _)) (equiv_refl _)) (equiv_refl _)) ?_
  refine equiv_trans ?_ (mul_congr factor (equiv_refl _))
  let a : RationalPolynomial.Expression 2 := .coordinate 0
  let b : RationalPolynomial.Expression 2 := .coordinate 1
  let h : RationalPolynomial.Expression 2 := .constant ⟨1,2,by decide⟩
  let e : RationalPolynomial.Expression 2 := .constant SignedRatio.one
  exact RationalPolynomial.Expression.equalityCheck_sound_real
    (.sub (.mul (.mul (.add a e) h) (.mul b b)) (.mul (.mul b b) h))
    (.mul (.mul a h) (.mul b b)) (by decide +kernel) (fun i => if i.val = 0 then m else x)

/-- Entropy saving in the modal readout, in natural units.
The conditional entropy lost by passing from the seed to the readout
has yet to be charged to this saving. -/
def modalSaving : ConstructiveReal :=
  mul (ExactLog.sub code.logSize (code.modalEntropy model)).interpret lnTwo

/-- The full rejected second moment, before applying its worst-case
bound. Preserving it permits a stability argument for near-optimal
protocols. -/
def rejectionMoment : ConstructiveReal :=
  listSum (code.grid.cells.map (fun word =>
    let mass := qreal (code.rejectionAt model word)
    mul mass mass))

/-- The centered quadratic rejection term, with no transfer or Taylor
allowance. -/
def rejectionLeading : ConstructiveReal :=
  let d := qreal (code.rejection model)
  sub (mul (mul (qreal (QProb.ofNat code.grid.cells.length)) halfReal) (code.rejectionMoment model))
    (mul (mul d d) halfReal)

set_option maxHeartbeats 1300000 in
/-- The entropy of the modal readout, before charging the lost
within-fibre entropy, is controlled by the whole rejection second
moment with explicit cubic error. -/
theorem modalSaving_le_rejection_moment {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    let d := code.rejection model
    LE (code.modalSaving model) (add (code.rejectionLeading model)
      (mul (qreal (QProb.ofNat code.quadraticErrorConstant)) (cq (qreal d)))) := by
  let d := code.rejection model
  let N := code.grid.cells.length
  let k := code.qwidth
  let b := code.quadraticTransferConstant
  let t := code.transfer model
  let r := code.modalTaylorRadius model
  let p := model.seed.map (code.modal model)
  let width := QProb.scale k d
  have taylor := (EntropyTaylor.uniformQuadratic_bounds_of_mass_error code.grid code.positive p
    (code.modalSupport model) (QProb.scale (n+2) d) (code.modal_taylor_radius_small model near)
    (code.modal_pmf_error model fit)).2
  have modalBound := code.modalQuadratic_rejection_bound model fit
  let cross := N * (k+N) * b
  let perturb := QProb.mul (QProb.mul (QProb.ofNat N) t)
    (QProb.add (QProb.mul (QProb.ofNat N) (QProb.scale (n+2) d)) (QProb.mul (QProb.ofNat N) d))
  let raised := QProb.mul (QProb.mul (QProb.ofNat N) (QProb.scale b (QProb.mul d d)))
    (QProb.add (QProb.mul (QProb.ofNat N) (QProb.scale (n+2) d)) (QProb.mul (QProb.ofNat N) d))
  have replaceTransfer : QProb.LE perturb raised :=
    QProb.mul_le_mul (QProb.mul_le_mul (QProb.le_refl _) (code.transfer_le_scaled_square model fit competitive near))
      (QProb.le_refl _)
  have collectPerturb : QProb.Equiv raised (QProb.scale cross (QProb.mul d (QProb.mul d d))) := by
    simp only [raised, QProb.Equiv, QProb.mul, QProb.ofNat, QProb.add, QProb.scale,
      Nat.one_mul, cross, k, qwidth, N, Nat.add_mul, Nat.mul_add,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have halfLe : LE halfReal one := qreal_le (by decide : QProb.LE ⟨1,2,by decide⟩ QProb.one)
  have perturbEstimate : LE (mul (qreal perturb) halfReal) (mul (qreal (QProb.ofNat cross)) (cq (qreal d))) :=
    le_trans ((le_congr (equiv_refl _) (mul_one _)).mp
      (mul_le_mul_nonnegative (qreal_le (QProb.zero_le perturb)) halfLe))
      ((le_congr (equiv_refl _) (equiv_symm (rational_cubic_embedded cross d))).mp
        (qreal_le (QProb.le_congr (QProb.equiv_refl _) collectPerturb replaceTransfer)))
  let tail := 10*k*k*k
  have cubeRatio (a : QProb) :
      Equiv (mul (qreal (QProb.ofNat 10)) (cq (qreal a)))
        (qreal (QProb.scale 10 (QProb.mul a (QProb.mul a a)))) :=
    rational_cubic_embedded 10 a
  have toWidth := code.radius_below_width model
  have tailOrder := QProb.scale_le_scale 10 (QProb.mul_le_mul toWidth (QProb.mul_le_mul toWidth toWidth))
  have tailCollect : QProb.Equiv (QProb.scale 10 (QProb.mul width (QProb.mul width width)))
      (QProb.scale tail (QProb.mul d (QProb.mul d d))) := by
    simp only [width, tail, QProb.Equiv, QProb.scale, QProb.mul,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have tailEstimate : LE (mul (qreal (QProb.ofNat 10)) (cq (qreal r)))
      (mul (qreal (QProb.ofNat tail)) (cq (qreal d))) :=
    (le_congr (equiv_symm (cubeRatio r)) (equiv_symm (rational_cubic_embedded tail d))).mp
      (qreal_le (QProb.le_congr (QProb.equiv_refl _) tailCollect tailOrder))
  have merge : Equiv (add (mul (qreal (QProb.ofNat cross)) (cq (qreal d)))
      (mul (qreal (QProb.ofNat tail)) (cq (qreal d))))
      (mul (qreal (QProb.ofNat code.quadraticErrorConstant)) (cq (qreal d))) := by
    refine equiv_trans (equiv_symm (add_mul _ _ _)) (mul_congr (equiv_trans (qreal_add _ _) (qreal_equiv ?_)) (equiv_refl _))
    simp only [QProb.Equiv, QProb.add, QProb.ofNat, Nat.mul_one, quadraticErrorConstant, cross, tail, k, b, N]
  have refined := add_le_add (le_trans modalBound (add_le_add (le_refl _) perturbEstimate)) tailEstimate
  exact le_trans taylor ((le_congr (equiv_refl _) (equiv_trans (add_assoc _ _ _)
    (add_congr (equiv_refl _) merge))).mp refined)

set_option maxHeartbeats 1300000 in
/-- Every feasible seed cost has at most the sharp quadratic saving,
plus a stated cubic allowance at its actual rejection. -/
theorem naturalSaving_le_quadratic {threshold : QProb} (fit : code.Feasible model threshold)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    let d := code.rejection model
    LE (code.naturalSaving model) (add (code.quadraticLeading d)
      (mul (qreal (QProb.ofNat code.quadraticErrorConstant)) (cq (qreal d)))) := by
  let d := code.rejection model
  let N := code.grid.cells.length
  have lnPos : LE zero lnTwo :=
    le_trans (qreal_le (QProb.zero_le _)) lnTwo_lower
  have dpos : LE zero (qreal d) := qreal_le (QProb.zero_le _)
  have tailPos := mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat code.quadraticErrorConstant)))
    (mul_nonnegative dpos (square_nonnegative (qreal d)))
  have headPos := mul_nonnegative (qreal_le (QProb.zero_le (⟨N-1,2,by decide⟩ : QProb)))
    (square_nonnegative (qreal d))
  by_cases competitive : ExactLog.LE model.cost code.logSize
  · have readout : ExactLog.LE (code.modalEntropy model) model.cost :=
      model.seed.entropy_map_le_supported (code.modal model) model.grid code.grid model.support
        (code.modalSupport model) (fun z _ => code.modal_in model z)
    have less : LE (code.naturalSaving model) (code.modalSaving model) :=
      mul_le_mul_nonnegative_right lnPos (ExactLog.interpret_mono
        (ExactLog.add_le_add (ExactLog.le_refl _) ((ExactLog.neg_le_neg_iff _ _).mpr readout)))
    have second := EntropyTaylor.rejection_second_moment_bound code.grid.cells (code.rejectionAt model)
      d (code.rejectionAt_sum model)
    have leading := mul_le_mul_nonnegative (mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat N)))
      (qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb)))) second
    have first := (le_congr (equiv_refl _) (code.quadraticLeading_value d)).mp
      (add_le_add leading (le_refl (neg (mul (mul (qreal d) (qreal d)) halfReal))))
    exact le_trans less (le_trans (code.modalSaving_le_rejection_moment model fit competitive near)
      (add_le_add first (le_refl _)))
  · have reverse : ExactLog.LE code.logSize model.cost := by
      rcases ExactLog.le_total model.cost code.logSize with yes | no
      · exact False.elim (competitive yes)
      · exact no
    have save := mul_le_mul_nonnegative_right lnPos (ExactLog.interpret_mono ((ExactLog.sub_le_zero_iff _ _).mpr reverse))
    have zeroValue := ExactLog.interpret_ofSignedRatio SignedRatio.zero
    rw [ExactLog.ofSignedRatio_zero] at zeroValue
    have notPositive := (le_congr (equiv_refl _) (equiv_trans (mul_congr zeroValue (equiv_refl _)) (zero_mul _))).mp save
    exact le_trans notPositive ((le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add headPos tailPos))

/-- A budget within the stated radius is strictly below one, so
the associated acceptance threshold is a positive rational. -/
theorem quadraticBudget_supported (budget : QProb) (small : QProb.LE budget code.quadraticRejectionRadius) :
    budget.num < budget.den := by
  let N := code.grid.cells.length
  have positive : 1 ≤ N := code.positive
  have lower : 60 ≤ 60*N*N*(n+2) := calc
    60 = 60*1 := by decide
    _ ≤ 60*N := Nat.mul_le_mul_left 60 positive
    _ = 60*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N := Nat.mul_le_mul_left _ positive
    _ = 60*N*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N*(n+2) := Nat.mul_le_mul_left _ (by omega)
  change budget.num * (60*N*N*(n+2)) ≤ 1 * budget.den at small
  have bound : 60 * budget.num ≤ budget.den := calc
    60 * budget.num = budget.num * 60 := Nat.mul_comm _ _
    _ ≤ budget.num * (60*N*N*(n+2)) := Nat.mul_le_mul_left _ lower
    _ ≤ budget.den := by simpa only [Nat.one_mul] using small
  have dpos := budget.den_pos
  omega

/-- The probability of actual rejection is bounded by the promised
budget. The statement remains valid at zero budget, where acceptance
must be certain. -/
theorem rejection_le_budget (budget : QProb) (unit : QProb.LE budget QProb.one)
    (fit : code.Feasible model (otherMass budget)) :
    QProb.LE (code.rejection model) budget := by
  let acceptance := model.proposal.probVal code.accept
  have complement := eventMass_add_complement model.proposal.atoms code.accept
  rw [model.proposal.total_mass] at complement
  have same : QProb.Equiv (code.rejection model) (otherMass acceptance) := by
    change (code.rejection model).num * model.proposal.den =
      (model.proposal.den - acceptance.num) * model.proposal.den
    apply congrArg (· * model.proposal.den)
    change acceptance.num + (code.rejection model).num = model.proposal.den at complement
    omega
  have reduce := otherMass_antitone fit.rate (otherMass_bounded budget) (model.proposal.probVal_le_one code.accept)
  rw [otherMass_involutive budget unit] at reduce
  exact QProb.le_congr (QProb.equiv_symm same) (QProb.equiv_refl _) reduce

/-- The finite converse in terms of the declared rejection budget.
It covers models that accept more often than the threshold requires. -/
theorem naturalSaving_le_quadratic_budget (budget : QProb)
    (small : QProb.LE budget code.quadraticRejectionRadius) (fit : code.Feasible model (otherMass budget)) :
    LE (code.naturalSaving model) (add (code.quadraticLeading budget)
      (mul (qreal (QProb.ofNat code.quadraticErrorConstant)) (cq (qreal budget)))) := by
  let d := code.rejection model
  have ordered := code.rejection_le_budget model budget
    (by change budget.num * 1 ≤ 1 * budget.den
        simpa only [Nat.mul_one, Nat.one_mul] using Nat.le_of_lt (code.quadraticBudget_supported budget small)) fit
  have realOrder := qreal_le ordered
  have positive := qreal_le (QProb.zero_le d)
  have squared := square_le_square positive realOrder
  have cubed := mul_le_mul realOrder squared positive (square_nonnegative (qreal budget))
  exact le_trans (code.naturalSaving_le_quadratic model fit (QProb.le_trans ordered small))
    (add_le_add (mul_le_mul_nonnegative (qreal_le (QProb.zero_le _)) squared)
      (mul_le_mul_nonnegative (qreal_le (QProb.zero_le _)) cubed))

/-- The one-flip witness uses the smaller rescaled radius `N delta/2`.
The same rejection budget as in the converse admits its Taylor bound. -/
theorem quadraticBudget_witness_radius (budget : QProb)
    (small : QProb.LE budget code.quadraticRejectionRadius) :
    QProb.LE (QProb.mul ⟨code.grid.cells.length,2,by decide⟩ budget) ⟨1,4,by decide⟩ := by
  let N := code.grid.cells.length
  have factor : 4*N ≤ 60*N*N*(n+2) := calc
    4*N ≤ 60*N := Nat.mul_le_mul_right _ (by decide)
    _ = 60*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N := Nat.mul_le_mul_left _ code.positive
    _ = 60*N*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N*(n+2) := Nat.mul_le_mul_left _ (by omega)
  change budget.num * (60*N*N*(n+2)) ≤ 1*budget.den at small
  have bound : budget.num * (4*N) ≤ budget.den :=
    Nat.le_trans (Nat.mul_le_mul_left budget.num factor) (by simpa only [Nat.one_mul] using small)
  change (N*budget.num)*4 ≤ 1*(2*budget.den)
  exact Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound) (by omega)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
