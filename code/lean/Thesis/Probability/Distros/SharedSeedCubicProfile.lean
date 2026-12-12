import Thesis.Probability.Distros.SharedSeedQuadraticWitness
import Thesis.Probability.Distros.SharedSeedFlipPairs
import Thesis.Probability.ConstructiveRealCubicBudget

/-!
The proposed natural-unit polynomial for the optimal saving.
Its quadratic coefficient depends on code size. The cubic coefficient
adds the local two-flip clique contribution to the one-flip cubic
correction. The polynomial is increasing on the proved rejection
radius, including codes whose cubic coefficient is negative.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal

variable {n : Nat} (code : Code n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def halfReal := qreal ⟨1,2,by decide⟩

private def cq (x : ConstructiveReal) := mul x (mul x x)

private theorem qreal_le {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_mul (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- Natural-unit quadratic coefficient `(N-1)/2`. -/
def quadraticCoefficient : QProb := ⟨code.grid.cells.length-1,2,by decide⟩

/-- Magnitude of the negative cubic term of the one-flip witness. -/
def oneFlipThird : ConstructiveReal :=
  let j := qreal (QProb.ofNat (code.grid.cells.length-1))
  mul (mul j (sub j one)) (qreal ⟨1,6,by decide⟩)

/-- The extra cubic term from a largest flip clique. -/
def cliqueThird (many : 2 ≤ code.grid.cells.length) : QProb :=
  QProb.scale (code.grid.cells.length*code.grid.cells.length) (code.maxCliqueFactor many)

/-- The candidate cubic polynomial in rejection, measured in natural
entropy units. The corresponding bit coefficients divide by ln(2). -/
def cliqueSavingPolynomial (many : 2 ≤ code.grid.cells.length) (d : QProb) : ConstructiveReal :=
  quadraticCubic (qreal code.quadraticCoefficient)
    (sub (qreal (code.cliqueThird many)) code.oneFlipThird) (qreal d)

theorem cliqueSavingPolynomial_split (many : 2 ≤ code.grid.cells.length) (d : QProb) :
    Equiv (code.cliqueSavingPolynomial many d)
      (add (code.oneFlipTaylor d) (mul (qreal (code.cliqueThird many)) (cq (qreal d)))) := by
  let a : RationalPolynomial.Expression 4 := .coordinate 0
  let b : RationalPolynomial.Expression 4 := .coordinate 1
  let c : RationalPolynomial.Expression 4 := .coordinate 2
  let x : RationalPolynomial.Expression 4 := .coordinate 3
  let q := RationalPolynomial.Expression.mul a (.mul x x)
  let r := RationalPolynomial.Expression.mul x (.mul x x)
  exact RationalPolynomial.Expression.equalityCheck_sound_real (.add q (.mul (.sub b c) r))
    (.add (.sub q (.mul c r)) (.mul b r)) (by decide +kernel)
    (fun i => if i.val = 0 then qreal code.quadraticCoefficient else if i.val = 1 then qreal (code.cliqueThird many)
      else if i.val = 2 then code.oneFlipThird else qreal d)

private theorem cliqueThird_bound (many : 2 ≤ code.grid.cells.length) :
    QProb.LE (code.cliqueThird many) (QProb.ofNat (code.grid.cells.length*code.grid.cells.length)) := by
  let N := code.grid.cells.length
  have unit : QProb.LE (code.maxCliqueFactor many) QProb.one := by
    change (code.maxFlipCliqueSize-1)*1 ≤ 1*(2*code.maxFlipCliqueSize)
    omega
  have compared := QProb.scale_le_scale (N*N) unit
  exact QProb.le_congr (QProb.equiv_refl _) (by
    simp [QProb.Equiv,QProb.scale,QProb.ofNat,QProb.one,N]) compared

set_option maxHeartbeats 900000 in
private theorem oneFlipThird_bounds (many : 2 ≤ code.grid.cells.length) :
    LE zero code.oneFlipThird ∧ LE code.oneFlipThird (qreal (QProb.ofNat (code.grid.cells.length*code.grid.cells.length))) := by
  let N := code.grid.cells.length
  let J := qreal (QProb.ofNat (N-1))
  let C := qreal (QProb.ofNat N)
  let k := qreal ⟨1,6,by decide⟩
  have floor : LE one J := by
    exact qreal_le (show QProb.LE QProb.one (QProb.ofNat (N-1)) from by
      change 1*1 ≤ (N-1)*1
      simp only [Nat.mul_one]
      omega)
  have nonneg : LE zero J := qreal_le (QProb.zero_le _)
  have centered : LE zero (sub J one) := (zero_le_sub_iff _ _).mpr floor
  have kPos : LE zero k := qreal_le (QProb.zero_le _)
  have first := mul_nonnegative (mul_nonnegative nonneg centered) kPos
  have grow : LE J C := qreal_le (QProb.le_of_same_den rfl (Nat.sub_le N 1))
  have below : LE (sub J one) C :=
    le_trans ((le_congr (equiv_refl _) (add_zero _)).mp (add_le_add (le_refl J)
      ((neg_le_neg_iff zero one).mpr (qreal_le (QProb.zero_le QProb.one))))) grow
  have kUnit : LE k one := qreal_le (by decide : QProb.LE ⟨1,6,by decide⟩ QProb.one)
  have second := le_trans (mul_le_mul_nonnegative_right kPos (mul_le_mul grow below nonneg (qreal_le (QProb.zero_le (QProb.ofNat N)))))
    (mul_le_mul_nonnegative (square_nonnegative C) kUnit)
  have merged : Equiv (mul (mul C C) one) (qreal (QProb.ofNat (N*N))) :=
    equiv_trans (mul_one _) (equiv_trans (qreal_mul _ _) (qreal_equiv (by
      simp only [QProb.Equiv,QProb.ofNat,QProb.mul,Nat.mul_one])))
  exact ⟨first,(le_congr (equiv_refl _) merged).mp second⟩

/-- The signed cubic coefficient is bounded in both signs by `N²`.
This uniform allowance is sufficient for monotonicity and conversion
from an actual to a promised rejection budget. -/
theorem cliqueCoefficient_bounds (many : 2 ≤ code.grid.cells.length) :
    let M := qreal (QProb.ofNat (code.grid.cells.length*code.grid.cells.length))
    let coefficient := sub (qreal (code.cliqueThird many)) code.oneFlipThird
    LE (neg M) coefficient ∧ LE coefficient M := by
  let M := qreal (QProb.ofNat (code.grid.cells.length*code.grid.cells.length))
  let P := qreal (code.cliqueThird many)
  let B := code.oneFlipThird
  have positive : LE zero P := qreal_le (QProb.zero_le _)
  have bounded := code.oneFlipThird_bounds many
  have lower := add_le_add positive ((neg_le_neg_iff B M).mpr bounded.2)
  have high := add_le_add (qreal_le (code.cliqueThird_bound many)) ((neg_le_neg_iff zero B).mpr bounded.1)
  exact ⟨(le_congr (zero_add _) (equiv_refl _)).mp lower,
    (le_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) (equiv_symm (neg_unique zero zero (add_zero zero))))
      (add_zero _))).mp high⟩

/-- The conservative near-certainty radius makes the full polynomial
monotone in actual rejection. This handles the potentially negative
cubic coefficient without a sign split. -/
theorem cliqueSavingPolynomial_mono (many : 2 ≤ code.grid.cells.length) {d e : QProb}
    (ordered : QProb.LE d e) (small : QProb.LE e code.quadraticRejectionRadius) :
    LE (code.cliqueSavingPolynomial many d) (code.cliqueSavingPolynomial many e) := by
  let N := code.grid.cells.length
  let B := qreal (QProb.ofNat (N*N))
  let k := QProb.scale (3*(N*N)) e
  have twice : QProb.LE k ⟨1,2,by decide⟩ := by
    have mul6 : 6*(N*N) ≤ 60*N*N*(n+2) := calc
      6*(N*N) ≤ 60*(N*N) := Nat.mul_le_mul_right _ (by decide)
      _ = 60*N*N := by ac_rfl
      _ = 60*N*N*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    change e.num*(60*N*N*(n+2)) ≤ 1*e.den at small
    have within := Nat.le_trans (Nat.mul_le_mul_left e.num mul6) small
    change (3*(N*N)*e.num)*2 ≤ 1*e.den
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,show 6=3*2 from rfl] using within
  have rescale : Equiv (mul B (mul (qreal (QProb.ofNat 3)) (qreal e))) (qreal k) := by
    refine equiv_trans (mul_congr (equiv_refl _) (qreal_mul _ _)) (equiv_trans (qreal_mul _ _) (qreal_equiv ?_))
    simp only [k,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.one_mul,Nat.mul_one]
  have half_le : QProb.LE ⟨1,2,by decide⟩ code.quadraticCoefficient :=
    QProb.le_of_same_den rfl (by change 1 ≤ N-1; omega)
  exact quadraticCubic_mono_of_bound _ _ B _ _ (qreal_le (QProb.zero_le d)) (qreal_le ordered)
    (code.cliqueCoefficient_bounds many).1 (qreal_le (QProb.zero_le (QProb.ofNat (N*N))))
    ((le_congr (equiv_symm rescale) (equiv_refl _)).mp (qreal_le (QProb.le_trans twice half_le)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
