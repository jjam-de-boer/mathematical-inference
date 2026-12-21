import Thesis.Probability.Distros.SharedSeedLocalTransfer

/-!
# Power error for a calibrated nonuniform witness

At actual rejection `r`, the retained centre has mass `a q`,
where `a+r=1` and `q` is the target mass there. The measured
rejection obeys `r ≤ t (a q+r)` for the calibrated odds scale
`t`. Comparing to `R=r/q` costs only a quadratic odds error.
One factor of `q` is restored by the centre mass, and each higher
power costs one further power of rejection in the remainder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

private theorem mul_inverse_left (q : PositiveRatio) :
    QProb.Equiv (QProb.mul q.inv.toQProb q.toQProb) QProb.one :=
  QProb.equiv_trans (QProb.mul_comm _ _) (PositiveRatio.mul_inv q)

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul below ih

/-- At every rational rejection including zero, a calibrated scale
gives the ideal leading transfer power up to the displayed explicit
higher-order allowance. The formula retains the actual target
centre mass in both the leading term and the allowance. -/
theorem target_witness_power_bound (q : PositiveRatio) (a r t : QProb)
    (aUnit : QProb.LE a QProb.one) (normalized : QProb.Equiv (QProb.add a r) QProb.one)
    (calibrated : QProb.LE r (QProb.mul t (QProb.add (QProb.mul a q.toQProb) r))) (k : Nat) :
    let root := QProb.mul q.inv.toQProb r
    let ideal := QProb.mul q.toQProb (oddsPower root (k+1))
    QProb.LE ideal (QProb.add (QProb.mul (QProb.mul a q.toQProb) (oddsPower t (k+1)))
      (QProb.mul ideal (QProb.add r (QProb.scale (k+1) root)))) := by
  intro root ideal
  let f := q.toQProb
  let x := q.inv.toQProb
  let s := if QProb.LE t root then t else root
  have rootMass : QProb.Equiv (QProb.mul root f) r := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm x r) (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.mul_assoc _ _ _)
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (mul_inverse_left q)) (QProb.mul_one _))
  have small : QProb.LE s t ∧ QProb.LE s root := by
    by_cases h : QProb.LE t root
    · simp only [s,if_pos h]
      exact ⟨QProb.le_refl _,h⟩
    · simp only [s,if_neg h]
      exact ⟨Nat.le_of_lt (Nat.lt_of_not_ge h),QProb.le_refl _⟩
  have widened : QProb.LE r (QProb.mul s (QProb.add f r)) := by
    by_cases h : QProb.LE t root
    · simp only [s,if_pos h]
      have m := QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul aUnit (QProb.le_refl f))
      exact QProb.le_trans calibrated (QProb.mul_le_mul (QProb.le_refl _) (QProb.add_le_add m (QProb.le_refl _)))
    · simp only [s,if_neg h]
      exact QProb.le_congr rootMass (QProb.equiv_refl _)
        (QProb.mul_le_mul (QProb.le_refl _) (QProb.le_add_left _ _))
  have inverseSplit : QProb.Equiv (QProb.mul x (QProb.add f r)) (QProb.add QProb.one root) :=
    QProb.equiv_trans (QProb.mul_add_distrib _ _ _) (QProb.add_congr (mul_inverse_left q) (QProb.equiv_refl _))
  have changed : QProb.Equiv (QProb.mul x (QProb.mul s (QProb.add f r)))
      (QProb.mul s (QProb.add QProb.one root)) := by
    refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) ?_
    refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm _ _) (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.mul_assoc _ _ _) (QProb.mul_congr (QProb.equiv_refl _) inverseSplit)
  have short : QProb.LE root (QProb.add s (QProb.mul root root)) := by
    have order := QProb.le_congr (QProb.equiv_refl root) changed (QProb.mul_le_mul (QProb.le_refl x) widened)
    have split := QProb.equiv_trans (QProb.mul_add_distrib s QProb.one root)
      (QProb.add_congr (QProb.mul_one _) (QProb.equiv_refl _))
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) split order)
      (QProb.add_le_add (QProb.le_refl _) (QProb.mul_le_mul small.2 (QProb.le_refl _)))
  let V := oddsPower root (k+1)
  let W := oddsPower s (k+1)
  let E := QProb.scale (k+1) (QProb.mul (oddsPower root k) (QProb.mul root root))
  have power := oddsPower_le_add small.2 (QProb.le_refl root) short k
  have split : QProb.LE ideal (QProb.add (QProb.mul f W) (QProb.mul f E)) :=
    QProb.le_congr (QProb.equiv_refl ideal) (QProb.mul_add_distrib _ _ _)
      (QProb.mul_le_mul (QProb.le_refl f) power)
  have connect : QProb.Equiv f (QProb.add (QProb.mul a f) (QProb.mul r f)) :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.one_mul _))
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm normalized) (QProb.equiv_refl _))
        (QProb.add_mul_distrib _ _ _))
  have first : QProb.LE (QProb.mul f W)
      (QProb.add (QProb.mul (QProb.mul a f) (oddsPower t (k+1))) (QProb.mul ideal r)) := by
    have exploded := QProb.equiv_trans (QProb.mul_congr connect (QProb.equiv_refl W)) (QProb.add_mul_distrib _ _ W)
    have residual : QProb.Equiv (QProb.mul (QProb.mul r f) V) (QProb.mul ideal r) := by
      change QProb.Equiv (QProb.mul (QProb.mul r f) V) (QProb.mul (QProb.mul f V) r)
      simp only [QProb.Equiv,QProb.mul]
      ac_rfl
    exact QProb.le_congr (QProb.equiv_symm exploded) (QProb.add_congr (QProb.equiv_refl _) residual)
      (QProb.add_le_add (QProb.mul_le_mul (QProb.le_refl _) (power_mono small.1 _))
        (QProb.mul_le_mul (QProb.le_refl _) (power_mono small.2 _)))
  have tail : QProb.Equiv (QProb.mul f E) (QProb.mul ideal (QProb.scale (k+1) root)) := by
    change QProb.Equiv (QProb.mul f E) (QProb.mul (QProb.mul f (oddsPower root (k+1))) (QProb.scale (k+1) root))
    simp only [E,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
    ac_rfl
  have finish := QProb.add_le_add first (QProb.le_refl (QProb.mul f E))
  exact QProb.le_trans split (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans
    (QProb.add_congr (QProb.equiv_refl _) tail) (QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))))) finish)

private theorem power_mul (p q : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.mul p q) k) (QProb.mul (oddsPower p k) (oddsPower q k)) := by
  induction k with
  | zero => exact QProb.equiv_symm (QProb.mul_one _)
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [QProb.Equiv,QProb.mul,oddsPower]
    ac_rfl

private theorem powers_nat (x k : Nat) :
    QProb.Equiv (oddsPower (QProb.ofNat x) k) (QProb.ofNat (x^k)) := by
  induction k with
  | zero => exact QProb.equiv_refl _
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [Nat.pow_succ,QProb.Equiv,QProb.ofNat,QProb.mul,Nat.mul_one]
    rw [Nat.mul_comm x]

private theorem add_scales (a b : Nat) (p : QProb) :
    QProb.Equiv (QProb.add (QProb.scale a p) (QProb.scale b p)) (QProb.scale (a+b) p) :=
  QProb.equiv_trans (QProb.add_mk_same_den p.den p.den_pos _ _)
    (by simp only [QProb.Equiv,QProb.scale,Nat.add_mul])

private theorem root_ideal (q : PositiveRatio) (r : QProb) (k : Nat) :
    QProb.Equiv (QProb.mul q.toQProb (oddsPower (QProb.mul q.inv.toQProb r) (k+1)))
      (QProb.mul (oddsPower q.inv.toQProb k) (oddsPower r (k+1))) := by
  let root := QProb.mul q.inv.toQProb r
  let f := q.toQProb
  let x := q.inv.toQProb
  have cancel : QProb.Equiv (QProb.mul f root) r :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _))
      (QProb.equiv_trans (QProb.mul_congr (PositiveRatio.mul_inv q) (QProb.equiv_refl _)) (QProb.one_mul _))
  change QProb.Equiv (QProb.mul f (QProb.mul root (oddsPower root k))) _
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) ?_
  refine QProb.equiv_trans (QProb.mul_congr cancel (power_mul x r k)) ?_
  simp only [x,oddsPower,QProb.Equiv,QProb.mul]
  ac_rfl

/-- Natural coefficient of the scalar witness error at one order
above the transfer. Grid approximation and reference continuity
are accounted for separately. -/
def targetWitnessPowerConstant (inverse k : Nat) : Nat :=
  inverse^k*(1+(k+1)*inverse)+inverse^k*(k+1)

/-- The promised rejection power is certified by a witness at an
actual rate within one higher power of the promise. The argument
keeps the normalizing radius and the precision of calibration
separate. -/
theorem target_witness_budget_power_bound (q : PositiveRatio) (inverse : Nat)
    (cap : QProb.LE q.inv.toQProb (QProb.ofNat inverse)) (a r t budget precision : QProb)
    (aUnit : QProb.LE a QProb.one) (normalized : QProb.Equiv (QProb.add a r) QProb.one)
    (calibrated : QProb.LE r (QProb.mul t (QProb.add (QProb.mul a q.toQProb) r)))
    (budgetUnit : QProb.LE budget QProb.one) (meets : QProb.LE r budget)
    (close : QProb.LE budget (QProb.add r precision)) (k : Nat)
    (precisionBound : QProb.LE precision (oddsPower budget (k+2))) :
    QProb.LE (QProb.mul (oddsPower q.inv.toQProb k) (oddsPower budget (k+1)))
      (QProb.add (QProb.mul (QProb.mul a q.toQProb) (oddsPower t (k+1)))
        (QProb.scale (targetWitnessPowerConstant inverse k) (oddsPower budget (k+2)))) := by
  let x := q.inv.toQProb
  let scale := oddsPower x k
  let R := oddsPower budget (k+2)
  let lead := QProb.mul scale (oddsPower r (k+1))
  let actual := QProb.mul (QProb.mul a q.toQProb) (oddsPower t (k+1))
  let K := inverse^k
  let firstC := K*(1+(k+1)*inverse)
  let secondC := K*(k+1)
  have scaleCap := QProb.le_congr (QProb.equiv_refl scale) (powers_nat inverse k) (power_mono cap k)
  have powerUnit : QProb.LE (oddsPower QProb.one k) QProb.one :=
    Nat.le_of_eq (QProb.equiv_trans (powers_nat 1 k) (by rw [Nat.one_pow]; exact QProb.equiv_refl _))
  have p := oddsPower_le_add (QProb.le_trans meets budgetUnit) budgetUnit close k
  have gainPower : QProb.LE (oddsPower budget (k+1))
      (QProb.add (oddsPower r (k+1)) (QProb.scale (k+1) R)) :=
    QProb.le_trans p (QProb.add_le_add (QProb.le_refl _) (QProb.scale_le_scale _
      (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul powerUnit precisionBound))))
  have moved : QProb.LE (QProb.mul scale (oddsPower budget (k+1))) (QProb.add lead (QProb.scale secondC R)) := by
    refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
      (QProb.mul_le_mul (QProb.le_refl scale) gainPower)) ?_
    refine QProb.add_le_add (QProb.le_refl lead) (QProb.le_congr (QProb.equiv_refl _) ?_
      (QProb.mul_le_mul scaleCap (QProb.le_refl (QProb.scale (k+1) R))))
    simp only [secondC,K,QProb.Equiv,QProb.scale,QProb.ofNat,QProb.mul,Nat.one_mul,Nat.mul_assoc]
  have atActual := target_witness_power_bound q a r t aUnit normalized calibrated k
  have exactActual := root_ideal q r k
  have actualBound := QProb.le_congr exactActual
    (QProb.add_congr (QProb.equiv_refl _) (QProb.mul_congr exactActual (QProb.equiv_refl _))) atActual
  have errorCap : QProb.LE (QProb.add r (QProb.scale (k+1) (QProb.mul x r)))
      (QProb.scale (1+(k+1)*inverse) budget) := by
    have rootCap : QProb.LE (QProb.mul x r) (QProb.scale inverse budget) :=
      QProb.le_congr (QProb.equiv_refl _) (by
        simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]) (QProb.mul_le_mul cap meets)
    have thenScale := QProb.scale_le_scale (k+1) rootCap
    have expand : QProb.Equiv (QProb.add budget (QProb.scale (k+1) (QProb.scale inverse budget)))
        (QProb.scale (1+(k+1)*inverse) budget) := by
      refine QProb.equiv_trans (QProb.add_mk_same_den budget.den budget.den_pos _ _) ?_
      simp only [QProb.Equiv,QProb.scale,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact QProb.le_congr (QProb.equiv_refl _) expand (QProb.add_le_add meets thenScale)
  have idealCap : QProb.LE lead (QProb.scale K (oddsPower budget (k+1))) :=
    QProb.le_congr (QProb.equiv_refl _) (by
      simp only [K,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul])
      (QProb.mul_le_mul scaleCap (power_mono meets (k+1)))
  have rem : QProb.Equiv (QProb.mul (QProb.scale K (oddsPower budget (k+1)))
      (QProb.scale (1+(k+1)*inverse) budget)) (QProb.scale firstC R) := by
    simp only [firstC,R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
    ac_rfl
  have lower := QProb.le_trans actualBound (QProb.add_le_add (QProb.le_refl actual)
    (QProb.le_congr (QProb.equiv_refl _) rem (QProb.mul_le_mul idealCap errorCap)))
  have out := QProb.le_trans moved (QProb.add_le_add lower (QProb.le_refl (QProb.scale secondC R)))
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_assoc _ _ _)
    (QProb.add_congr (QProb.equiv_refl _) (add_scales firstC secondC R))) out

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
