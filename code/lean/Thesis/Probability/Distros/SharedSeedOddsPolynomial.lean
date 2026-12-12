import Thesis.Probability.Distros.SharedSeedOddsProduct

/-!
The odds on a chosen set of coordinates are a fixed rational vector
multiplied by a scalar parameter. A product monomial changes by at
most the number of coordinates times the parameter error, provided
both sets of factors lie in the unit interval. Summing over the
rejected words gives a common finite slope bound for mesh calibration.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

variable {n : Nat}

/-- Multiply the declared coordinate weights by the scalar odds parameter. -/
def scaledOdds (weights : Fin n → QProb) (parameter : QProb) (i : Fin n) : QProb :=
  QProb.mul parameter (weights i)

private theorem add_copies (k l : Nat) (p : QProb) :
    QProb.Equiv (QProb.add (QProb.scale k p) (QProb.scale l p)) (QProb.scale (k+l) p) := by
  apply QProb.equiv_trans (QProb.add_mk_same_den p.den p.den_pos _ _)
  simp only [QProb.Equiv,QProb.scale,Nat.add_mul]

private theorem scale_one (a : QProb) : QProb.Equiv (QProb.scale 1 a) a := by
  simp only [QProb.Equiv,QProb.scale,Nat.one_mul]

private theorem sum_const_scale (values : List A) (p : QProb) :
    QProb.Equiv (QProb.listSum (values.map fun _ => p)) (QProb.scale values.length p) := by
  induction values with
  | nil => simp only [List.map_nil, QProb.listSum, QProb.Equiv, QProb.zero, List.length_nil, QProb.scale,
      Nat.zero_mul, Nat.mul_zero]
  | cons a rest ih =>
    change QProb.Equiv (QProb.add p (QProb.listSum (rest.map fun _ => p))) (QProb.scale (rest.length+1) p)
    exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) (QProb.equiv_trans
      (QProb.add_comm _ _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (scale_one p)))
        (add_copies rest.length 1 p)))

private theorem product_unit_variation (n : Nat) (a b : Fin n → QProb) (e : QProb)
    (aUnit : ∀ i, QProb.LE (a i) QProb.one) (bUnit : ∀ i, QProb.LE (b i) QProb.one)
    (terms : ∀ i, QProb.LE (a i) (QProb.add (b i) e)) :
    QProb.LE (qProduct n a) (QProb.add (qProduct n b) (QProb.scale n e)) := by
  induction n with
  | zero => exact QProb.le_add_left _ _
  | succ n ih =>
    let j := Fin.last n
    let x := qProduct n (fun i => a i.castSucc)
    let y := qProduct n (fun i => b i.castSucc)
    let tail := QProb.scale n e
    let z := QProb.mul (b j) y
    have old : QProb.LE x (QProb.add y tail) :=
      ih (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => aUnit i.castSucc) (fun i => bUnit i.castSucc) (fun i => terms i.castSucc)
    have xUnit : QProb.LE x QProb.one := qProduct_le_one n _ (fun i => aUnit i.castSucc)
    have scale := QProb.mul_le_mul (terms j) (QProb.le_refl x)
    have expand := QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) scale
    have main : QProb.LE (QProb.mul (b j) x) (QProb.add z tail) := by
      have estimate := QProb.mul_le_mul (QProb.le_refl (b j)) old
      have split := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _) estimate
      exact QProb.le_trans split (QProb.add_le_add (QProb.le_refl z)
        (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul (bUnit j) (QProb.le_refl tail))))
    have remainder := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
      (QProb.mul_le_mul (QProb.le_refl e) xUnit)
    have result := QProb.le_trans expand (QProb.add_le_add main remainder)
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_assoc z tail e) (QProb.add_congr
      (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm (scale_one e)))
        (add_copies n 1 e)))) result

/-- A slope bound for all the monomials together, on the full Boolean
grid. No assumption on which words are accepted is used. -/
def oddsSlope (n : Nat) : Nat := n * (ExchangeableCountEntropy.binaryGrid n).cells.length

/-- An event's odds sum is Lipschitz on the unit parameter interval.
This is the directed inequality needed by an adjacent mesh bracket. -/
theorem oddsEventSum_le_add (center : Word n) (weights : Fin n → QProb)
    (weightUnit : ∀ i, QProb.LE (weights i) QProb.one)
    (s t e : QProb) (sUnit : QProb.LE s QProb.one) (tUnit : QProb.LE t QProb.one)
    (close : QProb.LE t (QProb.add s e)) (event : Event (Word n)) :
    QProb.LE (oddsEventSum center (scaledOdds weights t) event)
      (QProb.add (oddsEventSum center (scaledOdds weights s) event) (QProb.scale (oddsSlope n) e)) := by
  let grid := (ExchangeableCountEntropy.binaryGrid n).cells
  let rows := grid.filter event
  let term := fun (parameter : QProb) word => oddsMonomial center (scaledOdds weights parameter) word
  let factor := fun (parameter : QProb) (word : Word n) i =>
    if word i = center i then QProb.one else scaledOdds weights parameter i
  have within (parameter : QProb) (unit : QProb.LE parameter QProb.one) (word : Word n) (i : Fin n) :
      QProb.LE (factor parameter word i) QProb.one := by
    by_cases same : word i = center i
    · simp only [factor,if_pos same]
      exact QProb.le_refl _
    · simp only [factor,if_neg same,scaledOdds]
      exact QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
        (QProb.mul_le_mul unit (weightUnit i))
  have point (word : Word n) (i : Fin n) : QProb.LE (factor t word i) (QProb.add (factor s word i) e) := by
    by_cases same : word i = center i
    · simp only [factor,if_pos same]
      exact QProb.le_add_left _ _
    · simp only [factor,if_neg same,scaledOdds]
      have raw := QProb.mul_le_mul close (QProb.le_refl (weights i))
      exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) raw)
        (QProb.add_le_add (QProb.le_refl _) (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
          (QProb.mul_le_mul (QProb.le_refl e) (weightUnit i))))
  have summed := QProb.listSum_map_mono rows (term t) (fun w => QProb.add (term s w) (QProb.scale n e))
    (fun w _ => product_unit_variation n (factor t w) (factor s w) e (within t tUnit w) (within s sUnit w) (point w))
  have collect : QProb.Equiv (QProb.listSum (rows.map fun _ => QProb.scale n e))
      (QProb.scale (rows.length*n) e) :=
    QProb.equiv_trans (sum_const_scale rows _) (by
      simp only [QProb.Equiv,QProb.scale,Nat.mul_assoc])
  have lengthBound : rows.length ≤ grid.length := List.length_filter_le _ _
  have final : QProb.LE (QProb.scale (rows.length*n) e) (QProb.scale (oddsSlope n) e) := by
    refine QProb.le_of_same_den (p := QProb.scale (rows.length*n) e) (q := QProb.scale (oddsSlope n) e) rfl ?_
    change (rows.length*n)*e.num ≤ (n*grid.length)*e.num
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n lengthBound)
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.listSum_map_add rows _ _)
    (QProb.add_congr (QProb.equiv_refl _) collect)) summed) (QProb.add_le_add (QProb.le_refl _) final)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
