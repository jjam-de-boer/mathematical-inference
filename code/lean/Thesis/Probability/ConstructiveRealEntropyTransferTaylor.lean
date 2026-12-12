import Thesis.Probability.ConstructiveRealEntropyTaylorMoments

/-!
# Taylor expansion with directed transfers

The entropy polynomial can be decomposed into the rejected second
moment, a signed bilinear transfer term, the squared transfer error,
and the exact cubic moment. Conservation of transfer mass is needed
for the bilinear term: it cancels the contribution of the uniform
offset even when the transfers are asymmetric.
-/

namespace Thesis.Probability.ConstructiveReal.EntropyTaylor

open ConstructiveReal Distros

private def rat (num : Int) (den : Nat := 1) (pos : 0 < den := by decide) : ConstructiveReal :=
  ofSignedRatio ⟨num,den,pos⟩

private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)
private def qreal (p : QProb) := ofSignedRatio p.toSignedRatio

private abbrev Expr := RationalPolynomial.Expression
private def c (n : Nat) (num : Int) (den : Nat := 1) (pos : 0 < den := by decide) : Expr n :=
  .constant ⟨num,den,pos⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x

/-- The signed third-moment contribution before the minus sign in the
entropy Taylor polynomial. It is the average of `(N p-1)³/6`. -/
def uniformCubic [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) : ConstructiveReal :=
  average grid.cells nonempty (fun cell =>
    mul (cube (normalizedDeviation grid.cells.length (law.pmf cell))) (rat 1 6))

theorem uniformTaylor_eq_quadratic_sub_cubic [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A) :
    Equiv (uniformTaylor grid nonempty law) (sub (uniformQuadratic grid nonempty law)
      (uniformCubic grid nonempty law)) := by
  let t := fun cell => normalizedDeviation grid.cells.length (law.pmf cell)
  let quad := fun cell => mul (square (t cell)) (rat 1 2)
  let third := fun cell => mul (cube (t cell)) (rat 1 6)
  have negated (cells : List A) :
      Equiv (listSum (cells.map fun cell => neg (third cell))) (neg (listSum (cells.map third))) := by
    induction cells with
    | nil => exact neg_unique zero zero (add_zero zero)
    | cons h t ih =>
      exact equiv_trans (add_congr (equiv_refl _) ih) (equiv_symm (neg_add _ _))
  apply equiv_trans (mul_congr (equiv_refl _) (listSum_map_add grid.cells quad (fun cell => neg (third cell))))
  apply equiv_trans (mul_congr (equiv_refl _) (add_congr (equiv_refl _) (negated grid.cells)))
  exact mul_sub _ _ _

private theorem average_split (cells : List A) (nonempty : 0 < cells.length)
    (first second : A → ConstructiveReal) :
    Equiv (average cells nonempty (fun i => add (first i) (second i)))
      (add (average cells nonempty first) (average cells nonempty second)) :=
  equiv_trans (mul_congr (equiv_refl _) (listSum_map_add cells first second)) (mul_add _ _ _)

private theorem listSum_map_mul (cells : List A) (factor : ConstructiveReal) (term : A → ConstructiveReal) :
    Equiv (listSum (cells.map fun cell => mul factor (term cell))) (mul factor (listSum (cells.map term))) := by
  have multiplied := mul_listSum factor (cells.map term)
  rw [List.map_map] at multiplied
  exact equiv_symm multiplied

private theorem signed_balance (cells : List A) (outgoing incoming : A → QProb)
    (same : QProb.Equiv (QProb.listSum (cells.map outgoing)) (QProb.listSum (cells.map incoming))) :
    Equiv (listSum (cells.map fun cell => sub (qreal (outgoing cell)) (qreal (incoming cell)))) zero := by
  let out := fun a => qreal (outgoing a)
  let into := fun a => qreal (incoming a)
  have negated (xs : List A) :
      Equiv (listSum (xs.map fun a => neg (into a))) (neg (listSum (xs.map into))) := by
    induction xs with
    | nil => exact neg_unique zero zero (add_zero zero)
    | cons a rest ih =>
      exact equiv_trans (add_congr (equiv_refl _) ih) (equiv_symm (neg_add _ _))
  have lhs := listSum_of_qprob (cells.map outgoing)
  have rhs := listSum_of_qprob (cells.map incoming)
  rw [List.map_map] at lhs rhs
  have balance : Equiv (listSum (cells.map out)) (listSum (cells.map into)) :=
    equiv_trans lhs (equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)) (equiv_symm rhs))
  exact equiv_trans (listSum_map_add cells out (fun a => neg (into a))) (equiv_trans
    (add_congr balance (negated cells)) (add_neg _))

set_option maxHeartbeats 1300000 in
/-- Expand the quadratic part of the entropy of an actual law whose
normalized cell displacements are `N R - delta + N (out - in)`.
The declared accepted transfers balance globally. Their direction is
essential to the bilinear term. -/
theorem uniformQuadratic_transfer_identity [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A) (d : QProb)
    (rejected outgoing incoming : A → QProb)
    (total : QProb.Equiv (QProb.listSum (grid.cells.map rejected)) d)
    (balanced : QProb.Equiv (QProb.listSum (grid.cells.map outgoing)) (QProb.listSum (grid.cells.map incoming)))
    (cells : ∀ cell ∈ grid.cells,
      let N := rat (Int.ofNat grid.cells.length)
      let r := qreal (rejected cell)
      let u := sub (qreal (outgoing cell)) (qreal (incoming cell))
      Equiv (normalizedDeviation grid.cells.length (law.pmf cell))
        (add (sub (mul N r) (qreal d)) (mul N u))) :
    let N := rat (Int.ofNat grid.cells.length)
    let R := fun cell => qreal (rejected cell)
    let U := fun cell => sub (qreal (outgoing cell)) (qreal (incoming cell))
    let lead := sub (mul (mul N (rat 1 2)) (listSum (grid.cells.map fun cell => square (R cell))))
      (mul (square (qreal d)) (rat 1 2))
    let cross := mul N (listSum (grid.cells.map fun cell => mul (R cell) (U cell)))
    let variance := mul (mul N (rat 1 2)) (listSum (grid.cells.map fun cell => square (U cell)))
    Equiv (uniformQuadratic grid nonempty law) (add lead (add cross variance)) := by
  let rows := grid.cells
  let N := rat (Int.ofNat rows.length)
  let invN := rat 1 rows.length nonempty
  let D := qreal d
  let H := rat 1 2
  let R := fun cell => qreal (rejected cell)
  let U := fun cell => sub (qreal (outgoing cell)) (qreal (incoming cell))
  let nominal := fun cell => mul (square (sub (mul N (R cell)) D)) H
  let first := fun cell => mul N (mul (R cell) (U cell))
  let second := fun cell => mul D (U cell)
  let third := fun cell => mul (mul N H) (square (U cell))
  let extras := fun cell => add (sub (first cell) (second cell)) (third cell)
  have identity (r u : ConstructiveReal) :
      Equiv (mul (square (add (sub (mul N r) D) (mul N u))) H)
        (add (mul (square (sub (mul N r) D)) H)
          (mul N (add (sub (mul N (mul r u)) (mul D u)) (mul (mul N H) (square u))))) := by
    let x : Expr 4 := .coordinate 0
    let y : Expr 4 := .coordinate 1
    let a : Expr 4 := .coordinate 2
    let b : Expr 4 := .coordinate 3
    let h := c 4 1 2
    let first := RationalPolynomial.Expression.sub (.mul a x) b
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul (sq (.add first (.mul a y))) h)
      (.add (.mul (sq first) h) (.mul a (.add (.sub (.mul a (.mul x y)) (.mul b y)) (.mul (.mul a h) (sq y)))))
      (by decide +kernel) (fun i => if i.val = 0 then r else if i.val = 1 then u else if i.val = 2 then N else D)
  have each (cell : A) (listed : cell ∈ rows) :
      Equiv (mul (square (normalizedDeviation rows.length (law.pmf cell))) H)
        (add (nominal cell) (mul N (extras cell))) := by
    have mapped := cells cell listed
    exact equiv_trans (mul_congr (mul_congr mapped mapped) (equiv_refl _)) (identity (R cell) (U cell))
  refine equiv_trans (mul_congr (equiv_refl invN) (listSum_map_congr rows _ _ each)) ?_
  refine equiv_trans (average_split rows nonempty nominal (fun cell => mul N (extras cell))) ?_
  have leading := rejection_quadratic_identity rows nonempty rejected d total
  have reciprocal : Equiv (mul invN N) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  have reduced : Equiv (average rows nonempty (fun cell => mul N (extras cell)))
      (listSum (rows.map extras)) := by
    exact equiv_trans (mul_congr (equiv_refl _) (listSum_map_mul rows N extras))
      (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr reciprocal (equiv_refl _)) (one_mul _)))
  refine add_congr leading (equiv_trans reduced ?_)
  have canceled : Equiv (listSum (rows.map (fun cell => neg (second cell)))) zero := by
    have opposite (xs : List A) : Equiv (listSum (xs.map fun cell => neg (second cell)))
        (neg (listSum (xs.map second))) := by
      induction xs with
      | nil => exact neg_unique zero zero (add_zero zero)
      | cons a rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (equiv_symm (neg_add _ _))
    exact equiv_trans (opposite rows) (equiv_trans (neg_congr (equiv_trans (listSum_map_mul rows D U)
      (equiv_trans (mul_congr (equiv_refl _) (signed_balance rows outgoing incoming balanced)) (mul_zero _))))
      (equiv_symm (neg_unique zero zero (add_zero zero))))
  refine equiv_trans (listSum_map_add rows (fun cell => sub (first cell) (second cell)) third) ?_
  exact add_congr (equiv_trans (listSum_map_add rows first (fun cell => neg (second cell))) (equiv_trans
    (add_congr (listSum_map_mul rows N (fun cell => mul (R cell) (U cell))) canceled) (add_zero _)))
    (listSum_map_mul rows (mul N H) (fun cell => square (U cell)))

/-- The averaged signed cubic at the normalized rejection profile with
one occupied fibre. The exceptional coordinate is `(N-1) delta`,
and each ordinary coordinate is `-delta`. -/
theorem average_single_cubic [DecidableEq A] (cells : List A) (nonempty : 0 < cells.length)
    (nodup : cells.Nodup) (peak : A) (listed : peak ∈ cells)
    (t : A → ConstructiveReal) (delta : ConstructiveReal)
    (atPeak : Equiv (t peak) (mul (rat (Int.ofNat (cells.length - 1))) delta))
    (others : ∀ cell ∈ cells, cell ≠ peak → Equiv (t cell) (neg delta)) :
    let j := rat (Int.ofNat (cells.length - 1))
    Equiv (average cells nonempty (fun cell => mul (cube (t cell)) (rat 1 6)))
      (mul (mul (mul j (sub j one)) (rat 1 6)) (cube delta)) := by
  let j := rat (Int.ofNat (cells.length - 1))
  let size := rat (Int.ofNat cells.length)
  let invSize := rat 1 cells.length nonempty
  let f := fun t => mul (cube t) (rat 1 6)
  have f_congr {x y : ConstructiveReal} (equal : Equiv x y) : Equiv (f x) (f y) :=
    mul_congr (mul_congr equal (mul_congr equal equal)) (equiv_refl _)
  refine equiv_trans (mul_congr (equiv_refl invSize) (sum_one_exception cells nodup peak listed
    (fun cell => f (t cell)) (f (mul j delta)) (f (neg delta)) (f_congr atPeak)
    (fun cell member unlike => f_congr (others cell member unlike)))) ?_
  let p : Expr 2 := .coordinate 0
  let d : Expr 2 := .coordinate 1
  let cub := fun (t : Expr 2) => RationalPolynomial.Expression.mul t (sq t)
  let term := fun (t : Expr 2) => RationalPolynomial.Expression.mul (cub t) (c 2 1 6)
  let coefficient := RationalPolynomial.Expression.mul (.mul p (.sub p (c 2 1))) (c 2 1 6)
  let answer := mul (mul (mul j (sub j one)) (rat 1 6)) (cube delta)
  have expansionRaw : Equiv (add (f (mul j delta)) (mul j (f (sub zero delta))))
      (mul (add j one) answer) :=
    RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (term (.mul p d)) (.mul p (term (.sub (c 2 0) d))))
      (.mul (.add p (c 2 1)) (.mul coefficient (cub d))) (by decide +kernel)
      (fun i => if i.val = 0 then j else delta)
  have sizeEq : Equiv (add j one) size := by
    refine equiv_trans (ofSignedRatio_add _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.add, SignedRatio.one, Nat.mul_one, Int.mul_one, Int.natCast_one]
    simpa only [Int.natCast_add, Int.natCast_one] using
      congrArg (fun m : Nat => (m : Int)) (Nat.sub_add_cancel (show 1 ≤ cells.length from nonempty))
  have invNorm : Equiv (mul invSize size) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  have expansion := equiv_trans (add_congr (equiv_refl (f (mul j delta))) (mul_congr (equiv_refl j)
    (f_congr (equiv_symm (zero_add (neg delta)))))) expansionRaw
  exact equiv_trans (mul_congr (equiv_refl invSize) expansion)
    (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans
      (mul_congr (equiv_trans (mul_congr (equiv_refl _) sizeEq) invNorm) (equiv_refl _)) (one_mul _)))

end Thesis.Probability.ConstructiveReal.EntropyTaylor
