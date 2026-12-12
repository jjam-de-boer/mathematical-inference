import Thesis.Probability.ConstructiveRealEntropyQuadratic
import Thesis.Probability.Distros.ConditionalInformation

/-!
Evaluate the entropy polynomial on a displaced uniform law and on a
centered rejection ledger. The latter equality retains the entire
second moment and can therefore detect concentration of rejection.
-/

namespace Thesis.Probability.ConstructiveReal.EntropyTaylor

open ConstructiveReal Distros

private def rational (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : ConstructiveReal :=
  ofSignedRatio ⟨num, den, positive⟩

private def half := rational 1 2
private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)

private abbrev Expr := RationalPolynomial.Expression
private def c (n : Nat) (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : Expr n :=
  .constant ⟨num, den, positive⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x

/-- Sum a constant list with exactly one declared exceptional cell. -/
theorem sum_one_exception [DecidableEq A] (cells : List A) (distinct : cells.Nodup) (favoured : A)
    (listed : favoured ∈ cells) (term : A → ConstructiveReal) (atFavoured ordinary : ConstructiveReal)
    (first : Equiv (term favoured) atFavoured)
    (rest : ∀ cell ∈ cells, cell ≠ favoured → Equiv (term cell) ordinary) :
    Equiv (listSum (cells.map term))
      (add atFavoured (mul (rational (Int.ofNat (cells.length - 1))) ordinary)) := by
  induction cells with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons head tail ih =>
    have nodup := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp listed with same | later
    · subst head
      have separated : Equiv (listSum (tail.map term)) (mul (rational (Int.ofNat tail.length)) ordinary) :=
        equiv_trans (listSum_map_congr tail term (fun _ => ordinary) (fun cell member =>
          rest cell (.tail _ member) (fun h => nodup.1 (h ▸ member)))) (listSum_const tail ordinary)
      change Equiv (add (term favoured) (listSum (tail.map term)))
        (add atFavoured (mul (rational (Int.ofNat ((favoured :: tail).length - 1))) ordinary))
      rw [List.length_cons, Nat.add_sub_cancel]
      exact add_congr first separated
    · have h : head ≠ favoured := fun same => nodup.1 (same.symm ▸ later)
      have tailSum := ih nodup.2 later (fun cell member => rest cell (.tail _ member))
      change Equiv (add (term head) (listSum (tail.map term))) _
      refine equiv_trans (add_congr (rest head (.head _) h) tailSum) ?_
      refine equiv_trans (add_comm _ _) (equiv_trans (add_assoc _ _ _) (add_congr (equiv_refl _) ?_))
      have succCount : Equiv (add (rational (Int.ofNat (tail.length - 1))) one)
          (rational (Int.ofNat ((head :: tail).length - 1))) := by
        have tailPos := List.length_pos_of_mem later
        refine equiv_trans (ofSignedRatio_add _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
        simp only [SignedRatio.Equiv, SignedRatio.add, SignedRatio.one, List.length_cons,
          Nat.add_sub_cancel, Int.natCast_one, Nat.mul_one, Int.mul_one]
        simpa only [Int.natCast_add, Int.natCast_one] using
          (congrArg (fun m : Nat => (m : Int)) (Nat.sub_add_cancel (show 1 ≤ tail.length from tailPos)))
      exact equiv_trans (add_congr (equiv_refl _) (equiv_symm (one_mul _)))
        (equiv_trans (equiv_symm (add_mul _ _ _)) (mul_congr succCount (equiv_refl _)))

set_option maxHeartbeats 1000000 in
/-- The Taylor polynomial when all displacement toward a nonuniform
law comes from adding one cell of mass `delta` to a uniformly thinned
law. In normalized coordinates the exceptional displacement is
`(N-1) delta` and every other displacement is `-delta`. -/
theorem uniformTaylor_single_deviation [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A) (favoured : A) (listed : favoured ∈ grid.cells)
    (delta : ConstructiveReal)
    (high : Equiv (normalizedDeviation grid.cells.length (law.pmf favoured))
      (mul (rational (Int.ofNat (grid.cells.length - 1))) delta))
    (others : ∀ cell ∈ grid.cells, cell ≠ favoured →
      Equiv (normalizedDeviation grid.cells.length (law.pmf cell)) (neg delta)) :
    let j := rational (Int.ofNat (grid.cells.length - 1))
    Equiv (uniformTaylor grid nonempty law) (sub (mul (mul j half) (square delta))
      (mul (mul (mul j (sub j one)) (rational 1 6)) (cube delta))) := by
  let j := rational (Int.ofNat (grid.cells.length - 1))
  let size := rational (Int.ofNat grid.cells.length)
  let invSize := rational 1 grid.cells.length nonempty
  let f := fun t => sub (mul (square t) half) (mul (cube t) (rational 1 6))
  have f_congr {x y : ConstructiveReal} (equal : Equiv x y) : Equiv (f x) (f y) :=
    add_congr (mul_congr (mul_congr equal equal) (equiv_refl _))
      (neg_congr (mul_congr (mul_congr equal (mul_congr equal equal)) (equiv_refl _)))
  refine equiv_trans (mul_congr (equiv_refl invSize) (sum_one_exception grid.cells grid.distinct favoured listed
    (fun cell => f (normalizedDeviation grid.cells.length (law.pmf cell))) (f (mul j delta)) (f (neg delta))
    (f_congr high) (fun cell member unlike => f_congr (others cell member unlike)))) ?_
  let p : Expr 2 := .coordinate 0
  let d : Expr 2 := .coordinate 1
  let sixth := c 2 1 6
  let qu := fun (t : Expr 2) => RationalPolynomial.Expression.mul (sq t) (c 2 1 2)
  let cub := fun (t : Expr 2) => RationalPolynomial.Expression.mul t (sq t)
  let expr := fun (t : Expr 2) => RationalPolynomial.Expression.sub (qu t) (.mul (cub t) sixth)
  let quad := RationalPolynomial.Expression.mul (.mul p (c 2 1 2)) (sq d)
  let third := RationalPolynomial.Expression.mul (.mul (.mul p (.sub p (c 2 1))) sixth) (cub d)
  let answer := sub (mul (mul j half) (square delta))
    (mul (mul (mul j (sub j one)) (rational 1 6)) (cube delta))
  have expansionRaw : Equiv (add (f (mul j delta)) (mul j (f (sub zero delta))))
      (mul (add j one) answer) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.add (expr (.mul p d)) (.mul p (expr (.sub (c 2 0) d))))
      (.mul (.add p (c 2 1)) (.sub quad third)) (by decide +kernel) (fun i => if i.val = 0 then j else delta)
  have sizeEq : Equiv (add j one) size := by
    refine equiv_trans (ofSignedRatio_add _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.add, SignedRatio.one, Nat.mul_one, Int.mul_one, Int.natCast_one]
    simpa only [Int.natCast_add, Int.natCast_one] using
          (congrArg (fun m : Nat => (m : Int)) (Nat.sub_add_cancel (show 1 ≤ grid.cells.length from nonempty)))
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

set_option maxHeartbeats 1000000 in
/-- The nominal entropy quadratic when the accepted masses are equal
and the rejected masses are assigned to individual cells. Since their
sum is `delta`, centering subtracts exactly `delta²/2` from the scaled
second moment. The equality retains the whole second moment so it can
also measure concentration of the rejection ledger. -/
theorem rejection_quadratic_identity (cells : List A) (nonempty : 0 < cells.length)
    (rejected : A → QProb) (delta : QProb)
    (accounted : QProb.Equiv (QProb.listSum (cells.map rejected)) delta) :
    let N := rational (Int.ofNat cells.length)
    let d := ofSignedRatio delta.toSignedRatio
    let r := fun cell => ofSignedRatio (rejected cell).toSignedRatio
    Equiv (average cells nonempty (fun cell => mul (square (sub (mul N (r cell)) d)) half))
      (sub (mul (mul N half) (listSum (cells.map fun cell => square (r cell)))) (mul (square d) half)) := by
  let N := rational (Int.ofNat cells.length)
  let d := ofSignedRatio delta.toSignedRatio
  let r := fun cell => ofSignedRatio (rejected cell).toSignedRatio
  let inverse := rational 1 cells.length nonempty
  let A := mul (square N) half
  let B := sub zero (mul N d)
  let C := mul (square d) half
  let squares := listSum (cells.map fun cell => square (r cell))
  have row (x : ConstructiveReal) :
      Equiv (mul (square (sub (mul N x) d)) half)
        (add (mul A (square x)) (add (mul B x) C)) := by
    let u : Expr 3 := .coordinate 0
    let v : Expr 3 := .coordinate 1
    let t : Expr 3 := .coordinate 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul (sq (.sub (.mul u t) v)) (c 3 1 2))
      (.add (.mul (.mul (sq u) (c 3 1 2)) (sq t)) (.add (.mul (.sub (c 3 0) (.mul u v)) t) (.mul (sq v) (c 3 1 2))))
      (by decide +kernel) (fun i => if i.val = 0 then N else if i.val = 1 then d else x)
  have matched : Equiv (listSum (cells.map r)) d := by
    have left := listSum_of_qprob (cells.map rejected)
    rw [List.map_map] at left
    exact equiv_trans left ((ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr accounted))
  have split : Equiv (listSum (cells.map fun cell => mul (square (sub (mul N (r cell)) d)) half))
      (add (mul A squares) (add (mul B d) (mul N C))) := by
    have sqDist := mul_listSum A (cells.map fun cell => square (r cell))
    have move := mul_listSum B (cells.map r)
    rw [List.map_map] at sqDist move
    refine equiv_trans (listSum_map_congr cells _ _ (fun cell _ => row (r cell))) ?_
    refine equiv_trans (listSum_map_add cells (fun cell => mul A (square (r cell)))
      (fun cell => add (mul B (r cell)) C)) ?_
    exact add_congr (equiv_symm sqDist) (equiv_trans
      (listSum_map_add cells (fun cell => mul B (r cell)) (fun _ => C))
      (add_congr (equiv_trans (equiv_symm move) (mul_congr (equiv_refl _) matched)) (listSum_const cells C)))
  have factor : Equiv (add (mul A squares) (add (mul B d) (mul N C)))
      (mul N (sub (mul (mul N half) squares) (mul (square d) half))) := by
    let u : Expr 3 := .coordinate 0
    let v : Expr 3 := .coordinate 1
    let s : Expr 3 := .coordinate 2
    let h := c 3 1 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (.mul (sq u) h) s) (.add (.mul (.sub (c 3 0) (.mul u v)) v) (.mul u (.mul (sq v) h))))
      (.mul u (.sub (.mul (.mul u h) s) (.mul (sq v) h)))
      (by decide +kernel) (fun i => if i.val = 0 then N else if i.val = 1 then d else squares)
  have invNorm : Equiv (mul inverse N) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  exact equiv_trans (mul_congr (equiv_refl inverse) (equiv_trans split factor))
    (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr invNorm (equiv_refl _)) (one_mul _)))

/-- The second moment of any nonnegative rejection ledger whose total is
`delta` is bounded by `delta²`. It is attained when one cell carries
the entire ledger. -/
theorem rejection_second_moment_bound (cells : List A) (rejected : A → QProb) (delta : QProb)
    (accounted : QProb.Equiv (QProb.listSum (cells.map rejected)) delta) :
    let d := ofSignedRatio delta.toSignedRatio
    let r := fun cell => ofSignedRatio (rejected cell).toSignedRatio
    LE (listSum (cells.map fun cell => square (r cell))) (square d) := by
  let d := ofSignedRatio delta.toSignedRatio
  let r := fun cell => ofSignedRatio (rejected cell).toSignedRatio
  have point (cell : A) (listed : cell ∈ cells) : LE (square (r cell)) (mul d (r cell)) := by
    have small := QProb.le_congr (QProb.equiv_refl _) accounted
      (QProb.le_listSum_of_mem (cells.map rejected) (List.mem_map_of_mem listed))
    have realSmall : LE (r cell) d :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr small)
    have nonneg : LE zero (r cell) :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le _))
    exact mul_le_mul_nonnegative_right nonneg realSmall
  have total : Equiv (listSum (cells.map r)) d := by
    have same := listSum_of_qprob (cells.map rejected)
    rw [List.map_map] at same
    exact equiv_trans same ((ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr accounted))
  have factor := mul_listSum d (cells.map r)
  rw [List.map_map] at factor
  exact (le_congr (equiv_refl _) (equiv_trans (equiv_symm factor) (mul_congr (equiv_refl _) total))).mp
    (listSum_map_mono cells _ _ point)

end Thesis.Probability.ConstructiveReal.EntropyTaylor
