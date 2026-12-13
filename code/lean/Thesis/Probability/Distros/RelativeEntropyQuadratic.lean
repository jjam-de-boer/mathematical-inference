import Thesis.Probability.ConstructiveRealNaturalLog
import Thesis.Probability.ConstructiveRealUniformLogarithm
import Thesis.Probability.EntropyRealProducts
import Thesis.Probability.ConstructiveRealSquareBounds
import Thesis.Probability.ConstructiveRealEntropyTaylor
import Thesis.Probability.ConstructiveRealEntropyVectorConcavity

/-!
# The natural logarithm lies below its tangent at one

The reciprocal derivative decreases in the argument. Effective
partitions integrate the bound on either side of one. A rational
positive floor and a supplied order comparison keep the argument
constructive, including equality at the base point.
-/

namespace Thesis.Probability.ConstructiveReal

/-- The uniform natural-log variation has reciprocal slope, with the
same computed positive-domain modulus as the bit logarithm. -/
def positiveLn_uniformDerivative (floor : PositiveRatio) :
    UniformDerivativeWithin (fun x => LE (ofSignedRatio floor.toSignedRatio) x)
      (fun x admitted => x.positiveLn floor admitted)
      (fun x admitted => x.positiveInverse floor admitted) :=
  ((positiveLog2_uniformDerivative floor).mul_constant lnTwo).slope_congr (fun x hx =>
    let inverse := x.positiveInverse floor hx
    equiv_trans (mul_congr (mul_comm RationalLogSecant.limit inverse) (equiv_refl lnTwo))
      (equiv_trans (mul_assoc inverse RationalLogSecant.limit lnTwo)
        (equiv_trans (mul_congr (equiv_refl inverse) coefficient_mul_lnTwo) (mul_one inverse))))

/-- For an argument no greater than two, the natural log lies below
`x - 1`. The two-sided order premise is directly decidable for
positive rational inputs. The bound includes the exact tangent point. -/
theorem positiveLn_le_sub_one (x : ConstructiveReal) (floor : PositiveRatio)
    (inside : LE (ofSignedRatio floor.toSignedRatio) x) (unitInside : LE (ofSignedRatio floor.toSignedRatio) one)
    (upper : LE x (ofSignedRatio ⟨2,1,by decide⟩)) (side : LE one x ∨ LE x one) :
    LE (x.positiveLn floor inside) (sub x one) := by
  let derivative := positiveLn_uniformDerivative floor
  have invLow (z : ConstructiveReal) (hz : LE (ofSignedRatio floor.toSignedRatio) z) (below : LE z one) :
      LE one (z.positiveInverse floor hz) :=
    (mul_le_mul_positive_iff z floor hz one (z.positiveInverse floor hz)).mp
      ((le_congr (mul_one z) (z.mul_positiveInverse floor hz)).mpr below)
  have invHigh (z : ConstructiveReal) (hz : LE (ofSignedRatio floor.toSignedRatio) z) (above : LE one z) :
      LE (z.positiveInverse floor hz) one :=
    (mul_le_mul_positive_iff z floor hz (z.positiveInverse floor hz) one).mp
      ((le_congr (z.mul_positiveInverse floor hz) (mul_one z)).mpr above)
  rcases side with after | before
  · have width : LE (sub x one) one := by
      have twice : Equiv (add one one) (ofSignedRatio ⟨2,1,by decide⟩) :=
        equiv_trans (ofSignedRatio_add SignedRatio.one SignedRatio.one) ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel))
      have cancel : Equiv (sub (add one one) one) one :=
        equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg one)) (add_zero one))
      exact (le_congr (equiv_refl _) cancel).mp
        (add_le_add ((le_congr (equiv_refl _) twice).mpr upper) (le_refl (neg one)))
    have estimate := derivative.upper_bound one x one after width
      (fun z hz _ => le_trans unitInside hz) (fun z admitted hz _ => invHigh z admitted hz)
    exact (le_congr (equiv_refl _) (equiv_trans
      (add_congr (positiveLn_one floor unitInside) (mul_one _)) (zero_add _))).mp estimate
  · have nonneg : LE zero x := le_trans
        ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr floor.signed_nonnegative)) inside
    have width := interval_width_le_one x one nonneg (le_refl one)
    have estimate := derivative.lower_bound x one one before width
      (fun z hz _ => le_trans inside hz) (fun z admitted _ hz => invLow z admitted hz)
    have reduced : LE (add (x.positiveLn floor inside) (sub one x)) zero :=
      (le_congr (add_congr (equiv_refl _) (mul_one _)) (positiveLn_one floor unitInside)).mp estimate
    have moved := add_le_add reduced (le_refl (neg (sub one x)))
    have cancels (value displacement : ConstructiveReal) :
        Equiv (add (add value displacement) (neg displacement)) value :=
      equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
    have movedRight : Equiv (add zero (neg (sub one x))) (sub x one) := equiv_trans (zero_add _) (equiv_trans (neg_add _ _)
      (equiv_trans (add_congr (equiv_refl _) (neg_neg x)) (add_comm _ _)))
    exact (le_congr (cancels _ _) movedRight).mp moved

end Thesis.Probability.ConstructiveReal

/-!
## A quadratic upper bound for finite relative entropy

The natural-log tangent bound acts on the likelihood ratio. After
normalization, the linear mass changes cancel. Each remaining term
is the squared change divided by the positive reference probability.
-/

namespace Thesis.Probability.Distros

open ConstructiveReal

private def qreal (q : QProb) : ConstructiveReal := ofSignedRatio q.toSignedRatio

private theorem qreal_le {p q : QProb} (comparison : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr comparison)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_mul (p q : QProb) : Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private def inverse (q : QProb) (positive : 0 < q.num) : QProb :=
  ⟨q.den,q.num,positive⟩

private def errorCell (p q : QProb) (positive : 0 < q.num) : ConstructiveReal :=
  let difference := sub (qreal p) (qreal q)
  mul (mul difference difference) (qreal (inverse q positive))

private theorem square_cleanup (x y i : ConstructiveReal) (inv : Equiv (mul y i) one) :
    Equiv (mul x (sub (mul x i) one))
      (add (sub x y) (mul (mul (sub x y) (sub x y)) i)) := by
  let a : RationalPolynomial.Expression 3 := .coordinate 0
  let b : RationalPolynomial.Expression 3 := .coordinate 1
  let c : RationalPolynomial.Expression 3 := .coordinate 2
  let oneP : RationalPolynomial.Expression 3 := .constant SignedRatio.one
  let gap := RationalPolynomial.Expression.sub a b
  let error := RationalPolynomial.Expression.mul (.mul gap gap) c
  let poly := RationalPolynomial.Expression.add gap error
  let correction := RationalPolynomial.Expression.mul (.sub (.add a a) b) (.sub (.mul b c) oneP)
  have rearranged := RationalPolynomial.Expression.equalityCheck_sound_real
    (.mul a (.sub (.mul a c) oneP)) (.add poly correction) (by decide +kernel)
    (fun j => match j.val with | 0 => x | 1 => y | _ => i)
  have vanishes : Equiv (mul (sub (add x x) y) (sub (mul y i) one)) zero :=
    equiv_trans (mul_congr (equiv_refl _) ((sub_equiv_zero_iff _ _).mpr inv)) (mul_zero _)
  exact equiv_trans rearranged (equiv_trans (add_congr (equiv_refl _) vanishes) (add_zero _))

private theorem relative_cell_le (p q : QProb) (qLive : 0 < q.num)
    (cap : QProb.LE p (QProb.scale 2 q)) :
    LE (mul (relativeEntropyTerm p q qLive).interpret lnTwo)
      (add (sub (qreal p) (qreal q)) (errorCell p q qLive)) := by
  by_cases pLive : 0 < p.num
  · let argP : PositiveRatio := ⟨p.num,p.den,pLive,p.den_pos⟩
    let argQ : PositiveRatio := ⟨q.num,q.den,qLive,q.den_pos⟩
    let ratio := argP.mul argQ.inv
    let x := qreal ratio.toQProb
    let floor : PositiveRatio := ⟨1,ratio.den,Nat.zero_lt_one,ratio.den_pos⟩
    have interior : LE (ofSignedRatio floor.toSignedRatio) x := qreal_le
      (QProb.le_of_same_den rfl ratio.num_pos)
    have oneAbove : LE (ofSignedRatio floor.toSignedRatio) one := qreal_le (p := floor.toQProb) (q := QProb.one) (by
      change 1 * 1 ≤ 1 * ratio.den
      simpa only [Nat.one_mul] using ratio.den_pos)
    have ratioCap : LE x (ofSignedRatio ⟨2,1,by decide⟩) := by
      apply qreal_le (q := QProb.ofNat 2)
      change (p.num*q.den)*1 ≤ 2*(p.den*q.num)
      simpa only [QProb.LE,QProb.scale,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cap
    have side : LE one x ∨ LE x one :=
      (Nat.le_total ratio.den ratio.num).imp
        (fun h => qreal_le (p := QProb.one) (q := ratio.toQProb) (by simpa only [QProb.LE,PositiveRatio.toQProb,QProb.one,Nat.one_mul,Nat.mul_one] using h))
        (fun h => qreal_le (p := ratio.toQProb) (q := QProb.one) (by simpa only [QProb.LE,PositiveRatio.toQProb,QProb.one,Nat.one_mul,Nat.mul_one] using h))
    have tangent := positiveLn_le_sub_one x floor interior oneAbove ratioCap side
    have value : Equiv (mul (relativeEntropyTerm p q qLive).interpret lnTwo)
        (mul (qreal p) (x.positiveLn floor interior)) := by
      refine equiv_trans (mul_congr (relativeEntropyTerm_interpret_mul p q pLive qLive) (equiv_refl _)) ?_
      refine equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl _) ?_)
      exact mul_congr (equiv_trans (equiv_symm (rationalLog2_divide argP argQ))
        (equiv_symm (positiveLog2_ofPositiveRatio ratio floor interior))) (equiv_refl _)
    have ratioProduct : Equiv x (mul (qreal p) (qreal (inverse q qLive))) :=
      equiv_symm (qreal_mul p (inverse q qLive))
    have unit : Equiv (mul (qreal q) (qreal (inverse q qLive))) one :=
      equiv_trans (qreal_mul _ _) (qreal_equiv (p := QProb.mul q (inverse q qLive)) (q := QProb.one) (by
        change q.num * q.den * 1 = 1 * (q.den*q.num)
        simp only [Nat.mul_one,Nat.mul_comm]))
    have expanded := equiv_trans (mul_congr (equiv_refl (qreal p))
      (add_congr ratioProduct (equiv_refl (neg one)))) (square_cleanup (qreal p) (qreal q) _ unit)
    exact (le_congr (equiv_symm value) expanded).mp
      (mul_le_mul_nonnegative (qreal_le (QProb.zero_le p)) tangent)
  · have noMass := Nat.eq_zero_of_not_pos pLive
    have z : Equiv (qreal p) zero := qreal_equiv (p := p) (q := QProb.zero) (by
      change p.num*1 = 0*p.den
      simp only [noMass,Nat.zero_mul])
    have unit : Equiv (mul (qreal q) (qreal (inverse q qLive))) one :=
      equiv_trans (qreal_mul _ _) (qreal_equiv (p := QProb.mul q (inverse q qLive)) (q := QProb.one) (by
        change q.num * q.den * 1 = 1 * (q.den*q.num)
        simp only [Nat.mul_one,Nat.mul_comm]))
    have recover := square_cleanup (qreal p) (qreal q) _ unit
    have rhs : Equiv zero (add (sub (qreal p) (qreal q)) (errorCell p q qLive)) :=
      equiv_trans (equiv_symm (equiv_trans (mul_congr z (equiv_refl _)) (zero_mul _))) recover
    rw [relativeEntropyTerm_zero_num _ _ _ noMass]
    exact (le_congr (equiv_symm (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))) rhs).mp (le_refl _)

private theorem qreal_add (p q : QProb) : Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem listSum_neg (xs : List ConstructiveReal) :
    Equiv (listSum (xs.map neg)) (neg (listSum xs)) := by
  induction xs with
  | nil => exact equiv_symm (ofSignedRatio_neg SignedRatio.zero)
  | cons z rest ih =>
    exact equiv_trans (add_congr (equiv_refl (neg z)) ih) (equiv_symm (neg_add z (listSum rest)))

set_option maxHeartbeats 1000000 in
/-- Finite KL in natural units has an explicit common quadratic upper
bound. A rational floor on reference probabilities gives the stated
inverse bound. The observed probabilities may vanish, and the same
estimate works for any recorded presentation of either law. -/
theorem Distro.relativeEntropy_natural_le_quadratic [DecidableEq A] (μ reference : Distro A)
    (grid : EntropyGrid A) (observed : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (supported : reference.AlmostSurely (fun z => z ∈ grid.cells)) (positive : reference.GridPositive grid)
    (radius : QProb) (inverseBound : Nat)
    (bounded : ∀ z ∈ grid.cells, QProb.LE (μ.pmf z) (QProb.scale 2 (reference.pmf z)))
    (inverseSmall : ∀ z ∈ grid.cells, (reference.pmf z).den ≤ inverseBound*(reference.pmf z).num)
    (close : ∀ z ∈ grid.cells,
      QProb.LE (μ.pmf z) (QProb.add (reference.pmf z) radius) ∧
      QProb.LE (reference.pmf z) (QProb.add (μ.pmf z) radius)) :
    LE (mul (μ.relativeEntropy reference grid observed supported positive).interpret lnTwo)
      (qreal (QProb.scale (grid.cells.length*inverseBound) (QProb.mul radius radius))) := by
  let cells := grid.cells.attach
  let cellRel := fun z : {z // z ∈ grid.cells} => relativeEntropyTerm (μ.pmf z.val) (reference.pmf z.val)
    (positive z.val z.property)
  let d := fun z : {z // z ∈ grid.cells} => sub (qreal (μ.pmf z.val)) (qreal (reference.pmf z.val))
  let C := qreal (QProb.scale inverseBound (QProb.mul radius radius))
  have normalization (ρ : Distro A) (support : ρ.AlmostSurely (fun z => z ∈ grid.cells)) :
      Equiv (listSum (cells.map fun z => qreal (ρ.pmf z.val))) one := by
    dsimp only [cells]
    rw [List.attach_map_val (f := fun z => qreal (ρ.pmf z))]
    have rational := EntropyTaylor.listSum_of_qprob (grid.cells.map ρ.pmf)
    rw [List.map_map] at rational
    exact equiv_trans rational (qreal_equiv (ρ.pmf_grid_normalization grid support))
  have displacements : Equiv (listSum (cells.map d)) zero := by
    have split := listSum_map_add cells (fun z => qreal (μ.pmf z.val)) (fun z => neg (qreal (reference.pmf z.val)))
    have negated := listSum_neg (cells.map (fun z => qreal (reference.pmf z.val)))
    rw [List.map_map] at negated
    exact equiv_trans split (equiv_trans (add_congr (normalization μ observed)
      (equiv_trans negated (neg_congr (normalization reference supported)))) (add_neg one))
  have each (z : {z // z ∈ grid.cells}) (_ : z ∈ cells) :
      LE (mul (cellRel z).interpret lnTwo) (add (d z) C) := by
    let x := μ.pmf z.val
    let y := reference.pmf z.val
    have qClose := close z.val z.property
    have nearby : Within radius (qreal y) (qreal x) :=
      ⟨(le_congr (equiv_refl _) (equiv_symm (qreal_add x radius))).mp (qreal_le qClose.2),
       (le_congr (equiv_refl _) (equiv_symm (qreal_add y radius))).mp (qreal_le qClose.1)⟩
    let qLive := positive z.val z.property
    have inv : LE (qreal (inverse y qLive)) (qreal (QProb.ofNat inverseBound)) :=
      qreal_le (by simpa only [QProb.LE,QProb.ofNat,inverse,Nat.mul_one] using inverseSmall z.val z.property)
    have product := mul_le_mul (within_square nearby) inv (square_nonnegative (d z))
      (qreal_le (QProb.zero_le _))
    have reduced : Equiv (mul (qreal (QProb.mul radius radius)) (qreal (QProb.ofNat inverseBound))) C := by
      exact equiv_trans (qreal_mul _ _) (qreal_equiv (p := QProb.mul (QProb.mul radius radius) (QProb.ofNat inverseBound)) (q := QProb.scale inverseBound (QProb.mul radius radius)) (by
        change ((radius.num*radius.num)*inverseBound)*(radius.den*radius.den) =
          (inverseBound*(radius.num*radius.num))*((radius.den*radius.den)*1)
        simp only [Nat.mul_one,Nat.mul_comm]))
    have compare : LE (errorCell x y qLive) C :=
      (le_congr (equiv_refl _) reduced).mp product
    exact le_trans (relative_cell_le x y qLive (bounded z.val z.property)) (add_le_add (le_refl _) compare)
  have terms := listSum_map_mono cells (fun z => mul (cellRel z).interpret lnTwo) (fun z => add (d z) C) each
  have asList := ExactLog.interpret_listSum (cells.map cellRel)
  rw [List.map_map] at asList
  have distributed := listSum_mul (cells.map (fun z => (cellRel z).interpret)) lnTwo
  rw [List.map_map] at distributed
  have leftEq := equiv_trans (mul_congr asList (equiv_refl _)) distributed
  have lengthEq : cells.length = grid.cells.length := List.length_attach
  have exactC : Equiv (mul (ofSignedRatio (QProb.ofNat cells.length).toSignedRatio) C)
      (qreal (QProb.scale (grid.cells.length*inverseBound) (QProb.mul radius radius))) := by
    refine equiv_trans (qreal_mul (QProb.ofNat cells.length) (QProb.scale inverseBound (QProb.mul radius radius))) (qreal_equiv ?_)
    change (cells.length*(inverseBound*(radius.num*radius.num)))*(radius.den*radius.den) =
      ((grid.cells.length*inverseBound)*(radius.num*radius.num))*(1*(radius.den*radius.den))
    rw [lengthEq,Nat.one_mul]
    ac_rfl
  have const : Equiv (listSum (cells.map (fun _ => C)))
      (qreal (QProb.scale (grid.cells.length*inverseBound) (QProb.mul radius radius))) :=
    equiv_trans (EntropyTaylor.listSum_const cells C) exactC
  have rightEq := equiv_trans (listSum_map_add cells d (fun _ => C))
    (equiv_trans (add_congr displacements const) (zero_add _))
  exact (le_congr (equiv_symm leftEq) rightEq).mp terms

end Thesis.Probability.Distros
