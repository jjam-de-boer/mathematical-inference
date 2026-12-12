import Thesis.Probability.Distros.SharedSeedTwoBit
import Thesis.Probability.ConstructiveRealEntropyTaylorMoments

/-!
The exact two-bit optimum on its positive-cost branch uses the seed
mass `1/(2a)`, where `a` is acceptance. Put `delta=1-a` and
`u=delta/a`. The two normalized cell deviations are `u` and `-u`,
so the entropy polynomial is exactly `u²/2`. Substituting
`delta=(1-delta)u` gives the natural cubic coefficient one.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open ConstructiveReal

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def rat (num : Int) (den : Nat := 1) (pos : 0 < den := by decide) : ConstructiveReal :=
  ofSignedRatio ⟨num,den,pos⟩

private def sq (x : ConstructiveReal) := mul x x
private def cb (x : ConstructiveReal) := mul x (sq x)

private abbrev Expr := RationalPolynomial.Expression
private def c (n : Nat) (num : Int) (den : Nat := 1) (pos : 0 < den := by decide) : Expr n :=
  .constant ⟨num,den,pos⟩
private def s {n : Nat} (x : Expr n) : Expr n := .mul x x
private def cu {n : Nat} (x : Expr n) : Expr n := .mul x (s x)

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

private theorem natural_twoBitPolynomial (d u : ConstructiveReal) (rel : Equiv d (mul (sub one d) u)) :
    Equiv (mul (sq u) (rat 1 2))
      (add (add (mul (sq d) (rat 1 2)) (cb d)) (mul (mul (sq u) (sq d)) (sub (rat 3 2) d))) := by
  let v : Expr 2 := .coordinate 0
  let w : Expr 2 := .coordinate 1
  let x := RationalPolynomial.Expression.mul (.sub (c 2 1) v) w
  let h := c 2 1 2
  let y := RationalPolynomial.Expression.add (.mul (s x) h) (.mul (s x) v)
  have expanded : Equiv (mul (sq u) (rat 1 2))
      (add (add (mul (sq (mul (sub one d) u)) (rat 1 2)) (mul (sq (mul (sub one d) u)) d))
        (mul (mul (sq u) (sq d)) (sub (rat 3 2) d))) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.mul (s w) h)
      (.add y (.mul (.mul (s w) (s v)) (.sub (c 2 3 2) v)))
      (by decide +kernel) (fun i => if i.val = 0 then d else u)
  have same := mul_congr (equiv_symm rel) (equiv_symm rel)
  exact equiv_trans expanded (add_congr (add_congr (mul_congr same (equiv_refl _))
    (equiv_trans (mul_congr same (equiv_refl _)) (mul_comm _ _))) (equiv_refl _))

set_option maxHeartbeats 1500000 in
/-- The actual, attained two-bit frontier has the proposed cubic
coefficient. On the explicit upper quarter the error in natural
units lies between zero and `38 (1-a)^4`. -/
theorem twoBitFrontier_taylor (rate : QProb) (positive : 0 < rate.num) (unit : QProb.LE rate QProb.one)
    (small : QProb.LE (otherMass rate) ⟨1,4,by decide⟩) :
    let d := qreal (otherMass rate)
    let target := add (mul (sq d) (rat 1 2)) (cb d)
    let gap := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat 2 (by decide)))
      (twoBitFrontier rate positive)).interpret lnTwo
    LE target gap ∧ LE gap (add target (mul (rat 38) (sq (sq d)))) := by
  let delta := otherMass rate
  let qu : QProb := ⟨delta.num,rate.num,positive⟩
  let u := qreal qu
  let d := qreal delta
  let r := qreal (QProb.mul ⟨1,2,by decide⟩ qu)
  let heavy := twoBitCap rate positive
  have partition := Nat.sub_add_cancel (num_le_den unit)
  have lowerRate : QProb.LE half rate := by
    change 1*rate.den ≤ rate.num*2
    change (rate.den-rate.num)*4 ≤ 1*rate.den at small
    omega
  have notLow : ¬ QProb.LE rate half := by
    intro low
    change rate.num*2 ≤ 1*rate.den at low
    change (rate.den-rate.num)*4 ≤ 1*rate.den at small
    have dpos := rate.den_pos
    omega
  have hunit := twoBitCap_bounded rate positive lowerRate
  let p := bitLaw heavy hunit
  have ptrue := bitLaw_pmf_true heavy hunit
  have pfalse := bitLaw_pmf_false heavy hunit
  have uBound : QProb.LE qu (QProb.scale 2 delta) := by
    change delta.num*rate.den ≤ (2*delta.num)*rate.num
    have mono := Nat.mul_le_mul_left delta.num lowerRate
    simpa only [QProb.LE, half, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mono
  have rBound : QProb.LE (QProb.mul ⟨1,2,by decide⟩ qu) delta := by
    change (1*delta.num)*rate.den ≤ delta.num*(2*rate.num)
    have mono := Nat.mul_le_mul_left delta.num lowerRate
    simpa only [QProb.LE, half, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mono
  let err := QProb.mul ⟨1,2,by decide⟩ qu
  have heavyPlus : QProb.Equiv (QProb.add half err) heavy := by
    change (1*(2*rate.num) + (1*delta.num)*2) * (2*rate.num) = rate.den*(2*(2*rate.num))
    have normalized : 1*(2*rate.num) + (1*delta.num)*2 = rate.den*2 := by
      change 1*(2*rate.num) + (1*(rate.den-rate.num))*2 = rate.den*2
      omega
    rw [normalized, Nat.mul_assoc]
  have lightPlus : QProb.Equiv (QProb.add (otherMass heavy) err) half := by
    change (((2*rate.num-rate.den)*(2*rate.num) + (1*delta.num)*(2*rate.num))*2) =
      1*((2*rate.num)*(2*rate.num))
    rw [← Nat.add_mul, Nat.one_mul, Nat.one_mul]
    have count : (2*rate.num-rate.den) + delta.num = rate.num := by
      change (2*rate.num-rate.den)+(rate.den-rate.num) = rate.num
      have m := lowerRate
      change 1*rate.den ≤ rate.num*2 at m
      omega
    rw [count]
    ac_rfl
  have close (bit : Bool) (_ : bit ∈ bitGrid.cells) :
      QProb.LE (p.pmf bit) (QProb.add ⟨1,bitGrid.cells.length,by decide⟩ err) ∧
        QProb.LE ⟨1,bitGrid.cells.length,by decide⟩ (QProb.add (p.pmf bit) err) := by
    cases bit
    · have bounded : QProb.LE (otherMass heavy) half :=
        QProb.le_congr (QProb.equiv_refl _) lightPlus (QProb.le_add_left _ _)
      exact ⟨QProb.le_congr (QProb.equiv_symm pfalse) (QProb.equiv_refl _)
        (QProb.le_trans bounded (QProb.le_add_left _ _)),
        QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.equiv_trans
          (QProb.add_congr pfalse (QProb.equiv_refl _)) lightPlus)) (QProb.le_refl _)⟩
    · exact ⟨QProb.le_congr (QProb.equiv_symm ptrue) (QProb.equiv_symm heavyPlus) (QProb.le_refl _),
        QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_congr ptrue (QProb.equiv_refl _)))
          (QProb.le_trans (half_le_twoBitCap rate positive unit) (QProb.le_add_left _ _))⟩
  have support : p.AlmostSurely (fun bit => bit ∈ bitGrid.cells) := fun atom _ _ => by cases atom.1 <;> decide
  have errEq : QProb.Equiv (QProb.mul ⟨bitGrid.cells.length,2,by decide⟩ err) err := by
    change (2*err.num)*err.den = err.num*(2*err.den)
    ac_rfl
  have taylor := EntropyTaylor.uniformTaylor_bounds_of_mass_error bitGrid (by decide) p support err
    (QProb.le_congr (QProb.equiv_symm errEq) (QProb.equiv_refl _) (QProb.le_trans rBound small)) close
  have normalized (m : QProb) :
      Equiv (EntropyTaylor.normalizedDeviation 2 m)
        (sub (mul (qreal (QProb.ofNat 2)) (qreal m)) one) := EntropyTaylor.normalizedDeviation_formula 2 m
  have twoHeavy : QProb.Equiv (QProb.mul (QProb.ofNat 2) heavy) (QProb.add QProb.one qu) := by
    change (2*rate.den)*(1*qu.den) = (1*qu.den+qu.num*1)*(1*(2*rate.num))
    have total : 1*qu.den+qu.num*1 = rate.den := by
      change 1*rate.num+(rate.den-rate.num)*1 = rate.den
      omega
    rw [total]
    simp only [qu, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have twoLight : QProb.Equiv (QProb.add (QProb.mul (QProb.ofNat 2) (otherMass heavy)) qu) QProb.one := by
    change ((2*(2*rate.num-rate.den))*rate.num+delta.num*(1*(2*rate.num)))*1 = 1*((1*(2*rate.num))*rate.num)
    have order := lowerRate
    change 1*rate.den ≤ rate.num*2 at order
    simp only [Nat.one_mul, Nat.mul_one]
    have count : (2*rate.num-rate.den)+delta.num = rate.num := by
      change (2*rate.num-rate.den)+(rate.den-rate.num) = rate.num
      omega
    calc
      _ = (2*((2*rate.num-rate.den)+delta.num))*rate.num := by
        simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
      _ = _ := by rw [count]
  have high : Equiv (EntropyTaylor.normalizedDeviation bitGrid.cells.length (p.pmf true)) (mul one u) := by
    refine equiv_trans (normalized _) (equiv_trans (add_congr (equiv_trans (qreal_mul _ _)
      (equiv_trans (qreal_equiv (QProb.mul_congr (QProb.equiv_refl _) ptrue)) (equiv_trans
        (qreal_equiv twoHeavy) (equiv_symm (qreal_add _ _))))) (equiv_refl _)) ?_)
    exact equiv_trans (add_sub_cancel one u) (equiv_symm (one_mul _))
  have low : Equiv (EntropyTaylor.normalizedDeviation bitGrid.cells.length (p.pmf false)) (neg u) := by
    have decompose : Equiv (add (mul (qreal (QProb.ofNat 2)) (qreal (p.pmf false))) u) one := by
      refine equiv_trans (add_congr (equiv_trans (qreal_mul _ _)
        (qreal_equiv (QProb.mul_congr (QProb.equiv_refl _) pfalse))) (equiv_refl _)) ?_
      exact equiv_trans (qreal_add _ _) (qreal_equiv twoLight)
    have cellEq : Equiv (mul (qreal (QProb.ofNat 2)) (qreal (p.pmf false))) (sub one u) := by
      refine equiv_symm (equiv_trans (add_congr (equiv_symm decompose) (equiv_refl _)) ?_)
      exact equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
    exact equiv_trans (normalized _) (equiv_trans (add_congr cellEq (equiv_refl _)) (add_sub_cancel one (neg u)))
  have polynomial := EntropyTaylor.uniformTaylor_single_deviation bitGrid (by decide) p true (by decide) u high
    (fun bit _ unlike => by
      cases bit
      · exact low
      · exact False.elim (unlike rfl))
  have simplified : Equiv (EntropyTaylor.uniformTaylor bitGrid (by decide) p) (mul (sq u) (rat 1 2)) := by
    refine equiv_trans polynomial ?_
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.mul (.mul (c 1 1) (c 1 1 2)) (s v)) (.mul
        (.mul (.mul (c 1 1) (.sub (c 1 1) (c 1 1))) (c 1 1 6)) (cu v)))
      (.mul (s v) (c 1 1 2)) (by decide +kernel) (fun _ => u)
  have frontierSame : ExactLog.Equiv (p.entropy bitGrid support) (twoBitFrontier rate positive) := by
    rw [twoBitFrontier, if_neg notLow]
    exact bitLaw_entropy heavy hunit
  let logTwo := ExactLog.log (PositiveRatio.ofNat 2 (by decide))
  have sameGap : Equiv (mul (ExactLog.sub logTwo (p.entropy bitGrid support)).interpret lnTwo)
      (mul (ExactLog.sub logTwo (twoBitFrontier rate positive)).interpret lnTwo) :=
    mul_congr (ExactLog.interpret_congr (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.neg_congr frontierSame))) (equiv_refl lnTwo)

  have radiusSame : Equiv (EntropyTaylor.scaledCell bitGrid.cells.length err) r := qreal_equiv errEq
  have sameError : Equiv
      (mul (EntropyTaylor.scaledCell bitGrid.cells.length err)
        (mul (EntropyTaylor.scaledCell bitGrid.cells.length err)
          (mul (rat 32) (sq (EntropyTaylor.scaledCell bitGrid.cells.length err)))))
      (mul (rat 32) (sq (sq r))) := by
    refine equiv_trans (mul_congr radiusSame (mul_congr radiusSame
      (mul_congr (equiv_refl _) (mul_congr radiusSame radiusSame)))) ?_
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul v (.mul v (.mul (c 1 32) (s v))))
      (.mul (c 1 32) (s (s v))) (by decide +kernel) (fun _ => r)
  have coarse : LE (mul (rat 32) (sq (sq r))) (mul (rat 32) (sq (sq d))) :=
    mul_le_mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat 32)))
      (square_le_square (square_nonnegative r) (square_le_square (qreal_le (QProb.zero_le err)) (qreal_le rBound)))
  let target := add (mul (sq d) (rat 1 2)) (cb d)
  let remainder := mul (mul (sq u) (sq d)) (sub (rat 3 2) d)
  have exactRatio : Equiv d (mul (sub one d) u) := by
    have rateUnit : QProb.Equiv (QProb.add rate delta) QProb.one := by
      change (rate.num*rate.den+(rate.den-rate.num)*rate.den)*1 = 1*(rate.den*rate.den)
      rw [← Nat.add_mul, Nat.add_comm rate.num, partition]
      simp only [Nat.one_mul, Nat.mul_one]
    have diff : Equiv (sub one d) (qreal rate) := by
      refine equiv_trans (add_congr (equiv_symm (equiv_trans (qreal_add _ _) (qreal_equiv rateUnit))) (equiv_refl _)) ?_
      exact equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
    have ratio : QProb.Equiv (QProb.mul rate qu) delta := by
      change (rate.num*delta.num)*rate.den = delta.num*(rate.den*rate.num)
      ac_rfl
    exact equiv_symm (equiv_trans (mul_congr diff (equiv_refl _)) (equiv_trans (qreal_mul _ _) (qreal_equiv ratio)))
  have taylorValue := equiv_trans simplified (natural_twoBitPolynomial d u exactRatio)
  have dsmall : LE d (rat 3 2) := qreal_le (QProb.le_trans small (by decide : QProb.LE ⟨1,4,by decide⟩ ⟨3,2,by decide⟩))
  have ge := mul_nonnegative (mul_nonnegative (square_nonnegative u) (square_nonnegative d))
      ((zero_le_sub_iff _ _).mpr dsmall)
  have below := le_trans ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl target) ge))
    ((le_congr taylorValue sameGap).mp taylor.1)
  have scaledU : LE u (mul (rat 2) d) := by
    have same : Equiv (mul (rat 2) d) (qreal (QProb.scale 2 delta)) :=
      equiv_trans (qreal_mul (QProb.ofNat 2) delta) (qreal_equiv (by simp [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat]))
    exact (le_congr (equiv_refl _) (equiv_symm same)).mp (qreal_le uBound)
  have reduce : LE (sub (rat 3 2) d) (rat 3 2) :=
    (le_congr (equiv_refl _) (add_zero _)).mp (add_le_add (le_refl _) ((neg_le_neg_iff _ _).mpr (qreal_le (QProb.zero_le delta))))
  have upperRem := mul_le_mul (mul_le_mul_nonnegative_right (square_nonnegative d)
      (square_le_square (qreal_le (QProb.zero_le qu)) scaledU)) reduce
    (mul_nonnegative (square_nonnegative u) (square_nonnegative d)) (qreal_le (QProb.zero_le (⟨3,2,by decide⟩ : QProb)))
  have simplifyRem : Equiv (mul (mul (sq (mul (rat 2) d)) (sq d)) (rat 3 2)) (mul (rat 6) (sq (sq d))) := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.mul (.mul (s (.mul (c 1 2) v)) (s v)) (c 1 3 2))
      (.mul (c 1 6) (s (s v))) (by decide +kernel) (fun _ => d)
  have plus :
      Equiv (add (add target (mul (rat 6) (sq (sq d)))) (mul (rat 32) (sq (sq d))))
        (add target (mul (rat 38) (sq (sq d)))) := by
    let v : Expr 2 := .coordinate 0
    let w : Expr 2 := .coordinate 1
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.add w (.mul (c 2 6) (s (s v)))) (.mul (c 2 32) (s (s v))))
      (.add w (.mul (c 2 38) (s (s v)))) (by decide +kernel) (fun i => if i.val = 0 then d else target)
  exact ⟨below, le_trans ((le_congr sameGap (add_congr taylorValue sameError)).mp taylor.2)
    ((le_congr (equiv_refl _) plus).mp (add_le_add (add_le_add (le_refl target)
      ((le_congr (equiv_refl _) simplifyRem).mp upperRem)) coarse))⟩

end Thesis.Probability.Distros.SharedSeedAcceptance
