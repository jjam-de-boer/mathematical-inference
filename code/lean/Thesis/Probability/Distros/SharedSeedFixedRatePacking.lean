import Thesis.Probability.Distros.LogExpectation
import Thesis.Probability.ExactLogConvex
import Thesis.Probability.RationalLogConcavity

/-!
# Convex packing with at most two occupied cells

All weights are integers on a common rational grid. A chord inequality
for an exact logarithmic score allows moving two masses outward while
holding their sum fixed. If the total fits into two cells of the declared
capacity, filling one cell before collecting the remainder gives the
extremal upper bound. The proof does not sort, find a real extremizer, or
make a claim about whether the upper bound is attained in an application.
-/

namespace Thesis.Probability.ExactLog

/-- State the finite chord inequality without dividing by the width of
the chord. The degenerate chord is allowed. -/
def DiscreteChord (f : Nat → ExactLog) : Prop :=
  ∀ lo x hi, lo ≤ x → x ≤ hi →
    LE (scaleNat (hi-lo) (f x))
      (add (scaleNat (hi-x) (f lo)) (scaleNat (x-lo) (f hi)))

/-- Adding two natural weights on the same score is one combined weight. -/
theorem scaleNat_add_weights (a b : Nat) (x : ExactLog) :
    Equiv (add (scaleNat a x) (scaleNat b x)) (scaleNat (a+b) x) := by
  rw [← scaleRatio_ofNat a,← scaleRatio_ofNat b,← scaleRatio_ofNat (a+b)]
  exact equiv_trans (equiv_symm (scaleRatio_add_weight _ _ _))
    (scaleRatio_weight_congr (by simp only [QProb.Equiv,QProb.ofNat,QProb.add,Nat.mul_one]) _)

/-- Move both inputs toward the endpoints of a containing interval.
The hypotheses preserve their total exactly. -/
theorem DiscreteChord.move_pair {f : Nat → ExactLog} (chord : DiscreteChord f)
    (lo a b hi : Nat) (alo : lo ≤ a) (blo : lo ≤ b) (ahi : a ≤ hi) (bhi : b ≤ hi)
    (total : a+b = lo+hi) :
    LE (add (f a) (f b)) (add (f lo) (f hi)) := by
  by_cases same : lo = hi
  · have eqA : a = lo := by omega
    have eqB : b = hi := by omega
    rw [eqA,eqB]
    exact le_refl _
  have width : 0 < hi-lo := by omega
  have one := chord lo a hi alo ahi
  have two := chord lo b hi blo bhi
  have left : hi-a+(hi-b) = hi-lo := by omega
  have right : a-lo+(b-lo) = hi-lo := by omega
  have collect := equiv_trans (add_four ..)
    (add_congr (scaleNat_add_weights (hi-a) (hi-b) (f lo)) (scaleNat_add_weights (a-lo) (b-lo) (f hi)))
  rw [left,right] at collect
  apply (scaleNat_le_scaleNat_iff (hi-lo) width ..).mp
  rw [scaleNat_add,scaleNat_add]
  exact (le_congr (equiv_refl _) collect).mp (add_le_add one two)

private theorem listSum_chord_le_sum {f : Nat → ExactLog} (chord : DiscreteChord f)
    (atZero : Equiv (f 0) zero) (xs : List Nat) :
    LE (listSum (xs.map f)) (f xs.sum) := by
  induction xs with
  | nil => exact (le_congr (equiv_refl _) (equiv_symm atZero)).mp (le_refl _)
  | cons x tail ih =>
    change LE (add (f x) (listSum (tail.map f))) (f (x+tail.sum))
    have moved := chord.move_pair 0 x tail.sum (x+tail.sum) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have collect := add_congr atZero (equiv_refl (f (x+tail.sum)))
    rw [zero_add] at collect
    exact le_trans (add_le_add (le_refl _) ih) ((le_congr (equiv_refl _) collect).mp moved)

/-- Read the input until the first bin fills. The remainder is again a
finite list on the same integer grid. This internal witness also
justifies the two-bin bound for arbitrarily many input terms. -/
private theorem fill_one {f : Nat → ExactLog} (chord : DiscreteChord f)
    (atZero : Equiv (f 0) zero) (cap : Nat) (xs : List Nat)
    (fits : ∀ x ∈ xs, x ≤ cap) (over : cap < xs.sum) :
    ∃ ys : List Nat, ys.sum = xs.sum-cap ∧
      LE (listSum (xs.map f)) (add (f cap) (listSum (ys.map f))) := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ over)
  | cons x rest ih =>
    by_cases tailOver : cap < rest.sum
    · obtain ⟨ys, mass, objective⟩ := ih
        (fun y seen => fits y (List.mem_cons_of_mem _ seen)) tailOver
      refine ⟨x::ys, ?_, ?_⟩
      · simp only [List.sum_cons,mass]
        omega
      · change LE (add (f x) (listSum (rest.map f))) (add (f cap) (add (f x) (listSum (ys.map f))))
        have move := add_left_comm (f x) (f cap) (listSum (ys.map f))
        exact (le_congr (equiv_refl _) move).mp (add_le_add (le_refl _) objective)
    · let excess := x+rest.sum-cap
      have xCap := fits x List.mem_cons_self
      have sumCap := Nat.le_of_not_gt tailOver
      change cap < x+rest.sum at over
      have move := chord.move_pair excess x rest.sum cap (by omega) (by omega)
        xCap sumCap (by omega)
      refine ⟨[excess], by simp only [List.sum_cons,List.sum_nil,Nat.add_zero,excess], ?_⟩
      change LE (add (f x) (listSum (rest.map f))) (add (f cap) (add (f excess) zero))
      rw [add_zero]
      exact le_trans (add_le_add (le_refl _) (listSum_chord_le_sum chord atZero _))
        ((le_congr (equiv_refl _) (add_comm _ _)).mp move)

/-- If every represented input mass is at most `cap` and the total is
at most `budget ≤ 2*cap`, convexity bounds the score by filling the first
bin and putting the remaining budget into the second. Zero masses and
empty lists obey the same bound. -/
theorem DiscreteChord.pack_two {f : Nat → ExactLog} (chord : DiscreteChord f)
    (atZero : Equiv (f 0) zero) (monotone : ∀ {a b}, a ≤ b → LE (f a) (f b))
    (cap budget : Nat)
    (xs : List Nat) (fits : ∀ x ∈ xs, x ≤ cap) (total : xs.sum ≤ budget) :
    LE (listSum (xs.map f)) (add (f cap) (f (budget-cap))) := by
  by_cases over : cap < xs.sum
  · obtain ⟨ys,mass,obj⟩ := fill_one chord atZero cap xs fits over
    have rest : ys.sum ≤ budget-cap := by omega
    exact le_trans obj (add_le_add (le_refl _) (le_trans
      (listSum_chord_le_sum chord atZero ys) (monotone rest)))
  · have f0 : LE zero (f (budget-cap)) :=
      (le_congr atZero (equiv_refl _)).mp (monotone (Nat.zero_le _))
    have sum := le_trans (listSum_chord_le_sum chord atZero xs) (monotone (Nat.le_of_not_gt over))
    have addBound := add_le_add sum f0
    rw [add_zero] at addBound
    exact addBound

/-- The score on a shared denominator, multiplied by that denominator.
Its input is the excess over a positive reference numerator. The
constant score at excess zero is exactly zero. -/
def excessScore (base : Nat) (positive : 0 < base) (excess : Nat) : ExactLog :=
  scaleNat (base+excess) (log ⟨base+excess,base,
    Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _),positive⟩)

theorem excessScore_zero (base : Nat) (positive : 0 < base) :
    Equiv (excessScore base positive 0) zero := by
  have identity : Equiv (log (⟨base+0,base,by omega,positive⟩ : PositiveRatio)) zero := by
    apply (log_equiv_log_iff _ PositiveRatio.one).mpr
    simp only [PositiveRatio.Equiv,QProb.Equiv,PositiveRatio.toQProb,PositiveRatio.one,Nat.mul_one,Nat.one_mul,Nat.add_zero]
  have scaled := scaleRatio_value_congr (QProb.ofNat (base+0)) identity
  rw [scaleRatio_ofNat] at scaled
  exact equiv_trans scaled (scaleRatio_zero_value _)

/-- The relative score is monotone above its reference mass. -/
theorem excessScore_mono (base : Nat) (positive : 0 < base) {a b : Nat} (order : a ≤ b) :
    LE (excessScore base positive a) (excessScore base positive b) := by
  let x : PositiveRatio := ⟨base+a,base,by omega,positive⟩
  let y : PositiveRatio := ⟨base+b,base,by omega,positive⟩
  have first : LE (log x) (log y) :=
    (log_le_log_iff _ _).mpr (Nat.mul_le_mul_right _ (Nat.add_le_add_left order _))
  have second : LE zero (log y) := (log_le_log_iff PositiveRatio.one _).mpr (by
    simp only [PositiveRatio.LE,QProb.LE,PositiveRatio.toQProb,PositiveRatio.one,Nat.mul_one,Nat.one_mul,y]
    omega)
  change LE (scaleNat (base+a) (log x)) (scaleNat (base+b) (log y))
  have weighted := scaleRatio_mono (QProb.ofNat (base+a)) first
  simp only [scaleRatio_ofNat] at weighted
  apply le_trans weighted
  have extra := (le_congr (scaleRatio_zero_value (QProb.ofNat (b-a))) (equiv_refl _)).mp
    (scaleRatio_mono (QProb.ofNat (b-a)) second)
  rw [scaleRatio_ofNat] at extra
  have added := add_le_add (le_refl (scaleNat (base+a) (log y))) extra
  rw [add_zero] at added
  have sum := scaleNat_add_weights (base+a) (b-a) (log y)
  rw [show base+a+(b-a) = base+b by omega] at sum
  exact (le_congr (equiv_refl _) sum).mp added

/-- Prove convexity by a weighted AM–GM calculation. The masses used
as logarithmic weights are already multiplied by the endpoint masses.
For the arguments `(base+x)/(base+lo)` and
`(base+x)/(base+hi)`, their weighted arithmetic mean is exactly one. -/
theorem excessScore_chord (base : Nat) (positive : 0 < base) :
    DiscreteChord (excessScore base positive) := by
  intro lo x hi loLe hiLe
  let ratio (a b : Nat) : PositiveRatio :=
    ⟨base+a,base+b,by omega,by omega⟩
  let L := (hi-x)*(base+lo)
  let R := (x-lo)*(base+hi)
  let mass := (hi-lo)*(base+x)
  have rearrange : L+R = mass := by
    let l := hi-x
    let r := x-lo
    have a : x = lo+r := by dsimp only [r]; omega
    have b : hi = lo+r+l := by dsimp only [r,l]; omega
    have c : hi-lo = l+r := by dsimp only [r,l]; omega
    change l*(base+lo)+r*(base+hi) = (hi-lo)*(base+x)
    rw [c,a,b]
    simp only [Nat.add_mul,Nat.mul_add]
    ac_rfl
  have arithmetic :
    QProb.LE (QProb.add (QProb.scale L (ratio x lo).toQProb) (QProb.scale R (ratio x hi).toQProb))
      (QProb.scale (L+R) PositiveRatio.one.toQProb) := by
    simp only [QProb.LE,QProb.add,QProb.scale,PositiveRatio.toQProb,PositiveRatio.one,
      Nat.mul_one,ratio]
    apply Nat.le_of_eq
    calc
      _ = mass*((base+lo)*(base+hi)) := by
        dsimp only [mass,L,R]
        have width : hi-lo = (hi-x)+(x-lo) := by omega
        rw [width,Nat.add_mul,Nat.add_mul]
        ac_rfl
      _ = _ := by rw [rearrange]
  have comparison := rational_log_pair_weighted (ratio x lo) (ratio x hi) PositiveRatio.one L R arithmetic
  have vanished := scaleRatio_zero_value (QProb.ofNat (L+R))
  rw [scaleRatio_ofNat] at vanished
  have nonpos : LE (add (scaleNat L (log (ratio x lo))) (scaleNat R (log (ratio x hi)))) zero :=
    (le_congr (equiv_refl _) vanished).mp comparison
  let reference (j : Nat) : PositiveRatio := ⟨base+j,base,by omega,positive⟩
  have cancel (j : Nat) : Equiv (add (log (reference j)) (log (ratio x j))) (log (reference x)) := by
    rw [log_mul]
    apply (log_equiv_log_iff _ _).mpr
    simp only [PositiveRatio.Equiv,QProb.Equiv,PositiveRatio.toQProb,PositiveRatio.mul,reference,ratio]
    ac_rfl
  let top := add (scaleNat L (log (reference lo))) (scaleNat R (log (reference hi)))
  let correction := add (scaleNat L (log (ratio x lo))) (scaleNat R (log (ratio x hi)))
  have collect : Equiv (add top correction) (scaleNat mass (log (reference x))) := by
    unfold top correction
    refine equiv_trans (add_four ..) ?_
    rw [← scaleNat_add,← scaleNat_add]
    have first := scaleRatio_value_congr (QProb.ofNat L) (cancel lo)
    have second := scaleRatio_value_congr (QProb.ofNat R) (cancel hi)
    rw [scaleRatio_ofNat,scaleRatio_ofNat] at first second
    exact equiv_trans (add_congr first second)
      (rearrange ▸ scaleNat_add_weights L R (log (reference x)))
  have corrected := add_le_add (le_refl top) nonpos
  rw [add_zero] at corrected
  unfold excessScore
  rw [scaleNat_mul,scaleNat_mul,scaleNat_mul]
  change LE (scaleNat ((base+x)*(hi-lo)) (log (reference x)))
    (add (scaleNat ((base+lo)*(hi-x)) (log (reference lo)))
      (scaleNat ((base+hi)*(x-lo)) (log (reference hi))))
  rw [Nat.mul_comm (base+x),Nat.mul_comm (base+lo),Nat.mul_comm (base+hi)]
  exact (le_congr collect (equiv_refl _)).mp corrected

end Thesis.Probability.ExactLog
