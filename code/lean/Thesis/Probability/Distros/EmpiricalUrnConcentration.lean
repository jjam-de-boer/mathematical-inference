import Thesis.Probability.Distros.EmpiricalUrnDivergence

/-!
# A finite conditional concentration certificate for empirical types

A single supported type in the declared evidence event suffices to
lower-bound the conditioning denominator. Away from its divergence by
a multiplicative likelihood cost `g`, a conditional tail has mass at
most `(n + 1)^(2*m) / g` for `m` colours. This exact estimate is valid
when the witness is suboptimal. It asserts no conditioning when the
evidence event is null.
-/

namespace Thesis.Probability.Distros

open Combinatorics FiniteProbRecord

private theorem scale_le (factor : QProb) {a b : QProb} (order : QProb.LE a b) :
    QProb.LE (QProb.mul factor a) (QProb.mul factor b) := by
  simp only [QProb.LE, QProb.mul]
  calc
    _ = (factor.num * factor.den) * (a.num * b.den) := by ac_rfl
    _ ≤ (factor.num * factor.den) * (b.num * a.den) := Nat.mul_le_mul_left _ order
    _ = _ := by ac_rfl

private theorem scale_le_cancel (factor : QProb) (positive : 0 < factor.num) {a b : QProb}
    (order : QProb.LE (QProb.mul factor a) (QProb.mul factor b)) : QProb.LE a b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos positive factor.den_pos)
  calc
    _ = (factor.num * a.num) * (factor.den * b.den) := by ac_rfl
    _ ≤ (factor.num * b.num) * (factor.den * a.den) := order
    _ = _ := by ac_rfl

private theorem atom_le_singleton [DecidableEq X] (atoms : List (X × Nat)) (atom : X × Nat)
    (present : atom ∈ atoms) : atom.2 ≤ eventMass atoms (singletonEvent atom.1) := by
  induction atoms with
  | nil => cases present
  | cons first tail ih =>
      rcases List.mem_cons.mp present with rfl | later
      · simp only [eventMass, singletonEvent, decide_true, if_true]
        exact Nat.le_add_right _ _
      · cases same : singletonEvent atom.1 first.1
        · simpa only [eventMass, same, Bool.false_eq_true, if_false] using ih later
        · exact Nat.le_trans (ih later) (by
            simp only [eventMass, same, if_true]
            exact Nat.le_add_left _ _)

private theorem sum_bound (atoms : List (X × Nat)) (event : Event X) (multiplier cap : Nat)
    (bounded : ∀ atom ∈ atoms, event atom.1 = true → atom.2 * multiplier ≤ cap) :
    eventMass atoms event * multiplier ≤ atoms.length * cap := by
  induction atoms with
  | nil => simp only [eventMass, Nat.zero_mul, List.length_nil, Nat.le_refl]
  | cons atom rest ih =>
      have tail := ih (fun other member yes => bounded other (List.mem_cons_of_mem _ member) yes)
      cases branch : event atom.1
      · simp only [eventMass, branch, Bool.false_eq_true, if_false, List.length_cons, Nat.succ_mul]
        exact Nat.le_trans tail (Nat.le_add_right ..)
      · simp only [eventMass, branch, if_true, Nat.add_mul, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (rest.length * cap) cap]
        exact Nat.add_le_add (bounded atom (List.mem_cons_self ..) branch) tail

/-- An original probability below a larger likelihood cost is bounded
relative to the feasible witness. The self-type probability has an
explicit reciprocal-polynomial bound, independently of the tickets. -/
theorem type_cost_compare (weight best other : List Nat) (positive : 0 < weight.sum)
    (nPos : 0 < best.sum) (size : other.sum = best.sum)
    (bestFits : SupportedType best weight) (otherFits : SupportedType other weight)
    (g : PositiveRatio)
    (separated : PositiveRatio.LE
      (PositiveRatio.mul g (bestFits.ratio best.sum weight.sum nPos positive))
      (otherFits.ratio other.sum weight.sum (size.symm ▸ nPos) positive)) :
    let draw := multinomialDistro best.sum weight positive
    QProb.LE (QProb.mul g.toQProb (draw.pmf other))
      (QProb.mul (QProb.ofNat ((best.sum + 1) ^ weight.length)) (draw.pmf best)) := by
  let n := best.sum
  let draw := multinomialDistro n weight positive
  let rb := (bestFits.ratio best.sum weight.sum nPos positive).toQProb
  let rt := (otherFits.ratio other.sum weight.sum (size.symm ▸ nPos) positive).toQProb
  let cap := (best.sum + 1) ^ weight.length
  have formulaBest := bestFits.type_probability_ratio nPos positive
  have formulaOther := otherFits.type_probability_ratio (size.symm ▸ nPos) positive
  have sameDraw : (multinomialDistro other.sum weight positive).pmf other = draw.pmf other := by
    dsimp only [draw, n]
    rw [size]
  have first : QProb.LE (QProb.mul (QProb.mul g.toQProb (draw.pmf other)) rb) QProb.one := by
    have order := scale_le (draw.pmf other) separated
    have norm := (multinomialDistro other.sum other (size.symm ▸ nPos)).record.probVal_bounds
      (singletonEvent other)
    have regroup : QProb.Equiv (QProb.mul (QProb.mul g.toQProb (draw.pmf other)) rb)
        (QProb.mul (draw.pmf other) (PositiveRatio.mul g (bestFits.ratio best.sum weight.sum nPos positive)).toQProb) :=
      QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm _ _) (QProb.equiv_refl _)) (QProb.mul_assoc _ _ _)
    have upper : QProb.LE (QProb.mul (draw.pmf other) rt) QProb.one := by
      rw [sameDraw] at formulaOther
      exact QProb.le_congr (QProb.equiv_symm formulaOther) (QProb.equiv_refl _) norm.2
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_symm regroup) (QProb.equiv_refl _) order) upper
  have lower := self_type_mass_lower best nPos
  have bound : QProb.LE QProb.one (QProb.mul (QProb.mul (QProb.ofNat cap) (draw.pmf best)) rb) := by
    have scaled := scale_le (QProb.ofNat cap) lower
    have left : QProb.Equiv (QProb.mul (QProb.ofNat cap)
        ⟨1, (best.sum + 1) ^ best.length, Nat.pow_pos (Nat.succ_pos _)⟩) QProb.one := by
      simp only [cap, bestFits.dimension, QProb.Equiv, QProb.ofNat, QProb.one, QProb.mul, Nat.mul_one, Nat.one_mul]
    exact QProb.le_congr left
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm formulaBest))
        (QProb.equiv_symm (QProb.mul_assoc _ _ _))) scaled
  apply scale_le_cancel rb (bestFits.ratio best.sum weight.sum nPos positive).num_pos
  exact QProb.le_congr (QProb.mul_comm _ _) (QProb.mul_comm _ _) (QProb.le_trans first bound)

/-- An exact finite bound on the conditional bad-event probability.
The separation premise applies to every positive bad atom at the
declared sample size. It uses the likelihood ratio derived from counts
and tickets, with no supplied inequality about the conditional law. -/
theorem empirical_conditional_tail (weight best : List Nat) (positive : 0 < weight.sum)
    (nPos : 0 < best.sum) (fits : SupportedType best weight)
    (evidence bad : Event (List Nat)) (feasible : evidence best = true) (g : PositiveRatio)
    (separation : ∀ atom ∈ (multinomialDistro best.sum weight positive).record.atoms,
      0 < atom.2 → (evidence atom.1 && bad atom.1) = true →
      ∃ support : SupportedType atom.1 weight, ∀ live : 0 < atom.1.sum,
      PositiveRatio.LE (PositiveRatio.mul g (fits.ratio best.sum weight.sum nPos positive))
        (support.ratio atom.1.sum weight.sum live positive)) :
    let draw := multinomialDistro best.sum weight positive
    ∃ support : draw.record.EventPositive evidence,
    QProb.LE ((draw.conditionOn evidence support).record.probVal bad)
      ⟨(((best.sum + 1) ^ weight.length) * ((best.sum + 1) ^ weight.length)) * g.den, g.num, g.num_pos⟩ := by
  let draw := multinomialDistro best.sum weight positive
  let cap := (best.sum + 1) ^ weight.length
  let hits := eventMass draw.record.atoms (fun x => evidence x && bad x)
  let seen := eventMass draw.record.atoms evidence
  have below := eventMass_mono draw.record.atoms (singletonEvent best) evidence (fun cell yes => by
    have equal : cell = best := of_decide_eq_true yes
    rw [equal]
    exact feasible)
  have self := self_type_mass_lower best nPos
  have selfLive : 0 < ((multinomialDistro best.sum best nPos).pmf best).num := by
    change 1 * _ ≤ _ * _ at self
    exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one
      (multinomialDistro best.sum best nPos).record.den_pos) self)
  have original := fits.type_probability_ratio nPos positive
  have bestLive := Nat.pos_of_mul_pos_right ((QProb.equiv_num_pos_iff original).mpr selfLive)
  have live : draw.record.EventPositive evidence := Nat.lt_of_lt_of_le bestLive below
  refine ⟨live, ?_⟩
  have atMost (atom : List Nat × Nat) (member : atom ∈ draw.record.atoms)
      (isBad : (evidence atom.1 && bad atom.1) = true) : atom.2 * g.num ≤ cap * seen * g.den := by
    by_cases atomPos : 0 < atom.2
    · obtain ⟨admissible, separate⟩ := separation atom member atomPos isBad
      have total := (multinomialAtoms_support best.sum weight atom member).2
      have bound := type_cost_compare weight best atom.1 positive nPos total fits admissible g (separate (total.symm ▸ nPos))
      have cleared : g.num * (draw.pmf atom.1).num ≤ cap * (draw.pmf best).num * g.den := by
        apply Nat.le_of_mul_le_mul_right _ draw.record.den_pos
        calc
          _ = (g.num * (draw.pmf atom.1).num) * (1 * draw.record.den) := by rw [Nat.one_mul]
          _ ≤ (cap * (draw.pmf best).num) * (g.den * draw.record.den) := bound
          _ = _ := by ac_rfl
      rw [Nat.mul_comm atom.2]
      exact Nat.le_trans (Nat.mul_le_mul_left g.num (atom_le_singleton draw.record.atoms atom member)) <|
        Nat.le_trans cleared (Nat.mul_le_mul_right g.den (Nat.mul_le_mul_left cap below))
    · rw [Nat.eq_zero_of_not_pos atomPos, Nat.zero_mul]
      exact Nat.zero_le _
  have bound := Nat.le_trans (sum_bound draw.record.atoms (fun x => evidence x && bad x) g.num
    (cap * seen * g.den) atMost)
      (Nat.mul_le_mul_right _ (multinomial_slots_le best.sum weight))
  change QProb.LE ((draw.conditionOn evidence live).record.probVal bad) _
  apply QProb.le_congr (QProb.equiv_symm (draw.record.conditionOn_probVal evidence bad live)) (QProb.equiv_refl _)
  change (hits * draw.record.den) * g.num ≤ ((cap * cap) * g.den) * (draw.record.den * seen)
  calc
    _ = (hits * g.num) * draw.record.den := by ac_rfl
    _ ≤ (cap * (cap * seen * g.den)) * draw.record.den := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl

end Thesis.Probability.Distros
