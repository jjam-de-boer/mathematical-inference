import Thesis.Probability.Distros.HighestFactorialMoments
import Thesis.Probability.QProbOrder

/-!
# Empirical ticket weights make their own occupancy type a mode

For a fixed count vector k, draw independently from an urn containing
k_i tickets of each colour. The probability of seeing k itself is at
least the probability of any other type. There are at most
`(trials + 1)^colours` occupancy slots, which gives a constructive
polynomial lower bound on that self-type probability. Null colours
retain their zero tickets throughout.
-/

namespace Thesis.Probability.Distros

open Combinatorics FiniteProbRecord

private theorem upward (k gap : Nat) :
    k ^ (k + gap) * fallingFactorial k k ≤
      k ^ k * fallingFactorial (k + gap) (k + gap) := by
  induction gap with
  | zero => exact Nat.le_refl _
  | succ gap ih =>
      rw [Nat.add_succ, Nat.pow_succ, fallingFactorial_succ]
      calc
        _ = (k ^ (k + gap) * fallingFactorial k k) * k := by ac_rfl
        _ ≤ (k ^ k * fallingFactorial (k + gap) (k + gap)) * (k + gap + 1) :=
          Nat.mul_le_mul ih (by omega)
        _ = _ := by ac_rfl

private theorem downward (k : Nat) (positive : 0 < k) (gap j : Nat) (total : j + gap = k) :
    k ^ j * fallingFactorial k k ≤ k ^ k * fallingFactorial j j := by
  induction gap generalizing j with
  | zero =>
      have equal : j = k := total
      subst j
      exact Nat.le_refl _
  | succ gap ih =>
      apply Nat.le_of_mul_le_mul_right _ positive
      calc
        _ = k ^ (j + 1) * fallingFactorial k k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ k ^ k * fallingFactorial (j + 1) (j + 1) := ih (j + 1) (by omega)
        _ = (k ^ k * fallingFactorial j j) * (j + 1) := by rw [fallingFactorial_succ]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem power_factorial (k j : Nat) :
    k ^ j * fallingFactorial k k ≤ k ^ k * fallingFactorial j j := by
  by_cases order : k ≤ j
  · have equality := Nat.add_sub_of_le order
    rw [← equality]
    exact upward k (j - k)
  · exact downward k (by omega) (k - j) j (by omega)

private theorem type_product (weights other : List Nat) (dimensions : other.length = weights.length) :
    natMonomial weights other * orderFactorial weights ≤
      natMonomial weights weights * orderFactorial other := by
  induction weights generalizing other with
  | nil =>
      have empty := List.length_eq_zero_iff.mp dimensions
      subst other
      exact Nat.le_refl _
  | cons k rest ih =>
      cases other with
      | nil => cases dimensions
      | cons j tail =>
          have dims := Nat.succ.inj dimensions
          simp only [natMonomial, orderFactorial]
          calc
            _ = (k ^ j * fallingFactorial k k) * (natMonomial rest tail * orderFactorial rest) := by ac_rfl
            _ ≤ (k ^ k * fallingFactorial j j) * (natMonomial rest rest * orderFactorial tail) :=
              Nat.mul_le_mul (power_factorial k j) (ih tail dims)
            _ = _ := by ac_rfl

/-- Among types of the same size, the type used as its own urn weights
maximizes its multinomial probability. -/
theorem self_type_mode (counts other : List Nat) (positive : 0 < counts.sum)
    (dimensions : other.length = counts.length) (total : other.sum = counts.sum) :
    let draw := multinomialDistro counts.sum counts positive
    QProb.LE (draw.pmf other) (draw.pmf counts) := by
  let n := counts.sum
  have cmp := type_product counts other dimensions
  refine QProb.le_congr
    (QProb.equiv_symm (multinomial_pmf_highestOrder n counts other positive dimensions total))
    (QProb.equiv_symm (multinomial_pmf_highestOrder n counts counts positive rfl rfl)) ?_
  simp only [QProb.LE, QProb.div, QProb.ofNat, Nat.mul_one]
  let common := fallingFactorial n n * (counts.sum ^ n)
  calc
    _ = (natMonomial counts other * orderFactorial counts) * common := by dsimp [common, n]; ac_rfl
    _ ≤ (natMonomial counts counts * orderFactorial other) * common := Nat.mul_le_mul_right _ cmp
    _ = _ := by dsimp [common, n]; ac_rfl

private theorem sum_bound {A : Type u} (values : List A) (measure : A → Nat) (cap : Nat)
    (bounded : ∀ value ∈ values, measure value ≤ cap) :
    (values.map measure).sum ≤ values.length * cap := by
  induction values with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons value tail ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (tail.length * cap) cap]
      exact Nat.add_le_add (bounded value (List.mem_cons_self ..))
        (ih (fun entry member => bounded entry (List.mem_cons_of_mem _ member)))

theorem multinomial_slots_le (trials : Nat) (weights : List Nat) :
    (multinomialAtoms trials weights).length ≤ (trials + 1) ^ weights.length := by
  induction weights generalizing trials with
  | nil =>
      unfold multinomialAtoms
      split <;> simp only [List.length_cons, List.length_nil, Nat.pow_zero, Nat.le_refl, Nat.zero_le]
  | cons weight rest ih =>
      simp only [multinomialAtoms, List.length_flatMap, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm]
      calc
        _ ≤ (List.range (trials + 1)).length * (trials + 1) ^ rest.length := ?_
        _ = _ := by rw [List.length_range]
      apply sum_bound
      intro used _
      rw [List.length_map]
      exact Nat.le_trans (ih (trials - used))
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sub_le trials used)) rest.length)

/-- An atom's tickets contribute to the total at its label, including duplicate occurrences. -/
theorem weight_le_singleton [DecidableEq A] (atoms : List (A × Nat)) (atom : A × Nat)
    (member : atom ∈ atoms) : atom.2 ≤ eventMass atoms (singletonEvent atom.1) := by
  induction atoms with
  | nil => cases member
  | cons first tail ih =>
      rcases List.mem_cons.mp member with rfl | later
      · simp only [eventMass, singletonEvent, decide_true, if_true]
        exact Nat.le_add_right _ _
      · cases same : singletonEvent atom.1 first.1
        · simpa only [eventMass, same, Bool.false_eq_true, if_false] using ih later
        · exact Nat.le_trans (ih later) (by
            simp only [eventMass, same, if_true]
            exact Nat.le_add_left _ _)

private theorem totalMass_eq_sum (atoms : List (A × Nat)) :
    totalMass atoms = (atoms.map Prod.snd).sum := by
  induction atoms with
  | nil => rfl
  | cons atom tail ih => simp only [totalMass, List.map_cons, List.sum_cons, ih]

/-- At the empirical urn, the probability of its own type is at least
the reciprocal of the number of cells in the enclosing count box. -/
theorem self_type_mass_lower (counts : List Nat) (positive : 0 < counts.sum) :
    let draw := multinomialDistro counts.sum counts positive
    QProb.LE ⟨1, (counts.sum + 1) ^ counts.length, Nat.pow_pos (Nat.succ_pos _)⟩ (draw.pmf counts) := by
  let draw := multinomialDistro counts.sum counts positive
  have every (atom : List Nat × Nat) (member : atom ∈ draw.record.atoms) :
      atom.2 ≤ (draw.pmf counts).num := by
    have shape := multinomialAtoms_support counts.sum counts atom member
    have compared := self_type_mode counts atom.1 positive shape.1 shape.2
    have numerators : (draw.pmf atom.1).num ≤ (draw.pmf counts).num :=
      Nat.le_of_mul_le_mul_right compared draw.record.den_pos
    exact Nat.le_trans (weight_le_singleton draw.record.atoms atom member) numerators
  have bound := Nat.le_trans (sum_bound draw.record.atoms Prod.snd (draw.pmf counts).num every)
    (Nat.mul_le_mul_right (draw.pmf counts).num (multinomial_slots_le counts.sum counts))
  change 1 * draw.record.den ≤ (draw.pmf counts).num * ((counts.sum + 1) ^ counts.length)
  rw [Nat.one_mul, Nat.mul_comm (draw.pmf counts).num, ← draw.record.total_mass, totalMass_eq_sum]
  exact bound

end Thesis.Probability.Distros
