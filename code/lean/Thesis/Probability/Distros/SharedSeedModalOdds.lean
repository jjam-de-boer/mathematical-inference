import Thesis.Probability.Distros.SharedSeedCodeCliques
import Thesis.Probability.FiniteProductResponse

/-!
For a product proposal, the probability of a word is the modal-word
probability times the product of the odds at the coordinates it flips.
The denominator in each odds ratio is the probability of a modal bit.
That denominator is at least one half, so deterministic bits and zero
flip odds are allowed without exceptional divisions.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance modalOddsWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

theorem modalBit_mass (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.Equiv ((bitLaw p bounded).pmf (modalBit p)) (otherMass (minorMass p)) := by
  by_cases high : p.den - p.num ≤ p.num
  · have same : otherMass p = minorMass p := by
      simp only [otherMass, minorMass, Nat.min_eq_right high]
    simp only [modalBit, decide_eq_true high, ← same, otherMass_involutive p bounded]
    exact bitLaw_pmf_true p bounded
  · have here : p.num ≤ p.den - p.num := by omega
    have same : p = minorMass p := by
      cases p
      simp only [minorMass, Nat.min_eq_left here]
    rw [← same]
    simp only [modalBit, decide_eq_false high]
    exact bitLaw_pmf_false p bounded

private theorem modalBit_positive (p : QProb) (bounded : QProb.LE p QProb.one) :
    0 < (otherMass (minorMass p)).num := by
  have small := minorMass_le_half p bounded
  have positiveDen := p.den_pos
  change min p.num (p.den - p.num) * 2 ≤ 1 * p.den at small
  change 0 < p.den - min p.num (p.den - p.num)
  omega

variable {Z : Type u} [DecidableEq Z] {n : Nat} (model : Protocol Z n) (z : Z)

/-- Ratio of a coordinate's off-mode mass to its positive modal mass. -/
def Protocol.flipOdds (i : Fin n) : QProb :=
  let p := model.chance z i
  QProb.div (minorMass p) (otherMass (minorMass p)) (modalBit_positive p (model.bounded z i))

theorem Protocol.mode_likelihood (word : Word n) :
    let R := model.component z
    let x := model.modalWord z
    QProb.Equiv (R.probVal (singletonEvent word))
      (QProb.mul (R.probVal (singletonEvent x))
        (qProduct n (fun i => if word i = x i then QProb.one else model.flipOdds z i))) := by
  let R := model.component z
  let x := model.modalWord z
  let localP := fun (y : Word n) i => (bitLaw (model.chance z i) (model.bounded z i)).pmf (y i)
  let odds := fun i => if word i = x i then QProb.one else model.flipOdds z i
  have row (i : Fin n) : QProb.Equiv (localP word i) (QProb.mul (localP x i) (odds i)) := by
    let p := model.chance z i
    let b := model.bounded z i
    by_cases same : word i = x i
    · simp only [localP, odds, if_pos same, same]
      exact QProb.equiv_symm (QProb.mul_one _)
    · have flipped : word i = !(x i) := by
        cases read : word i <;> cases main : x i <;>
          simp only [read, main, Bool.not_false, Bool.not_true] at same ⊢ <;>
          first | rfl | exact False.elim (same True.intro)
      refine QProb.equiv_trans (show QProb.Equiv (localP word i) (minorMass p) from
        by simp only [localP, flipped]; exact modalBit_error p b) ?_
      rw [show odds i = model.flipOdds z i from if_neg same]
      refine QProb.equiv_symm (QProb.equiv_trans
        (QProb.mul_congr (modalBit_mass p b) (QProb.equiv_refl (model.flipOdds z i))) ?_)
      change QProb.Equiv (QProb.mul (otherMass (minorMass p)) (model.flipOdds z i)) (minorMass p)
      simp only [Protocol.flipOdds, p, QProb.Equiv, QProb.mul, QProb.div, Nat.mul_left_comm, Nat.mul_comm]
  exact QProb.equiv_trans (model.component_word z word) (QProb.equiv_trans (qProduct_congr n row)
    (QProb.equiv_trans (qProduct_pointwise_mul n (localP x) odds)
      (QProb.mul_congr (QProb.equiv_symm (model.component_word z x)) (QProb.equiv_refl _))))

private theorem not_same_bit : ∀ b : Bool, (!b) ≠ b := by decide

/-- A single-bit flip in the component is measured by one odds factor
times the mass of its modal word. -/
theorem Protocol.singleFlip_likelihood (i : Fin n) :
    let R := model.component z
    let x := model.modalWord z
    QProb.Equiv (R.probVal (singletonEvent (flipAt i x)))
      (QProb.mul (R.probVal (singletonEvent x)) (model.flipOdds z i)) := by
  let x := model.modalWord z
  have row (k : Fin n) : QProb.Equiv
      (if flipAt i x k = x k then QProb.one else model.flipOdds z k)
      (if k = i then model.flipOdds z i else QProb.one) := by
    by_cases loc : k = i
    · subst k
      simp only [flipAt_here, if_neg (not_same_bit (x i)), if_true]
      exact QProb.equiv_refl _
    · simp only [flipAt_else _ _ _ loc, if_true, if_neg loc]
      exact QProb.equiv_refl _
  exact QProb.equiv_trans (model.mode_likelihood z (flipAt i x)) (QProb.mul_congr (QProb.equiv_refl _)
    (QProb.equiv_trans (qProduct_congr n row) (qProduct_singleton n i _)))

/-- A double flip contributes the product of the two odds. This exact
identity is the objective optimized by the local flip graph. -/
theorem Protocol.doubleFlip_likelihood (i j : Fin n) (apart : i ≠ j) :
    let R := model.component z
    let x := model.modalWord z
    QProb.Equiv (R.probVal (singletonEvent (doubleFlip x i j)))
      (QProb.mul (R.probVal (singletonEvent x)) (QProb.mul (model.flipOdds z i) (model.flipOdds z j))) := by
  let x := model.modalWord z
  let atI := fun k => if k = i then model.flipOdds z i else QProb.one
  let atJ := fun k => if k = j then model.flipOdds z j else QProb.one
  have row (k : Fin n) : QProb.Equiv (if doubleFlip x i j k = x k then QProb.one else model.flipOdds z k)
      (QProb.mul (atI k) (atJ k)) := by
    by_cases first : k = i
    · subst k
      simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ apart, if_neg (not_same_bit (x i)),
        atI, atJ, if_true, if_neg apart]
      exact QProb.equiv_symm (QProb.mul_one _)
    · by_cases second : k = j
      · subst k
        simp only [doubleFlip, flipAt_else _ _ _ first, flipAt_here,
          if_neg (not_same_bit (x j)), atI, atJ, if_true, if_neg first]
        exact QProb.equiv_symm (QProb.one_mul _)
      · simp only [doubleFlip, flipAt_else _ _ _ first, flipAt_else _ _ _ second,
          atI, atJ, if_true, if_neg first, if_neg second]
        exact QProb.equiv_symm (QProb.mul_one _)
  have reduced := QProb.equiv_trans (qProduct_congr n row) (QProb.equiv_trans
    (qProduct_pointwise_mul n atI atJ)
    (QProb.mul_congr (qProduct_singleton n i _) (qProduct_singleton n j _)))
  exact QProb.equiv_trans (model.mode_likelihood z (doubleFlip x i j))
    (QProb.mul_congr (QProb.equiv_refl _) reduced)

/-- Finite enumeration of all exactly-one-coordinate changes of a word. -/
def singleFlipWords {n : Nat} (x : Word n) : List (Word n) :=
  (List.finRange n).map (fun i => flipAt i x)

/-- The probability of exactly one error equals the modal mass times
the sum of the flip odds, including zero odds. -/
theorem Protocol.singleFlip_mass :
    let R := model.component z
    let x := model.modalWord z
    QProb.Equiv (R.probVal (membershipEvent (singleFlipWords x)))
      (QProb.mul (R.probVal (singletonEvent x)) (QProb.listSum ((List.finRange n).map (model.flipOdds z)))) := by
  let R := model.component z
  let x := model.modalWord z
  let flips := singleFlipWords x
  let center := R.probVal (singletonEvent x)
  have distinct : flips.Nodup := by
    apply List.Pairwise.map (R := fun i j : Fin n => i ≠ j)
    · intro i j apart same
      have coordinate := congrFun same i
      rw [flipAt_here, flipAt_else _ _ _ apart] at coordinate
      exact not_same_bit (x i) coordinate
    · exact finRange_nodup n
  have sum := R.probVal_membership_equiv_listSum flips distinct
  have mapped : QProb.Equiv (R.probVal (membershipEvent flips))
      (QProb.mul center (QProb.listSum ((List.finRange n).map (model.flipOdds z)))) := by
    refine QProb.equiv_trans sum ?_
    unfold flips singleFlipWords
    rw [List.map_map]
    refine QProb.equiv_trans (QProb.listSum_map_congr (List.finRange n) _
      (fun i => QProb.mul center (model.flipOdds z i)) (fun i => model.singleFlip_likelihood z i)) ?_
    have distribute := QProb.mul_listSum center ((List.finRange n).map (model.flipOdds z))
    rw [List.map_map] at distribute
    exact QProb.equiv_symm distribute
  exact mapped


/-- The single flips of an accepted modal word are all rejected. Their
probabilities are disjoint, which controls the sum of its flip odds
after multiplying by the modal-word mass. -/
theorem Protocol.singleFlip_sum_le_rejection (accept : Event (Word n))
    (separated : ∀ i w, accept w = true → accept (flipAt i w) = false)
    (accepted : accept (model.modalWord z) = true) :
    let R := model.component z
    let x := model.modalWord z
    QProb.LE (QProb.mul (R.probVal (singletonEvent x))
        (QProb.listSum ((List.finRange n).map (model.flipOdds z))))
      (R.probVal (complement accept)) := by
  let R := model.component z
  let x := model.modalWord z
  have inside : QProb.LE (R.probVal (membershipEvent (singleFlipWords x))) (R.probVal (complement accept)) := by
    apply R.probVal_mono
    intro w found
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (of_decide_eq_true found)
    simp only [complement, separated i x accepted, Bool.not_false]
  exact QProb.le_congr (model.singleFlip_mass z) (QProb.equiv_refl _) inside

end Thesis.Probability.Distros.SharedSeedAcceptance
