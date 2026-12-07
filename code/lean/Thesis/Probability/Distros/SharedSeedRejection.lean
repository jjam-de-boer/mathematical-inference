import Thesis.Probability.Distros.SharedSeedCertain
import Thesis.Probability.FiniteProductResponse
import Thesis.Probability.RationalNorm

/-!
For a product proposal, the smaller probability of either value of a
coordinate is no larger than the total probability of rejection. Pair
each accepted word with its one-bit flip. The images are distinct and all
rejected. Independence cancels the shared factors in the two word masses.
Thus the comparison counts every accepted word and never conditions on a
context that might have zero probability.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance rejectWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The probability of a coordinate's less likely value. Ties are harmless. -/
def minorMass (p : QProb) : QProb := ⟨min p.num (p.den - p.num), p.den, p.den_pos⟩

theorem minorMass_le_half (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.LE (minorMass p) half := by
  have left := Nat.min_le_left p.num (p.den - p.num)
  have right := Nat.min_le_right p.num (p.den - p.num)
  have whole := Nat.sub_add_cancel (num_le_den bounded)
  change min p.num (p.den - p.num) * 2 ≤ 1 * p.den
  omega

theorem binaryEntropy_minor (p : QProb) (bounded : QProb.LE p QProb.one) :
    ExactLog.Equiv (binaryEntropy p) (binaryEntropy (minorMass p)) := by
  rcases Nat.le_total p.num (p.den - p.num) with left | right
  · have same : minorMass p = p := by
      cases p
      simp only [minorMass, Nat.min_eq_left left]
    rw [same]
    exact ExactLog.equiv_refl _
  · have same : minorMass p = otherMass p := by
      simp only [minorMass, otherMass, Nat.min_eq_right right]
    rw [same]
    exact ExactLog.equiv_symm (binaryEntropy_symm p bounded)

theorem flipAt_involutive (i : Fin n) (word : Word n) : flipAt i (flipAt i word) = word := by
  funext j
  by_cases same : j = i
  · subst j
    rw [flipAt_here, flipAt_here, Bool.not_not]
  · rw [flipAt_else _ _ _ same, flipAt_else _ _ _ same]

private def localMass (p : QProb) (b : Bool) : QProb :=
  if b then p else otherMass p

private theorem localMass_law (p : QProb) (bounded : QProb.LE p QProb.one) (b : Bool) :
    QProb.Equiv ((bitLaw p bounded).pmf b) (localMass p b) := by
  cases b
  · exact bitLaw_pmf_false p bounded
  · exact bitLaw_pmf_true p bounded

private theorem flip_relation (p : QProb) (bounded : QProb.LE p QProb.one) (bit : Bool) :
    QProb.LE (QProb.mul (minorMass p) (localMass p bit))
      (QProb.mul (otherMass (minorMass p)) (localMass p (!bit))) := by
  let m := min p.num (p.den - p.num)
  let x := p.num
  let y := p.den - p.num
  have left : m ≤ x := Nat.min_le_left _ _
  have right : m ≤ y := Nat.min_le_right _ _
  have total : y + x = p.den := Nat.sub_add_cancel (num_le_den bounded)
  have boundX : x ≤ p.den - m := by omega
  have boundY : y ≤ p.den - m := by omega
  cases bit
  · change (m * y) * (p.den * p.den) ≤ ((p.den - m) * x) * (p.den * p.den)
    apply Nat.mul_le_mul_right
    calc
      m * y ≤ x * (p.den - m) := Nat.mul_le_mul left boundY
      _ = (p.den - m) * x := Nat.mul_comm _ _
  · change (m * x) * (p.den * p.den) ≤ ((p.den - m) * y) * (p.den * p.den)
    apply Nat.mul_le_mul_right
    calc
      m * x ≤ y * (p.den - m) := Nat.mul_le_mul right boundX
      _ = (p.den - m) * y := Nat.mul_comm _ _

private theorem component_flip_relation [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (i : Fin n) (word : Word n) :
    QProb.LE (QProb.mul (minorMass (model.chance z i))
      ((model.component z).probVal (singletonEvent word)))
      (QProb.mul (otherMass (minorMass (model.chance z i)))
        ((model.component z).probVal (singletonEvent (flipAt i word)))) := by
  let factors := fun (w : Word n) j => localMass (model.chance z j) (w j)
  let r := qProductWithout n i (factors word)
  let p := model.chance z i
  let m := minorMass p
  let big := otherMass m
  have remainder : QProb.Equiv (qProductWithout n i (factors (flipAt i word))) r :=
    qProductWithout_congr n i _ _ (fun j away => by
      simp only [factors, flipAt_else _ _ _ away]
      exact QProb.equiv_refl _)
  have split (w : Word n) : QProb.Equiv ((model.component z).probVal (singletonEvent w))
      (QProb.mul (localMass p (w i)) (qProductWithout n i (factors w))) :=
    QProb.equiv_trans (model.component_word z w)
      (QProb.equiv_trans (qProduct_congr n (fun j => localMass_law (model.chance z j) (model.bounded z j) (w j)))
        (qProduct_coordinate n i (factors w)))
  have left := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl m) (split word))
    (QProb.equiv_symm (QProb.mul_assoc _ _ _))
  have turned := QProb.equiv_trans (split (flipAt i word)) (by
    rw [flipAt_here]
    exact QProb.mul_congr (QProb.equiv_refl _) remainder)
  have right := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl big) turned)
    (QProb.equiv_symm (QProb.mul_assoc _ _ _))
  have order := QProb.mul_le_mul (QProb.le_refl r) (flip_relation p (model.bounded z i) (word i))
  have move := QProb.le_congr (QProb.mul_comm r _) (QProb.mul_comm r _) order
  exact QProb.le_congr (QProb.equiv_symm left) (QProb.equiv_symm right) move

/-- Pair accepted words with their rejected neighbours. The proof uses
only exclusion of a one-bit flip in the selected coordinate. This also
applies to nonuniform accepted laws and to events of zero mass. -/
theorem Protocol.minor_le_excluded_flip_rejection [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (i : Fin n) (event : Event (Word n))
    (separated : ∀ word, event word = true → event (flipAt i word) = false) :
    QProb.LE (minorMass (model.chance z i))
      ((model.component z).probVal (fun word => !event word)) := by
  let component := model.component z
  let grid := ExchangeableCountEntropy.binaryGrid n
  let kept := grid.cells.filter event
  let changes := kept.map (flipAt i)
  let pmf := fun word => component.probVal (singletonEvent word)
  let accept := component.probVal event
  let reject := component.probVal (fun word => !event word)
  let small := minorMass (model.chance z i)
  let large := otherMass small
  have injective : Function.Injective (flipAt i) := fun x y equal => by
    have moved := congrArg (flipAt i) equal
    simpa only [flipAt_involutive] using moved
  have nodup : changes.Nodup := by
    apply List.Pairwise.map (R := fun a b : Word n => a ≠ b)
    · intro a b different equal
      exact different (injective equal)
    · exact grid.distinct.filter _
  have rejectContains : ∀ word, membershipEvent changes word = true → (!event word) = true := by
    intro word inChanges
    obtain ⟨original, included, rfl⟩ := List.mem_map.mp (of_decide_eq_true inChanges)
    have excludes := separated original (List.mem_filter.mp included).2
    simp only [excludes, Bool.not_false]
  have first : QProb.Equiv accept (QProb.listSum (kept.map pmf)) :=
    component.probVal_equiv_listSum_singletons (ExchangeableCountEntropy.binaryGrid n).cells
      (ExchangeableCountEntropy.binaryGrid n).distinct (ExchangeableCountEntropy.binaryGrid_complete n)
      event
  have second := component.probVal_membership_equiv_listSum changes nodup
  have included : QProb.LE (component.probVal (membershipEvent changes)) reject := by
    apply Nat.mul_le_mul_right
    exact eventMass_mono _ _ _ rejectContains
  have weighted := QProb.listSum_map_mono kept (fun word => QProb.mul small (pmf word))
    (fun word => QProb.mul large (pmf (flipAt i word))) (fun w _ => component_flip_relation model z i w)
  have left := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl small) first)
    (by simpa only [List.map_map, Function.comp_def] using QProb.mul_listSum small (kept.map pmf))
  have right : QProb.Equiv (QProb.mul large (component.probVal (membershipEvent changes)))
      (QProb.listSum (kept.map (fun word => QProb.mul large (pmf (flipAt i word))))) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl large) second)
      (by simpa only [changes, List.map_map, Function.comp_def] using QProb.mul_listSum large (changes.map pmf))
  have relation := QProb.le_trans (QProb.le_congr (QProb.equiv_symm left) (QProb.equiv_symm right) weighted)
    (QProb.mul_le_mul (QProb.le_refl large) included)
  have complete := eventMass_add_complement component.atoms event
  rw [component.total_mass] at complete
  change accept.num + reject.num = component.den at complete
  change small.num * accept.num * (small.den * component.den) ≤
    (small.den - small.num) * reject.num * (small.den * component.den) at relation
  have compare := Nat.le_of_mul_le_mul_right relation (Nat.mul_pos small.den_pos component.den_pos)
  change small.num * component.den ≤ reject.num * small.den
  have split : small.den - small.num + small.num = small.den :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.min_le_left _ _) (num_le_den (model.bounded z i)))
  have leftEq : small.num * component.den = small.num * accept.num + small.num * reject.num := by
    rw [← complete, Nat.mul_add]
  have rightEq : reject.num * small.den =
      (small.den - small.num) * reject.num + small.num * reject.num := by
    conv => lhs; rhs; rw [← split]
    rw [Nat.mul_add]
    ac_rfl
  rw [leftEq, rightEq]
  exact Nat.add_le_add_right compare _

/-- Hamming slices are separated because a single bit flip changes
the count. This is the original slice-specialized rejection bound. -/
theorem Protocol.minor_le_component_rejection [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (i : Fin n) (k : Fin (n + 1)) :
    QProb.LE (minorMass (model.chance z i))
      ((model.component z).probVal (fun word => !sliceEvent n k word)) :=
  model.minor_le_excluded_flip_rejection z i (sliceEvent n k) (fun word => flipAt_excluded i word k)

/-- Actual unconditional rejection rate at the fixed Hamming test. -/
def Protocol.rejection [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1)) : QProb :=
  model.proposal.probVal (fun word => !sliceEvent n k word)

theorem Protocol.rejection_is_complement [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1)) :
    QProb.Equiv (model.rejection k) (otherMass (model.acceptance k)) := by
  have partition := eventMass_add_complement model.proposal.atoms (sliceEvent n k)
  rw [model.proposal.total_mass] at partition
  change (model.rejection k).num * model.proposal.den =
      (model.proposal.den - (model.acceptance k).num) * model.proposal.den
  apply congrArg (· * model.proposal.den)
  change (model.acceptance k).num + (model.rejection k).num = model.proposal.den at partition
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance
