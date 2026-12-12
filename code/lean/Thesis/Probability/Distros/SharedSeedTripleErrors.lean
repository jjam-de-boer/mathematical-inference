import Thesis.Probability.Distros.SharedSeedFlipPairs

/-!
Three or more bit errors have conditional probability bounded by
`n³ r³` when `r` is the component's rejection rate. The event is the
union of tests on ordered triples of distinct coordinates. We keep
all triples in the bound, giving an explicit constant independent of
the seed alphabet and the bit probabilities.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance tripleErrorsWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem record_three_coordinates (recordAt : Fin n → FiniteProbRecord Bool)
    (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (left middle right : Event Bool) :
    QProb.Equiv ((record n (fun _ => Bool) recordAt).probVal
        (fun w => left (w i) && (middle (w j) && right (w k))))
      (QProb.mul ((recordAt i).probVal left) (QProb.mul ((recordAt j).probVal middle) ((recordAt k).probVal right))) := by
  let E := fun t : Fin n => fun b => if t = i then left b else true
  let F := fun t : Fin n => fun b => if t = j then middle b else true
  let G := fun t : Fin n => fun b => if t = k then right b else true
  let A := fun t : Fin n => if t = i then (recordAt i).probVal left else QProb.one
  let B := fun t : Fin n => if t = j then (recordAt j).probVal middle else QProb.one
  let C := fun t : Fin n => if t = k then (recordAt k).probVal right else QProb.one
  have event : (fun w : Word n => left (w i) && (middle (w j) && right (w k))) =
      rectangularEvent n (fun _ => Bool) (fun t b => E t b && (F t b && G t b)) := by
    rw [← rectangularEvent_inter, ← rectangularEvent_inter]
    funext w
    change _ = (rectangularEvent n (fun _ => Bool) E w &&
      (rectangularEvent n (fun _ => Bool) F w && rectangularEvent n (fun _ => Bool) G w))
    rw [rectangularEvent_singleton n Bool i left w, rectangularEvent_singleton n Bool j middle w,
      rectangularEvent_singleton n Bool k right w]

  rw [event]
  refine QProb.equiv_trans (record_rectangular_probVal n (fun _ => Bool) recordAt _) ?_
  have split (t : Fin n) : QProb.Equiv ((recordAt t).probVal (fun b => E t b && (F t b && G t b)))
      (QProb.mul (A t) (QProb.mul (B t) (C t))) := by
    by_cases atI : t = i
    · subst t
      simp only [E, F, G, A, B, C, if_true, if_neg ij, if_neg ik, Bool.and_self, Bool.and_true]
      exact QProb.equiv_symm (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)) (QProb.mul_one _))
    · by_cases atJ : t = j
      · subst t
        simp only [E, F, G, A, B, C, if_true, if_neg atI, if_neg jk, Bool.and_true, Bool.true_and]
        exact QProb.equiv_symm (QProb.equiv_trans (QProb.one_mul _) (QProb.mul_one _))
      · by_cases atK : t = k
        · subst t
          simp only [E, F, G, A, B, C, if_true, if_neg atI, if_neg atJ, Bool.true_and]
          exact QProb.equiv_symm (QProb.equiv_trans (QProb.one_mul _) (QProb.one_mul _))
        · simp only [E, F, G, A, B, C, if_neg atI, if_neg atJ, if_neg atK, Bool.and_self]
          exact QProb.equiv_trans (recordAt t).normalization
            (QProb.equiv_symm (QProb.equiv_trans (QProb.one_mul _) (QProb.one_mul _)))
  exact QProb.equiv_trans (qProduct_congr n split) (QProb.equiv_trans (qProduct_pointwise_mul n A _)
    (QProb.mul_congr (qProduct_singleton n i _)
      (QProb.equiv_trans (qProduct_pointwise_mul n B C)
        (QProb.mul_congr (qProduct_singleton n j _) (qProduct_singleton n k _)))))

private def triples (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => (List.finRange n).map (fun k => (i,j,k))))

private def tripleTest (x : Word n) (ijk : Fin n × Fin n × Fin n) (w : Word n) : Bool :=
  let (i,j,k) := ijk
  decide (i ≠ j ∧ i ≠ k ∧ j ≠ k) && (decide (w i ≠ x i) && (decide (w j ≠ x j) && decide (w k ≠ x k)))

/-- The event that the word differs in at least three coordinates from
`center`. The finite implementation is a union of explicit tests. -/
def tripleMismatch (center : Word n) : Event (Word n) :=
  unionList ((triples n).map (tripleTest center))

theorem tripleMismatch_of_three {x w : Word n} (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (first : w i ≠ x i) (second : w j ≠ x j) (third : w k ≠ x k) :
    tripleMismatch x w = true := by
  have slot : (i,j,k) ∈ triples n := List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨j,List.mem_finRange j,List.mem_map_of_mem (List.mem_finRange k)⟩⟩
  have yes : tripleTest x (i,j,k) w = true := by
    simp only [tripleTest, decide_eq_true (And.intro ij (And.intro ik jk)), decide_eq_true first, decide_eq_true second,
      decide_eq_true third, Bool.and_self]
  cases h : tripleMismatch x w
  · have no := (unionList_map_false (tripleTest x) (triples n) w).mp h (i,j,k) slot
    rw [yes] at no
    cases no
  · rfl

theorem Protocol.tripleMismatch_le_cube [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n)) (separated : ∀ i w, accept w = true → accept (flipAt i w) = false) :
    let R := model.component z
    let r := R.probVal (complement accept)
    QProb.LE (R.probVal (tripleMismatch (model.modalWord z))) (QProb.scale (n*n*n) (QProb.mul r (QProb.mul r r))) := by
  let R := model.component z
  let x := model.modalWord z
  let r := R.probVal (complement accept)
  let law := fun t => QProb.bernoulliRecord (model.chance z t) (model.bounded z t)
  let mismatch := fun t b => decide (b ≠ x t)
  let p := fun t => minorMass (model.chance z t)
  have coord (t : Fin n) : QProb.Equiv ((law t).probVal (mismatch t)) (p t) := by
    refine QProb.equiv_trans (QProb.equiv_symm (record_coordinate_probVal n Bool law t (mismatch t))) ?_
    exact modalCoordinate_error model z t
  have point (ijk : Fin n × Fin n × Fin n) (_ : ijk ∈ triples n) :
      QProb.LE (R.probVal (tripleTest x ijk)) (QProb.mul r (QProb.mul r r)) := by
    rcases ijk with ⟨i,j,k⟩
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have eq : tripleTest x (i,j,k) = fun w => mismatch i (w i) && (mismatch j (w j) && mismatch k (w k)) := by
        funext w
        simp only [tripleTest, decide_eq_true h, Bool.true_and, mismatch]
      rw [eq]
      have independent := record_three_coordinates law i j k h.1 h.2.1 h.2.2 (mismatch i) (mismatch j) (mismatch k)
      have terms := QProb.equiv_trans independent (QProb.mul_congr (coord i) (QProb.mul_congr (coord j) (coord k)))
      have le (t : Fin n) : QProb.LE (p t) r :=
        model.minor_le_excluded_flip_rejection z t accept (separated t)
      exact QProb.le_congr (QProb.equiv_symm terms) (QProb.equiv_refl _)
        (QProb.mul_le_mul (le i) (QProb.mul_le_mul (le j) (le k)))
    · have impossible : tripleTest x (i,j,k) = fun _ => false := by
        funext w
        simp only [tripleTest, decide_eq_false h, Bool.false_and]
      rw [impossible]
      exact QProb.le_congr (QProb.equiv_symm R.probVal_false) (QProb.equiv_refl _) (QProb.zero_le _)
  have bound := probVal_unionList_map_le R (tripleTest x) (triples n) (QProb.mul r (QProb.mul r r)) point
  have count : (triples n).length = n*n*n := by
    have outer (i : Fin n) : ((List.finRange n).flatMap (fun j =>
        (List.finRange n).map (fun k => (i,j,k)))).length = n*n := by
      rw [length_flatMap_of_length _ _ n (by intro _; rw [List.length_map, List.length_finRange]), List.length_finRange]
    unfold triples
    rw [length_flatMap_of_length _ _ (n*n) outer, List.length_finRange]
    ac_rfl

  rw [count] at bound
  exact bound

namespace Code

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n) (z : Z)

private theorem bit_not_of_ne {a b : Bool} (unlike : a ≠ b) : a = (!b) := by
  cases a <;> cases b <;> first | rfl | exact False.elim (unlike rfl)

/-- Every accepted off-mode word is either a double flip in the local
graph, or it requires errors at three distinct coordinates. -/
theorem transfer_local_contained (accepted : code.accept (model.modalWord z) = true) (w : Word n)
    (live : code.accept w = true) (unlike : w ≠ model.modalWord z) :
    union (membershipEvent (code.twoFlipWords (model.modalWord z))) (tripleMismatch (model.modalWord z)) w = true := by
  let x := model.modalWord z
  obtain ⟨i,j,apart,first,second⟩ := two_different code.accept code.flip_rejected x w accepted live unlike
  cases tail : tripleMismatch x w
  · have same : w = doubleFlip x i j := by
      funext k
      by_cases ki : k = i
      · subst k
        simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ apart]
        exact bit_not_of_ne first
      · by_cases kj : k = j
        · subst k
          simp only [doubleFlip, flipAt_else _ _ _ ki, flipAt_here]
          exact bit_not_of_ne second
        · rw [doubleFlip, flipAt_else _ _ _ ki, flipAt_else _ _ _ kj]
          apply Decidable.byContradiction
          intro third
          rw [tripleMismatch_of_three i j k apart (Ne.symm ki) (Ne.symm kj) first second third] at tail
          cases tail
    have listed : w ∈ code.twoFlipWords x :=
      same.symm ▸ code.twoFlipWords_contains x i j apart (same ▸ live)
    change (membershipEvent (code.twoFlipWords x) w || tripleMismatch x w) = true
    rw [show membershipEvent (code.twoFlipWords x) w = true from decide_eq_true listed]
    rfl
  · change (membershipEvent (code.twoFlipWords x) w || tripleMismatch x w) = true
    rw [tail, Bool.or_true]

/-- The probability of an accepted transfer away from a component's
modal word, weighted by that component's modal probability, is bounded
by the clique factor times squared conditional rejection, plus the
explicit probability of at least three simultaneous errors. -/
theorem transfer_local_weighted_le (many : 2 ≤ code.grid.cells.length)
    (accepted : code.accept (model.modalWord z) = true) :
    let R := model.component z
    let x := model.modalWord z
    let r := R.probVal (complement code.accept)
    let off := R.probVal (fun w => code.accept w && decide (w ≠ x))
    QProb.LE (QProb.mul (R.probVal (singletonEvent x)) off)
      (QProb.add (QProb.mul (code.maxCliqueFactor many) (QProb.mul r r))
        (QProb.scale (n*n*n) (QProb.mul r (QProb.mul r r)))) := by
  let R := model.component z
  let x := model.modalWord z
  let r := R.probVal (complement code.accept)
  let m := R.probVal (singletonEvent x)
  let E := membershipEvent (code.twoFlipWords x)
  let F := tripleMismatch x
  have inside := R.probVal_mono (fun w => code.accept w && decide (w ≠ x)) (union E F) (fun w yes =>
    code.transfer_local_contained model z accepted w (Bool.and_eq_true_iff.mp yes).1
      (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2))
  have split := QProb.le_trans inside (probVal_union_le R E F)
  have weight := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
    (QProb.mul_le_mul (QProb.le_refl m) split)
  have tail := QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
    (QProb.mul_le_mul (R.probVal_le_one (singletonEvent x)) (model.tripleMismatch_le_cube z code.accept code.flip_rejected))
  exact QProb.le_trans weight (QProb.add_le_add (code.twoFlip_mass_weighted_le model z many accepted) tail)

/-- Removing the modal-probability factor costs only a cubic
correction. The missing modal mass is at most `n r`, while the
accepted transfer itself is already at most `n² r²`. This form
works even without a lower bound on the component's modal mass. -/
theorem transfer_local_cubic_le (many : 2 ≤ code.grid.cells.length)
    (accepted : code.accept (model.modalWord z) = true) :
    let R := model.component z
    let x := model.modalWord z
    let r := R.probVal (complement code.accept)
    QProb.LE (R.probVal (fun w => code.accept w && decide (w ≠ x)))
      (QProb.add (QProb.mul (code.maxCliqueFactor many) (QProb.mul r r))
        (QProb.scale (2*(n*n*n)) (QProb.mul r (QProb.mul r r)))) := by
  let R := model.component z
  let x := model.modalWord z
  let r := R.probVal (complement code.accept)
  let m := R.probVal (singletonEvent x)
  let off := R.probVal (fun w => code.accept w && decide (w ≠ x))
  let tail := QProb.scale (n*n*n) (QProb.mul r (QProb.mul r r))
  let leading := QProb.mul (code.maxCliqueFactor many) (QProb.mul r r)
  have different : (fun w => !(singletonEvent x w)) = fun w => decide (w ≠ x) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  have complement := (⟨R⟩ : Distro (Word n)).probVal_complement_balance (singletonEvent x)
  rw [different] at complement
  have square := model.modal_transfer_bound z code.accept code.flip_rejected accepted
  have modal := model.modalWord_error_le z code.accept code.flip_rejected
  have balance : QProb.LE QProb.one (QProb.add m (QProb.scale n r)) :=
    QProb.le_congr complement (QProb.equiv_refl _) (QProb.add_le_add (QProb.le_refl m) modal)
  have multiplied := QProb.mul_le_mul balance (QProb.le_refl off)
  have spread : QProb.Equiv (QProb.mul (QProb.add m (QProb.scale n r)) off)
      (QProb.add (QProb.mul m off) (QProb.mul (QProb.scale n r) off)) :=
    QProb.add_mul_distrib _ _ _
  have split := QProb.le_congr (QProb.one_mul _) spread multiplied
  have regroup : QProb.Equiv (QProb.mul (QProb.scale n r)
      (QProb.scale (n*n) (QProb.mul r r))) tail := by
    simp only [tail, QProb.Equiv, QProb.mul, QProb.scale, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have remainder : QProb.LE (QProb.mul (QProb.scale n r) off) tail :=
    QProb.le_congr (QProb.equiv_refl _) regroup (QProb.mul_le_mul (QProb.le_refl (QProb.scale n r)) square)
  have result := QProb.le_trans split (QProb.add_le_add
    (code.transfer_local_weighted_le model z many accepted) remainder)
  have merged : QProb.Equiv (QProb.add tail tail)
      (QProb.scale (2*(n*n*n)) (QProb.mul r (QProb.mul r r))) := by
    apply QProb.equiv_trans (QProb.add_mk_same_den tail.den tail.den_pos tail.num tail.num)
    simp only [tail, QProb.Equiv, QProb.scale, Nat.two_mul, Nat.add_mul, Nat.mul_assoc]
  exact QProb.le_congr (QProb.equiv_refl _)
    (QProb.equiv_trans (QProb.add_assoc leading tail tail) (QProb.add_congr (QProb.equiv_refl _) merged)) result

end Code

end Thesis.Probability.Distros.SharedSeedAcceptance
