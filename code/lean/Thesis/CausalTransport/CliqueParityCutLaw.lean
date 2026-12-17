import Thesis.CausalTransport.ParityCutRecovery

namespace Thesis.Causality.CliqueParityMoments

open Probability FiniteProbRecord
open Probability.RationalMonomial (product product_congr)
open ParityCutRecovery (Edges cut cutMass)
open ParitySourceFactorization (xorOn xorOn_congr xorOn_xor xorOn_swap and_xorOn xorOn_append)
open ProjectedHiddenDAGModel (cliqueParityReadout)

/-!
# Nonnegative edge means and signed cut moments

A negative source mean can be made positive by flipping its bit and
toggling both endpoint offsets. We express that transformation in the
moment law. Zero means survive the same identities.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}

def signed (negative : Bool) (value : QProb) : SignedRatio :=
  ⟨if negative then -(value.num : Int) else value.num, value.den, value.den_pos⟩

private def negative (value : SignedRatio) : Bool := decide (value.num < 0)

private theorem signed_magnitude (value : SignedRatio) :
    SignedRatio.Equiv (signed (negative value) value.magnitude) value := by
  by_cases below : value.num < 0
  · simp only [negative, decide_eq_true below, signed, if_true, SignedRatio.Equiv,
      SignedRatio.magnitude, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt below), Int.neg_neg]
  · simp only [negative, decide_eq_false below, signed, Bool.false_eq_true, if_false, SignedRatio.Equiv,
      SignedRatio.magnitude, Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt below)]

theorem signed_congr (sign : Bool) {left right : QProb} (same : left.Equiv right) :
    SignedRatio.Equiv (signed sign left) (signed sign right) := by
  have crossed := congrArg (fun n : Nat => (n : Int)) same
  simp only [Int.natCast_mul] at crossed
  cases sign
  · exact crossed
  · simp only [signed, if_true, SignedRatio.Equiv, Int.neg_mul]
    rw [crossed]

private theorem signed_mul (a b : Bool) (left right : QProb) :
    SignedRatio.Equiv (SignedRatio.mul (signed a left) (signed b right))
      (signed (Bool.xor a b) (QProb.mul left right)) := by
  cases a <;> cases b <;>
    simp only [signed, SignedRatio.Equiv, SignedRatio.mul, QProb.mul, Int.natCast_mul, if_true,
      Bool.false_eq_true, if_false, Bool.xor_false, Bool.false_xor, Bool.xor_self, Int.mul_neg, Int.neg_mul, Int.neg_neg]

private theorem signed_product (count : Nat) (signs : Word count) (rates : Fin count → QProb) :
    SignedRatio.Equiv (product count (fun i => signed (signs i) (rates i)))
      (signed (xorOn (List.finRange count) signs) (FiniteProduct.qProduct count rates)) := by
  induction count with
  | zero => exact SignedRatio.equiv_refl _
  | succ count ih =>
    change SignedRatio.Equiv
      (SignedRatio.mul (signed (signs (Fin.last count)) (rates (Fin.last count)))
        (product count (fun i => signed (signs i.castSucc) (rates i.castSucc)))) _
    refine SignedRatio.equiv_trans
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (ih (fun i => signs i.castSucc) (fun i => rates i.castSucc))) ?_
    have ordered : xorOn (List.finRange (count + 1)) signs =
        Bool.xor (signs (Fin.last count)) (xorOn (List.finRange count) (fun i => signs i.castSucc)) := by
      rw [List.finRange_succ_last, xorOn_append]
      have mapped : xorOn ((List.finRange count).map Fin.castSucc) signs =
          xorOn (List.finRange count) (fun i => signs i.castSucc) := by
        unfold xorOn
        rw [List.foldr_map]
      rw [mapped]
      change Bool.xor _ (Bool.xor (signs (Fin.last count)) false) = _
      rw [Bool.xor_false, Bool.xor_comm]
    rw [ordered]
    exact signed_mul _ _ _ _

private def first (graph : ObservedGraph S) (index : Fin graph.cliqueRootCount) : Option (Fin S.count) :=
  (List.finRange S.count).find? (graph.cliqueRootMask index)

private def second (graph : ObservedGraph S) (index : Fin graph.cliqueRootCount) (left : Fin S.count) :
    Option (Fin S.count) :=
  (List.finRange S.count).find? (fun right => graph.cliqueRootMask index right && decide (right ≠ left))

/-- Empty and singleton cliques have no edge endpoints. -/
def cliqueEdges (graph : ObservedGraph S) : Edges S.count graph.cliqueRootCount :=
  fun i => (first graph i).bind (fun left => (second graph i left).map (fun right => (left, right)))

theorem small_of_none (index : Fin graph.cliqueRootCount) (absent : cliqueEdges graph index = none) :
    ∀ x y, graph.cliqueRootMask index x = true → graph.cliqueRootMask index y = true → x = y := by
  intro x y atX atY
  unfold cliqueEdges at absent
  cases found : first graph index with
  | none =>
    have impossible := List.find?_eq_none.mp found x (List.mem_finRange x)
    exact False.elim (impossible atX)
  | some left =>
    rw [found, Option.bind_some] at absent
    have empty : second graph index left = none := by
      cases tested : second graph index left with
      | none => rfl
      | some _ =>
        simp only [tested, Option.map] at absent
        cases absent
    have same (v : Fin S.count) (inside : graph.cliqueRootMask index v = true) : v = left := by
      by_cases eq : v = left
      · exact eq
      · have falseTest := List.find?_eq_none.mp empty v (List.mem_finRange v)
        exact False.elim (falseTest (Bool.and_eq_true_iff.mpr ⟨inside, decide_eq_true eq⟩))
    exact (same x atX).trans (same y atY).symm

private theorem incidence_of_some (triangleFree : graph.TriangleFree)
    (index : Fin graph.cliqueRootCount) {left right : Fin S.count}
    (ends : cliqueEdges graph index = some (left, right)) :
    left ≠ right ∧ ∀ vertex, graph.cliqueRootMask index vertex = (decide (vertex = left) || decide (vertex = right)) := by
  unfold cliqueEdges at ends
  cases found : first graph index with
  | none => rw [found] at ends; cases ends
  | some a =>
    rw [found, Option.bind_some] at ends
    cases tested : second graph index a with
    | none => rw [tested] at ends; cases ends
    | some b =>
      rw [tested] at ends
      have atLeft : graph.cliqueRootMask index a = true := List.find?_some found
      have selected := List.find?_some tested
      have atRight := Bool.and_eq_true_iff.mp selected
      have different := Ne.symm (of_decide_eq_true atRight.2)
      cases ends
      exact ⟨different, graph.clique_eq_pair triangleFree (graph.cliqueRootMask_valid index)
        different atLeft atRight.1⟩

private theorem parity_pair {left right : Fin n} (different : left ≠ right) (mask : Word n) :
    selectedParity mask (fun v => decide (v = left) || decide (v = right)) =
      Bool.xor (mask left) (mask right) := by
  let a := fun v : Fin n => if v = left then mask left else false
  let b := fun v : Fin n => if v = right then mask right else false
  have same :
      (fun v => mask v && (decide (v = left) || decide (v = right))) = fun v => Bool.xor (a v) (b v) := by
    funext v
    by_cases atLeft : v = left
    · subst v
      simp [a, b, different]
    · by_cases atRight : v = right
      · subst v
        simp [a, b, atLeft]
      · simp [a, b, atLeft, atRight]
  have atA : xorOn (List.finRange n) a = mask left := by
    refine (ParitySourceFactorization.xorOn_eq_at_single a left
      (fun v other => by simp [a, other])).trans ?_
    simp [a]
  have atB : xorOn (List.finRange n) b = mask right := by
    refine (ParitySourceFactorization.xorOn_eq_at_single b right
      (fun v other => by simp [b, other])).trans ?_
    simp [b]
  unfold selectedParity
  rw [same, xorOn_xor, atA, atB]

theorem cut_eq_selected {triangleFree : graph.TriangleFree} (mask : Word S.count) (i : Fin graph.cliqueRootCount)
    {left right : Fin S.count} (ends : cliqueEdges graph i = some (left,right)) :
    cut mask (cliqueEdges graph i) = selectedParity mask (graph.cliqueRootMask i) := by
  obtain ⟨different, incidence⟩ := incidence_of_some triangleFree i ends
  rw [ends, show graph.cliqueRootMask i = _ from funext incidence, parity_pair different]
  rfl

private theorem mean_num (law : FiniteProbRecord Bool) :
    (mean law).num = (law.den : Int) - 2 * ((law.probVal id).num : Int) := by
  have split := eventMass_add_complement law.atoms id
  rw [law.total_mass] at split
  change law.signedMass (fun bit => characterSign (id bit)) = _
  rw [signedMass_character law id]
  change ((law.probVal id).num + (law.probVal (fun b => !id b)).num : Nat) = law.den at split
  change ((law.probVal (fun b => !id b)).num : Int) - ((law.probVal id).num : Int) = _
  omega

theorem mean_unit (law : FiniteProbRecord Bool) : (mean law).magnitude.LE QProb.one := by
  have formula := mean_num law
  have bounded := eventMass_le_totalMass law.atoms id
  rw [law.total_mass] at bounded
  change (law.probVal id).num ≤ law.den at bounded
  change (mean law).num.natAbs * 1 ≤ 1 * law.den
  rw [Nat.mul_one, Nat.one_mul]
  rcases Int.natAbs_eq (mean law).num with h | h <;> omega

private theorem mean_one (law : FiniteProbRecord Bool) (zero : (law.probVal id).num = 0) :
    SignedRatio.Equiv (mean law) SignedRatio.one := by
  simp only [SignedRatio.Equiv, SignedRatio.one, mean_num, zero, Int.natCast_zero,
    Int.mul_zero, Int.sub_zero, Int.natCast_one, Int.mul_one, Int.one_mul]
  rfl

def parityLaw (graph : ObservedGraph S) (offset : Word S.count)
    (factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool) : FiniteProbRecord (Word S.count) :=
  (FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).map (cliqueParityReadout graph offset)

private def shifted (graph : ObservedGraph S) (offset : Word S.count)
    (signs : Word graph.cliqueRootCount) (vertex : Fin S.count) : Bool :=
  Bool.xor (offset vertex) (xorOn (List.finRange graph.cliqueRootCount)
    (fun i => graph.cliqueRootMask i vertex && signs i))

/-- Move signs to vertex offsets and retain only nonnegative means on the
edges. This is a whole moment law, including masks with zero moment. -/
theorem magnitude_moment_form (triangleFree : graph.TriangleFree)
    (factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool)
    (small : ∀ i, cliqueEdges graph i = none → ((factors i).probVal id).num = 0)
    (offset : Word S.count) :
    ∃ shiftedOffset, ∀ mask,
      (moment (parityLaw graph offset factors) mask).Equiv
        (signed (selectedParity mask shiftedOffset)
          (cutMass (cliqueEdges graph) (fun i => (mean (factors i)).magnitude) mask)) := by
  let signs := fun i => negative (mean (factors i))
  refine ⟨shifted graph offset signs, fun mask => ?_⟩
  let rates := fun i => (mean (factors i)).magnitude
  let active := fun i => cut mask (cliqueEdges graph i)
  let usedSign := fun i => active i && signs i
  let usedRate := fun i => if active i then rates i else QProb.one
  have law := moment_readout graph.cliqueRootMask offset factors mask
  have normalized (i : Fin graph.cliqueRootCount) :
      SignedRatio.Equiv (if selectedParity mask (graph.cliqueRootMask i) then mean (factors i) else SignedRatio.one)
        (signed (usedSign i) (usedRate i)) := by
    cases ends : cliqueEdges graph i with
    | none =>
      have inactive : active i = false := by change cut mask (cliqueEdges graph i) = false; rw [ends]; rfl
      simp only [usedSign, usedRate, inactive, Bool.false_and, Bool.false_eq_true, if_false]
      cases enters : selectedParity mask (graph.cliqueRootMask i) with
      | false => exact SignedRatio.equiv_refl _
      | true => exact mean_one (factors i) (small i ends)
    | some ends' =>
      obtain ⟨left, right⟩ := ends'
      have agrees : selectedParity mask (graph.cliqueRootMask i) = active i :=
        (cut_eq_selected (triangleFree := triangleFree) mask i ends).symm
      rw [agrees]
      cases included : active i with
      | false => simp only [usedSign, usedRate, included, Bool.false_and, Bool.false_eq_true, if_false]
                 exact SignedRatio.equiv_refl _
      | true => simp only [usedSign, usedRate, included, Bool.true_and, if_true]
                exact SignedRatio.equiv_symm (signed_magnitude (mean (factors i)))
  have shift : selectedParity mask (shifted graph offset signs) =
      Bool.xor (selectedParity mask offset) (xorOn (List.finRange graph.cliqueRootCount) usedSign) := by
    unfold shifted selectedParity
    have distributed :
        (fun v => mask v && (Bool.xor (offset v) (xorOn (List.finRange graph.cliqueRootCount)
          (fun i => graph.cliqueRootMask i v && signs i)))) =
        fun v => Bool.xor (mask v && offset v) (xorOn (List.finRange graph.cliqueRootCount)
          (fun i => mask v && (graph.cliqueRootMask i v && signs i))) := by
      funext v
      cases mask v <;> simp only [Bool.true_and, Bool.false_and, Bool.false_xor, ParitySourceFactorization.xorOn_false]
    rw [distributed, xorOn_xor, xorOn_swap]
    apply congrArg (Bool.xor _)
    apply xorOn_congr
    intro i _
    have localFactor : xorOn (List.finRange S.count) (fun v => mask v && (graph.cliqueRootMask i v && signs i)) =
        (selectedParity mask (graph.cliqueRootMask i) && signs i) := by
      unfold selectedParity
      rw [Bool.and_comm, and_xorOn]
      apply xorOn_congr
      intro v _
      cases mask v <;> cases graph.cliqueRootMask i v <;> cases signs i <;> rfl
    rw [localFactor]
    cases ends : cliqueEdges graph i with
    | none =>
      have nonnegative : signs i = false := by
        have exactMoment := mean_one (factors i) (small i ends)
        change (mean (factors i)).num * 1 = 1 * ((mean (factors i)).den : Int) at exactMoment
        simp only [Int.mul_one, Int.one_mul] at exactMoment
        change decide ((mean (factors i)).num < 0) = false
        rw [exactMoment, decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))]
      simp [usedSign, nonnegative]
    | some ends' =>
      obtain ⟨left,right⟩ := ends'
      rw [← cut_eq_selected (triangleFree := triangleFree) mask i ends]
  change (moment (parityLaw graph offset factors) mask).Equiv _
  refine SignedRatio.equiv_trans law ?_
  have equality :
      (⟨characterSign (selectedParity mask offset), 1, by decide⟩ : SignedRatio) =
        signed (selectedParity mask offset) QProb.one := by
    cases selectedParity mask offset <;> rfl
  rw [equality, shift]
  refine SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _)
    (SignedRatio.equiv_trans (product_congr _ _ _ normalized) (signed_product _ usedSign usedRate))) ?_
  exact SignedRatio.equiv_trans (signed_mul _ _ _ _) (signed_congr _ (QProb.one_mul _))

/-- The probability of a false bit is ((1+w)/2), so its signed mean
is (w). The two natural weights sum to the positive denominator. -/
def bitLaw (rate : QProb) (unit : rate.num ≤ rate.den) : FiniteProbRecord Bool where
  atoms := [(false, rate.den + rate.num), (true, rate.den - rate.num)]
  den := 2 * rate.den
  den_pos := Nat.mul_pos (by decide) rate.den_pos
  total_mass := by
    change (rate.den + rate.num) + (rate.den - rate.num + 0) = 2 * rate.den
    omega

private theorem bitLaw_mean (rate : QProb) (unit : rate.num ≤ rate.den) :
    SignedRatio.Equiv (mean (bitLaw rate unit)) (signed false rate) := by
  have trueMass : ((bitLaw rate unit).probVal id).num = rate.den - rate.num := by
    change eventMass (bitLaw rate unit).atoms id = _
    rfl
  change (mean (bitLaw rate unit)).num * (rate.den : Int) = (rate.num : Int) * ((2 * rate.den : Nat) : Int)
  rw [mean_num, trueMass]
  have sub := Nat.sub_add_cancel unit
  change (((2 * rate.den : Nat) : Int) - 2 * ((rate.den - rate.num : Nat) : Int)) * (rate.den : Int) = _
  have numerator : ((2 * rate.den : Nat) : Int) - 2 * ((rate.den - rate.num : Nat) : Int) =
      2 * (rate.num : Int) := by omega
  rw [numerator, Int.natCast_mul]
  ac_rfl

/-- Predict the signed moments directly from edge means and offsets. -/
def predicted (edges : Edges vertices sources) (rates : Fin sources → QProb)
    (offset mask : Word vertices) : SignedRatio :=
  signed (selectedParity mask offset) (cutMass edges rates mask)

theorem moment_bitLaw (triangleFree : graph.TriangleFree)
    (rates : Fin graph.cliqueRootCount → QProb) (bounds : ∀ i, (rates i).num ≤ (rates i).den)
    (small : ∀ i, cliqueEdges graph i = none → rates i = QProb.one)
    (offset mask : Word S.count) :
    (moment (parityLaw graph offset (fun i => bitLaw (rates i) (bounds i))) mask).Equiv
      (predicted (cliqueEdges graph) rates offset mask) := by
  let factors := fun i => bitLaw (rates i) (bounds i)
  let usedRate := fun i => if cut mask (cliqueEdges graph i) then rates i else QProb.one
  have source (i : Fin graph.cliqueRootCount) :
      SignedRatio.Equiv (if selectedParity mask (graph.cliqueRootMask i) then mean (factors i) else SignedRatio.one)
        (signed false (usedRate i)) := by
    cases ends : cliqueEdges graph i with
    | none =>
      have inactive : cut mask (cliqueEdges graph i) = false := by rw [ends]; rfl
      simp only [usedRate, inactive, Bool.false_eq_true, if_false]
      split
      · exact SignedRatio.equiv_trans (bitLaw_mean (rates i) (bounds i))
          (signed_congr false (small i ends ▸ QProb.equiv_refl QProb.one))
      · exact SignedRatio.equiv_refl _
    | some e =>
      obtain ⟨left,right⟩ := e
      rw [← cut_eq_selected (triangleFree := triangleFree) mask i ends]
      cases chosen : cut mask (cliqueEdges graph i)
      · simp only [usedRate, chosen, Bool.false_eq_true, if_false]
        exact SignedRatio.equiv_refl _
      · simpa only [usedRate, chosen, if_true] using bitLaw_mean (rates i) (bounds i)
  have combined := SignedRatio.equiv_trans (product_congr _ _ _ source)
    (signed_product _ (fun _ => false) usedRate)
  rw [ParitySourceFactorization.xorOn_false] at combined
  have law := moment_readout graph.cliqueRootMask offset factors mask
  refine SignedRatio.equiv_trans law ?_
  have equality :
      (⟨characterSign (selectedParity mask offset), 1, by decide⟩ : SignedRatio) =
        signed (selectedParity mask offset) QProb.one := by
    cases selectedParity mask offset <;> rfl
  rw [equality]
  refine SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) combined) ?_
  have exactSigns := signed_mul (selectedParity mask offset) false QProb.one
    (FiniteProduct.qProduct graph.cliqueRootCount usedRate)
  rw [Bool.xor_false] at exactSigns
  exact SignedRatio.equiv_trans exactSigns (signed_congr _ (QProb.one_mul _))

end Thesis.Causality.CliqueParityMoments
