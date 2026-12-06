import Thesis.Probability.Distros.SharedSeedCertain
import Thesis.Probability.Distros.PointMass

/-!
Identical Bernoulli factors are a useful zero-seed benchmark. Every
word on a weight slice has the same product mass, including if that
slice has zero total mass. Conditioning is used only when the rate
is positive. The normalizer and count numerator reuse the actual
Bernoulli product proof behind the binomial distribution.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance iidWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The single Bernoulli product with the supplied common parameter. -/
def iidWitness (n : Nat) (chance : QProb) (bounded : QProb.LE chance QProb.one) : Protocol Unit n where
  seed := Distro.pointMass ()
  grid := ⟨[()], by decide⟩
  support := by intro atom _ _; cases atom.1; simp
  chance := fun _ _ => chance
  bounded := fun _ _ => bounded

theorem iidWitness_cost (n : Nat) (chance : QProb) (bounded : QProb.LE chance QProb.one) :
    ExactLog.Equiv (iidWitness n chance bounded).cost ExactLog.zero := by
  change ExactLog.Equiv (ExactLog.listSum [entropyTerm ((Distro.pointMass ()).pmf ())]) ExactLog.zero
  decide

/-- Repeated labels and zero ticket atoms in the seed record do not
matter if its aggregate mass is one at a specified label. -/
theorem Protocol.proposal_of_seed_one [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (certain : QProb.Equiv (model.seed.pmf z) QProb.one) (event : Event (Word n)) :
    QProb.Equiv (model.proposal.probVal event) ((model.component z).probVal event) := by
  let zEvent : Event Z := singletonEvent z
  have partition := eventMass_add_complement model.seed.record.atoms zEvent
  rw [model.seed.record.total_mass] at partition
  have only : eventMass model.seed.record.atoms zEvent = model.seed.record.den := by
    simpa only [Distro.pmf, probVal, QProb.Equiv, QProb.one, Nat.mul_one, Nat.one_mul] using certain
  have rejectedNone : eventMass model.seed.record.atoms (fun x => !zEvent x) = 0 := by omega
  have support : model.seed.AlmostSurely (fun x => x = z) := by
    intro atom member live
    by_cases same : atom.1 = z
    · exact same
    · have invalid : (!zEvent atom.1) = true := by simp [zEvent, singletonEvent, same]
      have positive := (eventMass_pos_iff_exists_atom model.seed.record.atoms
        (fun x => !zEvent x)).mpr ⟨atom, member, live, invalid⟩
      omega
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event model.seed.record model.component event) ?_
  refine SignedRatio.equiv_trans (model.seed.rationalExpectation_congr_positive _ _
    (fun atom member live => ?_)) (model.seed.rationalExpectation_constant _)
  rw [support atom member live]
  exact SignedRatio.equiv_refl _

theorem iidWitness_event (n : Nat) (chance : QProb) (bounded : QProb.LE chance QProb.one)
    (event : Event (Word n)) :
    QProb.Equiv ((iidWitness n chance bounded).proposal.probVal event)
      (((iidWitness n chance bounded).component ()).probVal event) :=
  (iidWitness n chance bounded).proposal_of_seed_one () (by
    change QProb.Equiv ((Distro.pointMass ()).pmf ()) QProb.one
    decide) event

/-- Exact rational acceptance probability of a Bernoulli product on a
Hamming slice. The numerator is a binomial term at the stored parameters. -/
def iidRate (n : Nat) (k : Fin (n + 1)) (chance : QProb) : QProb :=
  ⟨Combinatorics.binomTerm n chance.num (chance.den - chance.num) k.val,
    chance.den ^ n, Nat.pow_pos chance.den_pos⟩

theorem iidComponent_rate (n : Nat) (k : Fin (n + 1)) (chance : QProb)
    (bounded : QProb.LE chance QProb.one) :
    QProb.Equiv (((iidWitness n chance bounded).component ()).probVal (sliceEvent n k))
      (iidRate n k chance) := by
  have joined := Nat.sub_add_cancel (num_le_den bounded)
  let positive : 0 < (chance.den - chance.num) + chance.num := joined.symm ▸ chance.den_pos
  have select : sliceEvent n k = (fun word : Word n => decide (trueCount n word = k.val)) := by
    funext word
    apply Bool.eq_iff_iff.mpr
    simp only [sliceEvent, decide_eq_true_eq]
    exact ⟨fun eq => congrArg Fin.val eq, fun eq => Fin.ext eq⟩
  have mass := trueCount_mass n chance.num (chance.den - chance.num) positive k.val
  have den := bernoulliProduct_den n chance.num (chance.den - chance.num) positive
  simp only [joined] at den
  change QProb.Equiv
    ⟨eventMass (bernoulliProductAtoms n chance.num (chance.den - chance.num) positive) (sliceEvent n k),
      denominator n (fun _ => Bool) (fun _ => (bernoulliDistro chance.num (chance.den - chance.num) positive).record),
      _⟩ (iidRate n k chance)
  simp only [select, mass, den]
  exact QProb.equiv_refl _

theorem iidWitness_rate (n : Nat) (k : Fin (n + 1)) (chance : QProb)
    (bounded : QProb.LE chance QProb.one) :
    QProb.Equiv ((iidWitness n chance bounded).acceptance k) (iidRate n k chance) :=
  QProb.equiv_trans (iidWitness_event n chance bounded (sliceEvent n k))
    (iidComponent_rate n k chance bounded)

private def bitMass (p : QProb) (bit : Bool) : QProb := if bit then p else otherMass p

private theorem bitLaw_pmf_bitMass (p : QProb) (bounded : QProb.LE p QProb.one) (bit : Bool) :
    QProb.Equiv ((bitLaw p bounded).pmf bit) (bitMass p bit) := by
  cases bit
  · exact bitLaw_pmf_false p bounded
  · exact bitLaw_pmf_true p bounded

private theorem iidProduct_mass (n : Nat) (p : QProb) (word : Word n) :
    qProduct n (fun i => bitMass p (word i)) =
      (⟨p.num ^ trueCount n word * (p.den - p.num) ^ (n - trueCount n word),
        p.den ^ n, Nat.pow_pos p.den_pos⟩ : QProb) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let front := fun i : Fin n => word i.castSucc
    let used := trueCount n front
    have within := trueCount_le n front
    change QProb.mul (bitMass p (word (Fin.last n))) (qProduct n (fun i => bitMass p (front i))) = _
    rw [ih front]
    cases bit : word (Fin.last n)
    · have total : trueCount (n + 1) word = used := by simp [trueCount, front, used, bit]
      have unused : n + 1 - used = (n - used) + 1 := by omega
      simp only [bitMass, Bool.false_eq_true, if_false, otherMass, total, unused, QProb.mul,
        Nat.pow_succ]
      congr 1 <;> ac_rfl
    · have total : trueCount (n + 1) word = used + 1 := by simp [trueCount, front, used, bit]
      have unused : n + 1 - (used + 1) = n - used := by omega
      simp only [bitMass, if_true, total, unused, QProb.mul, Nat.pow_succ]
      congr 1 <;> ac_rfl

/-- The probability of a specified word of a fixed count under the
single product. This equality never divides by the slice probability. -/
theorem iidWitness_slice_word (n : Nat) (k : Fin (n + 1)) (chance : QProb)
    (bounded : QProb.LE chance QProb.one) (word : Word n) (included : word ∈ (sliceGrid n k).cells) :
    QProb.Equiv ((iidWitness n chance bounded).proposal.probVal (singletonEvent word))
      ⟨chance.num ^ k.val * (chance.den - chance.num) ^ (n - k.val),
        chance.den ^ n, Nat.pow_pos chance.den_pos⟩ := by
  let model := iidWitness n chance bounded
  have used : trueCount n word = k.val :=
    congrArg Fin.val (of_decide_eq_true ((mem_sliceGrid word k).mp included))
  refine QProb.equiv_trans (iidWitness_event n chance bounded (singletonEvent word)) ?_
  refine QProb.equiv_trans (model.component_word () word) ?_
  refine QProb.equiv_trans (qProduct_congr n (fun i => bitLaw_pmf_bitMass chance bounded (word i))) ?_
  rw [iidProduct_mass, used]
  exact QProb.equiv_refl _

theorem iidWitness_uniform (n : Nat) (k : Fin (n + 1)) (chance : QProb)
    (bounded : QProb.LE chance QProb.one) : (iidWitness n chance bounded).UniformOnAcceptance k := by
  intro word included
  rw [sliceGrid_length]
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
    (iidWitness_slice_word n k chance bounded word included)) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (iidWitness_rate n k chance bounded))
  simp only [QProb.Equiv, QProb.mul, QProb.ofNat, iidRate, Combinatorics.binomTerm, Nat.one_mul, Nat.mul_assoc]

end Thesis.Probability.Distros.SharedSeedAcceptance
