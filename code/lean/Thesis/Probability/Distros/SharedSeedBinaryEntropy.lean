import Thesis.Probability.Distros.SharedSeedCostBounds
import Thesis.Probability.Distros.EntropyConcavity
import Thesis.Probability.ConstructivePermutation
import Thesis.Probability.Reindexing

/-!
# Binary entropy and the sharp entropy consequence of a mass cap

If the mass of every seed label is at most `t` with `1/2 ≤ t ≤ 1`,
the entropy is at least that of `(t, 1-t)`. Above half, retain the
largest label and group the rest. Below half, each positive label has
at least one bit of surprisal. This bounds arbitrary finite seed
alphabets and does not assume the optimizer has two labels.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

def half : QProb := ⟨1, 2, by decide⟩

theorem num_le_den {p : QProb} (bounded : QProb.LE p QProb.one) : p.num ≤ p.den := by
  simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using bounded

/-- Rational complement, sharing the given denominator. All uses as
a complement take place on the closed unit interval. -/
def otherMass (p : QProb) : QProb := ⟨p.den - p.num, p.den, p.den_pos⟩

theorem otherMass_bounded (p : QProb) : QProb.LE (otherMass p) QProb.one := by
  simpa only [otherMass, QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using Nat.sub_le p.den p.num

theorem otherMass_involutive (p : QProb) (bounded : QProb.LE p QProb.one) :
    otherMass (otherMass p) = p := by
  cases p with
  | mk num den positive =>
    have within := num_le_den bounded
    change (⟨den - (den - num), den, positive⟩ : QProb) = ⟨num, den, positive⟩
    rw [Nat.sub_sub_self within]

/-- Binary entropy in bits with both zero-mass conventions inherited from
`entropyTerm`. The bound for its argument is needed only in the theorems. -/
def binaryEntropy (p : QProb) : ExactLog :=
  ExactLog.add (entropyTerm p) (entropyTerm (otherMass p))

theorem binaryEntropy_symm (p : QProb) (bounded : QProb.LE p QProb.one) :
    ExactLog.Equiv (binaryEntropy (otherMass p)) (binaryEntropy p) := by
  unfold binaryEntropy
  rw [otherMass_involutive p bounded]
  exact ExactLog.add_comm _ _

def bitGrid : EntropyGrid Bool :=
  ⟨[true, false], by decide⟩

theorem bitGrid_complete (bit : Bool) : bit ∈ bitGrid.cells := by
  cases bit <;> decide

def bitLaw (p : QProb) (bounded : QProb.LE p QProb.one) : Distro Bool :=
  ⟨QProb.bernoulliRecord p bounded⟩

theorem bitLaw_pmf_true (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.Equiv ((bitLaw p bounded).pmf true) p := by
  change QProb.Equiv ((QProb.bernoulliRecord p bounded).probVal (singletonEvent true)) p
  have eventSame : singletonEvent true = id := by
    funext bit
    cases bit <;> rfl
  rw [eventSame]
  exact QProb.bernoulliRecord_probVal p bounded

theorem bitLaw_pmf_false (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.Equiv ((bitLaw p bounded).pmf false) (otherMass p) := by
  have evaluated := bernoulli_pmf_false p.num (p.den - p.num)
    ((Nat.sub_add_cancel (num_le_den bounded)).symm ▸ p.den_pos)
  exact QProb.equiv_trans evaluated (by
    simp only [QProb.Equiv, otherMass, Nat.sub_add_cancel (num_le_den bounded)])

theorem bitLaw_entropy (p : QProb) (bounded : QProb.LE p QProb.one) :
    ExactLog.Equiv ((bitLaw p bounded).entropy bitGrid (fun atom _ _ => bitGrid_complete atom.1))
      (binaryEntropy p) := by
  change ExactLog.Equiv
    (ExactLog.add (entropyTerm ((bitLaw p bounded).pmf true))
      (ExactLog.add (entropyTerm ((bitLaw p bounded).pmf false)) ExactLog.zero)) (binaryEntropy p)
  apply ExactLog.add_congr (entropyTerm_congr (bitLaw_pmf_true p bounded))
  rw [ExactLog.add_zero]
  exact entropyTerm_congr (bitLaw_pmf_false p bounded)

theorem binaryEntropy_le_one (p : QProb) (bounded : QProb.LE p QProb.one) :
    ExactLog.LE (binaryEntropy p) (ExactLog.log (PositiveRatio.ofNat 2 (by decide))) := by
  have bound := (bitLaw p bounded).entropy_le_log_card bitGrid
    (fun atom _ _ => bitGrid_complete atom.1) (by decide)
  exact (ExactLog.le_congr (bitLaw_entropy p bounded) (ExactLog.equiv_refl _)).mp bound

theorem binaryEntropy_congr (p q : QProb) (hp : QProb.LE p QProb.one) (hq : QProb.LE q QProb.one)
    (equal : QProb.Equiv p q) : ExactLog.Equiv (binaryEntropy p) (binaryEntropy q) := by
  let left := bitLaw p hp
  let right := bitLaw q hq
  have same : left.SameLaw right := by
    apply Distro.sameLaw_of_singletons_except left right bitGrid.cells bitGrid.distinct bitGrid_complete false
    intro bit different
    cases bit
    · exact False.elim (different rfl)
    · exact QProb.equiv_trans (bitLaw_pmf_true p hp)
        (QProb.equiv_trans equal (QProb.equiv_symm (bitLaw_pmf_true q hq)))
  exact ExactLog.equiv_trans (ExactLog.equiv_symm (bitLaw_entropy p hp))
    (ExactLog.equiv_trans (left.entropy_sameLaw same bitGrid _ _) (bitLaw_entropy q hq))

/-- Concavity along the segment joining a Bernoulli parameter to its
complement proves monotonicity on the upper half of the unit interval.
The degenerate rational interpolations are handled as endpoint equalities. -/
theorem binaryEntropy_antitone (p q : QProb) (hp : QProb.LE p QProb.one)
    (halfQ : QProb.LE half q) (qp : QProb.LE q p) :
    ExactLog.LE (binaryEntropy p) (binaryEntropy q) := by
  have hq := QProb.le_trans qp hp
  have halfP := QProb.le_trans halfQ qp
  have belowHalf : QProb.LE (otherMass p) half := by
    change 1 * p.den ≤ p.num * 2 at halfP
    change (p.den - p.num) * 2 ≤ 1 * p.den
    omega
  obtain ⟨l, r, total, between⟩ :=
    QProb.exists_weightedPair_equiv (otherMass p) p q (QProb.le_trans belowHalf halfQ) qp
  by_cases liveL : 0 < l
  · by_cases liveR : 0 < r
    · let first := bitLaw (otherMass p) (otherMass_bounded p)
      let second := bitLaw p hp
      let target := bitLaw q hq
      let mixed := first.mixture second l r total
      have agrees : mixed.SameLaw target := by
        apply Distro.sameLaw_of_singletons_except mixed target bitGrid.cells bitGrid.distinct bitGrid_complete false
        intro bit different
        cases bit
        · exact False.elim (different rfl)
        · refine QProb.equiv_trans (first.record.mixture_probVal second.record l r total (singletonEvent true)) ?_
          refine QProb.equiv_trans (QProb.weightedPair_congr l r total
            (bitLaw_pmf_true (otherMass p) (otherMass_bounded p)) (bitLaw_pmf_true p hp)) ?_
          exact QProb.equiv_trans between (QProb.equiv_symm (bitLaw_pmf_true q hq))
      have lower := (first.entropy_mixture_comparison second bitGrid
        (fun atom _ _ => bitGrid_complete atom.1) (fun atom _ _ => bitGrid_complete atom.1)
        l r total liveL liveR).1
      have firstEq := ExactLog.equiv_trans (bitLaw_entropy _ (otherMass_bounded p)) (binaryEntropy_symm p hp)
      have leftEq := ExactLog.equiv_trans (ExactLog.add_congr
        (ExactLog.scaleRatio_value_congr ⟨l, l + r, total⟩ firstEq)
        (ExactLog.scaleRatio_value_congr ⟨r, l + r, total⟩ (bitLaw_entropy p hp)))
        (ExactLog.convexPair_constant l r total (binaryEntropy p))
      exact (ExactLog.le_congr leftEq
        (ExactLog.equiv_trans (mixed.entropy_sameLaw agrees bitGrid _ _) (bitLaw_entropy q hq))).mp lower
    · have zero := Nat.eq_zero_of_not_pos liveR
      subst r
      have endpoint : QProb.Equiv (QProb.weightedPair l 0 total (otherMass p) p) (otherMass p) := by
        simp only [QProb.Equiv, QProb.weightedPair, Nat.zero_mul, Nat.add_zero]
        ac_rfl
      have same := binaryEntropy_congr _ _ (otherMass_bounded p) hq
        (QProb.equiv_trans (QProb.equiv_symm endpoint) between)
      exact ((ExactLog.equiv_iff_le _ _).mp
        (ExactLog.equiv_trans (ExactLog.equiv_symm (binaryEntropy_symm p hp)) same)).1
  · have zero := Nat.eq_zero_of_not_pos liveL
    subst l
    have endpoint : QProb.Equiv (QProb.weightedPair 0 r total (otherMass p) p) p := by
      simp only [QProb.Equiv, QProb.weightedPair, Nat.zero_mul, Nat.zero_add]
      ac_rfl
    exact ((ExactLog.equiv_iff_le _ _).mp (binaryEntropy_congr _ _ hp hq
      (QProb.equiv_trans (QProb.equiv_symm endpoint) between))).1

private theorem remainder_equiv_otherMass (p r : QProb)
    (bounded : QProb.LE p QProb.one) (normalized : QProb.Equiv (QProb.add p r) QProb.one) :
    QProb.Equiv r (otherMass p) := by
  have split := congrArg (· * r.den) (Nat.sub_add_cancel (num_le_den bounded))
  change (p.den - p.num + p.num) * r.den = p.den * r.den at split
  rw [Nat.add_mul] at split
  change (p.num * r.den + r.num * p.den) * 1 = 1 * (p.den * r.den) at normalized
  rw [Nat.mul_one, Nat.one_mul] at normalized
  change r.num * p.den = (p.den - p.num) * r.den
  omega

/-- Grouping all labels except a specified one is allowed even if the
entire remainder has zero mass. -/
theorem Protocol.binaryEntropy_label_le_cost [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (listed : z ∈ model.grid.cells) :
    ExactLog.LE (binaryEntropy (model.seed.pmf z)) model.cost := by
  let p := model.seed.pmf z
  let otherLabels := model.grid.cells.filter (fun other => decide (other ≠ z))
  let rest := otherLabels.map model.seed.pmf
  have restNodup : (z :: otherLabels).Nodup :=
    List.nodup_cons.mpr ⟨fun repeated => (of_decide_eq_true (List.mem_filter.mp repeated).2) rfl,
      model.grid.distinct.filter _⟩
  have sameLabels (other : Z) : other ∈ model.grid.cells ↔ other ∈ z :: otherLabels := by
    constructor
    · intro member
      by_cases same : other = z
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member, decide_eq_true same⟩)
    · intro member
      rcases List.mem_cons.mp member with rfl | later
      · exact listed
      · exact (List.mem_filter.mp later).1
  have perm : (model.grid.cells.map model.seed.pmf).Perm (p :: rest) :=
    (ConstructivePermutation.perm_of_nodup_mem_iff model.grid.cells _
      model.grid.distinct restNodup sameLabels).map model.seed.pmf
  have normalized : QProb.Equiv (QProb.add p (QProb.listSum rest)) QProb.one :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.listSum_perm perm))
      (model.seed.pmf_grid_normalization model.grid model.support)
  have grouped := entropySum_ge_term rest
  have equal := entropyTerm_congr (remainder_equiv_otherMass p (QProb.listSum rest)
    (model.seed.record.probVal_le_one (singletonEvent z)) normalized)
  have bound := (ExactLog.le_congr equal (ExactLog.equiv_refl _)).mp grouped
  have cost : entropySum (model.grid.cells.map model.seed.pmf) = model.cost := by
    simp only [Protocol.cost, Distro.entropy, entropySum, List.map_map, Function.comp_def]
  rw [← cost]
  unfold binaryEntropy
  exact ExactLog.le_trans (ExactLog.add_le_add (ExactLog.le_refl _) bound)
    ((ExactLog.equiv_iff_le _ _).mp (ExactLog.equiv_symm (entropySum_perm perm))).1

/-- Sharp lower envelope for the entropy of an arbitrary finite seed law
with masses at most `cap`. The bound is attained by a binary seed
when the cap is at least one half. -/
theorem Protocol.binaryEntropy_cap_le_cost [DecidableEq Z] (model : Protocol Z n)
    (cap : QProb) (capOne : QProb.LE cap QProb.one)
    (massBound : ∀ z ∈ model.grid.cells, QProb.LE (model.seed.pmf z) cap) :
    ExactLog.LE (binaryEntropy cap) model.cost := by
  obtain ⟨z, listed, _, maximum⟩ := model.exists_largest_mass
  let p := model.seed.pmf z
  have apart := Nat.le_total (half.num * p.den) (p.num * half.den)
  rcases apart with above | below
  · exact ExactLog.le_trans (binaryEntropy_antitone cap p capOne above (massBound z listed))
      (model.binaryEntropy_label_le_cost z listed)
  · have oneBit := model.log_inv_cap_le_cost half (by decide)
      (fun other member => QProb.le_trans (maximum other member) below)
    exact ExactLog.le_trans (binaryEntropy_le_one cap capOne) oneBit

end Thesis.Probability.Distros.SharedSeedAcceptance
