import Thesis.Probability.Distros.SharedSeedQuadraticBound
import Thesis.Probability.Distros.SharedSeedCodeOneFlip

/-!
For the one-flip protocol the actual seed probabilities are a uniformly
thinned code law plus all rejected mass at one label. Consequently the
quadratic term in its entropy deficit attains the largest possible
rejection second moment. Its cubic term can also be evaluated exactly.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProduct ConstructiveReal

local instance quadraticWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (favoured : Word n) (rate : QProb)
    (positive : 0 < rate.num) (bounded : QProb.LE rate QProb.one)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def cq (x : ConstructiveReal) := mul x (mul x x)

/-- One-flip polynomial through cubic order, in natural units. The
cubic correction depends only on the number of accepted cells. -/
def oneFlipTaylor (d : QProb) : ConstructiveReal :=
  let j := qreal (QProb.ofNat (code.grid.cells.length-1))
  sub (code.quadraticLeading d) (mul (mul (mul j (sub j one)) (ofSignedRatio ⟨1,6,by decide⟩))
    (cq (qreal d)))

private theorem favoured_split :
    QProb.Equiv (code.oneFlipSeedMass favoured rate favoured)
      (QProb.add (code.oneFlipCellMass rate) (otherMass rate)) := by
  let N := code.grid.cells.length
  let missed := rate.den - rate.num
  rw [code.oneFlipSeedMass_favoured]
  change ((N*missed+rate.num)*(N*rate.den*rate.den)) =
    (rate.num*rate.den + missed*(N*rate.den))*(N*rate.den)
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.add_comm _ _

include bounded in
private theorem oneFlipSeedMass_close (word : Word n) :
    let reference : QProb := ⟨1,code.grid.cells.length,code.positive⟩
    let d := otherMass rate
    QProb.LE (code.oneFlipSeedMass favoured rate word) (QProb.add reference d) ∧
      QProb.LE reference (QProb.add (code.oneFlipSeedMass favoured rate word) d) := by
  let N := code.grid.cells.length
  let base := code.oneFlipCellMass rate
  let d := otherMass rate
  let reference : QProb := ⟨1,N,code.positive⟩
  have base_le : QProb.LE base reference := by
    change rate.num*N ≤ 1*(N*rate.den)
    simpa only [Nat.one_mul, Nat.mul_comm] using Nat.mul_le_mul_right N (num_le_den bounded)
  have room : QProb.LE reference (code.oneFlipSeedMass favoured rate favoured) := by
    rw [code.oneFlipSeedMass_favoured]
    change 1*(N*rate.den) ≤ (N*(rate.den-rate.num)+rate.num)*N
    rw [Nat.one_mul, Nat.mul_comm N rate.den]
    apply Nat.mul_le_mul_right
    have split := Nat.sub_add_cancel (num_le_den bounded)
    have expands : rate.den - rate.num ≤ N*(rate.den-rate.num) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (rate.den-rate.num) (show 1 ≤ N from code.positive)
    exact Nat.le_trans (Nat.le_of_eq split.symm) (Nat.add_le_add_right expands _)
  have upper := QProb.add_le_add base_le (QProb.le_refl d)
  by_cases same : word = favoured
  · subst word
    exact ⟨QProb.le_congr (QProb.equiv_symm (code.favoured_split favoured rate)) (QProb.equiv_refl _) upper,
      QProb.le_trans room (QProb.le_add_left _ _)⟩
  · rw [code.oneFlipSeedMass_other favoured rate word same]
    exact ⟨QProb.le_trans base_le (QProb.le_add_left _ _),
      QProb.le_congr (QProb.equiv_refl _) (code.favoured_split favoured rate) room⟩

private theorem normalized_mass (p : QProb) :
    let N := code.grid.cells.length
    ConstructiveReal.Equiv (EntropyTaylor.normalizedDeviation N p)
      (ofSignedRatio (SignedRatio.sub (QProb.scale N p).toSignedRatio SignedRatio.one)) := by
  have lhs := EntropyTaylor.normalizedDeviation_formula code.grid.cells.length p
  have expand : Equiv (mul (qreal (QProb.ofNat code.grid.cells.length)) (qreal p))
      (qreal (QProb.scale code.grid.cells.length p)) := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    rw [← QProb.toSignedRatio_mul]
    exact QProb.toSignedRatio_congr (by
      simp only [QProb.Equiv, QProb.scale, QProb.mul, QProb.ofNat, Nat.one_mul])
  exact equiv_trans lhs (equiv_trans (add_congr expand (equiv_refl _)) (ofSignedRatio_sub _ _))

include bounded in
private theorem high_deviation :
    let j := qreal (QProb.ofNat (code.grid.cells.length - 1))
    Equiv (EntropyTaylor.normalizedDeviation code.grid.cells.length
      (code.oneFlipSeedMass favoured rate favoured)) (mul j (qreal (otherMass rate))) := by
  let N := code.grid.cells.length
  let d := rate.den - rate.num
  let j := N - 1
  let heavy : QProb := ⟨N*d+rate.num,rate.den,rate.den_pos⟩
  have scale : QProb.Equiv
      (QProb.scale N (code.oneFlipSeedMass favoured rate favoured)) heavy := by
    rw [code.oneFlipSeedMass_favoured]
    simp only [QProb.Equiv, QProb.scale, heavy]
    change (N*(N*d+rate.num))*rate.den = (N*d+rate.num)*(N*rate.den)
    ac_rfl
  refine equiv_trans (code.normalized_mass _) (equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr
    (SignedRatio.add_congr (QProb.toSignedRatio_congr scale) (SignedRatio.equiv_refl _)))
    (equiv_trans ?_ (equiv_symm (ofSignedRatio_mul _ _))))
  apply (ofSignedRatio_equiv_iff _ _).mpr
  change SignedRatio.Equiv (SignedRatio.sub heavy.toSignedRatio SignedRatio.one)
    (SignedRatio.mul (QProb.ofNat j).toSignedRatio (otherMass rate).toSignedRatio)
  have split := Nat.sub_add_cancel (num_le_den bounded)
  have recovered : j*d+d = N*d := by
    rw [← Nat.succ_mul, show j.succ = N from Nat.sub_add_cancel code.positive]
  have budget : j*d+rate.den = N*d+rate.num := by omega
  simp only [SignedRatio.Equiv, SignedRatio.sub, SignedRatio.add, SignedRatio.neg, SignedRatio.one,
    SignedRatio.mul, QProb.toSignedRatio, QProb.ofNat, otherMass, heavy,
    Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.neg_mul, Int.one_mul, Nat.one_mul]
  have cast : (j : Int) * (d : Int) + (rate.den : Int) = (N : Int) * (d : Int) + (rate.num : Int) := by
    simpa only [Int.natCast_mul, Int.natCast_add] using congrArg (fun x : Nat => (x : Int)) budget
  have cancel : (N : Int) * (d : Int) + (rate.num : Int) + -(rate.den : Int) = (j : Int) * (d : Int) := by
    omega
  rw [cancel]

set_option maxHeartbeats 800000 in
include bounded in
private theorem ordinary_deviation (word : Word n) (unlike : word ≠ favoured) :
    Equiv (EntropyTaylor.normalizedDeviation code.grid.cells.length (code.oneFlipSeedMass favoured rate word))
      (neg (qreal (otherMass rate))) := by
  rw [code.oneFlipSeedMass_other favoured rate word unlike]
  let a := code.oneFlipCellMass rate
  let N := code.grid.cells.length
  have scaled : QProb.Equiv (QProb.scale N a) rate := by
    change (N*rate.num)*rate.den = rate.num*(N*rate.den)
    ac_rfl
  refine equiv_trans (code.normalized_mass a) (equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr
    (SignedRatio.add_congr (QProb.toSignedRatio_congr scaled) (SignedRatio.equiv_refl _))) (equiv_trans ?_ (ofSignedRatio_neg _)))
  apply (ofSignedRatio_equiv_iff _ _).mpr
  have split := Nat.sub_add_cancel (num_le_den bounded)
  have restored : (rate.den - rate.num : Nat) + rate.num = rate.den := split
  have cast : ((rate.den - rate.num : Nat) : Int) + (rate.num : Int) = (rate.den : Int) := by
    simpa only [Int.natCast_add] using congrArg (fun x : Nat => (x : Int)) restored
  simp only [SignedRatio.Equiv, SignedRatio.add, SignedRatio.neg, SignedRatio.one,
    QProb.toSignedRatio, otherMass, Int.natCast_one, Int.mul_one, Nat.mul_one]
  congr 1
  omega

/-- An exact-rate rational witness realizes the quadratic saving
and the indicated one-flip cubic contribution. The width is the
fourth-order Taylor bound at the explicit radius `N (1-a)/2`. -/
theorem oneFlipWitness_saving_bounds (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (small : QProb.LE (QProb.mul ⟨code.grid.cells.length,2,by decide⟩ (otherMass rate)) ⟨1,4,by decide⟩) :
    let witness := code.oneFlipWitness favoured rate positive bounded listed pivot
    let d := otherMass rate
    let r := EntropyTaylor.scaledCell code.grid.cells.length d
    let error := mul r (mul r (mul (qreal (QProb.ofNat 32)) (mul r r)))
    LE (code.oneFlipTaylor d) (code.naturalSaving witness) ∧
      LE (code.naturalSaving witness) (add (code.oneFlipTaylor d) error) := by
  let witness := code.oneFlipWitness favoured rate positive bounded listed pivot
  let d := otherMass rate
  have each (word : Word n) (member : word ∈ code.grid.cells) :
      witness.seed.pmf word = code.oneFlipSeedMass favoured rate word :=
    code.oneFlipWitness_seed_pmf favoured rate positive bounded listed pivot word member
  have estimate := EntropyTaylor.uniformTaylor_bounds_of_mass_error code.grid code.positive
    witness.seed witness.support d small (fun word member => by
      rw [each word member]
      exact code.oneFlipSeedMass_close favoured rate bounded word)
  have matched := EntropyTaylor.uniformTaylor_single_deviation code.grid code.positive witness.seed favoured listed
    (qreal d) (by rw [each favoured listed]; exact code.high_deviation favoured rate bounded)
    (fun word member unlike => by rw [each word member]; exact code.ordinary_deviation favoured rate bounded word unlike)
  have jForm : Equiv (mul (qreal (QProb.ofNat (code.grid.cells.length-1))) (qreal ⟨1,2,by decide⟩))
      (qreal ⟨code.grid.cells.length-1,2,by decide⟩) :=
    equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr (by
      simp only [QProb.ofNat, QProb.toSignedRatio, SignedRatio.Equiv, SignedRatio.mul,
        Nat.one_mul, Int.natCast_one, Int.mul_one]))
  have form := equiv_trans matched (add_congr (mul_congr jForm (equiv_refl _)) (equiv_refl _))
  exact ⟨(le_congr form (equiv_refl _)).mp estimate.1,
    (le_congr (equiv_refl _) (add_congr form (equiv_refl _))).mp estimate.2⟩

omit favoured rate positive bounded in
private theorem has_coordinate (many : 1 < code.grid.cells.length) : 0 < n := by
  apply Nat.pos_of_ne_zero
  intro absent
  subst n
  cases cells : code.grid.cells with
  | nil => simp only [cells, List.length_nil] at many; omega
  | cons head rest =>
    cases rest with
    | nil => simp only [cells, List.length_cons, List.length_nil] at many; omega
    | cons next more =>
      have distinct := code.grid.distinct
      rw [cells] at distinct
      have eq : next = head := funext (fun i => Fin.elim0 i)
      exact (List.nodup_cons.mp distinct).1 (eq ▸ List.mem_cons_self ..)

/-- Exact-rate rational one-flip protocol and its two Taylor bounds.
The upper enclosure also lets a converse compare exact logarithmic
costs before invoking any inequality on constructive reals. -/
theorem exists_oneFlip_enclosure (budget : QProb) (many : 1 < code.grid.cells.length)
    (small : QProb.LE budget code.quadraticRejectionRadius) :
    ∃ witness : Protocol (Word n) n,
      code.Feasible witness (otherMass budget) ∧
      QProb.Equiv (witness.proposal.probVal code.accept) (otherMass budget) ∧
      LE (code.oneFlipTaylor budget) (code.naturalSaving witness) ∧
      LE (code.naturalSaving witness) (add (code.oneFlipTaylor budget)
        (let r := EntropyTaylor.scaledCell code.grid.cells.length budget
         mul r (mul r (mul (qreal (QProb.ofNat 32)) (mul r r))))) := by
  let a := otherMass budget
  have withinBudget : QProb.LE budget QProb.one := by
    change budget.num * 1 ≤ 1 * budget.den
    simpa only [Nat.mul_one, Nat.one_mul] using Nat.le_of_lt (code.quadraticBudget_supported budget small)
  have epsilon : otherMass a = budget := otherMass_involutive budget withinBudget
  have posA : 0 < a.num := Nat.sub_pos_of_lt (code.quadraticBudget_supported budget small)
  have boundA := otherMass_bounded budget
  let z := code.defaultWord
  let i : Fin n := ⟨0,code.has_coordinate many⟩
  let witness := code.oneFlipWitness z a posA boundA code.defaultWord_in i
  have radius : QProb.LE (QProb.mul ⟨code.grid.cells.length,2,by decide⟩ (otherMass a)) ⟨1,4,by decide⟩ := by
    rw [epsilon]
    exact code.quadraticBudget_witness_radius budget small
  have exactTaylor := (code.oneFlipWitness_saving_bounds z a posA boundA code.defaultWord_in i radius)
  rw [epsilon] at exactTaylor
  exact ⟨witness, code.oneFlipWitness_feasible z a posA boundA code.defaultWord_in i,
    code.oneFlipWitness_rate z a posA boundA code.defaultWord_in i, exactTaylor⟩


/-- The finite sharp quadratic witness for every nonsingleton code.
Its declared rejection budget is attained exactly, including zero.
The lower bound retains the exact cubic correction of this particular
one-flip construction. -/
theorem exists_quadratic_witness (budget : QProb) (many : 1 < code.grid.cells.length)
    (small : QProb.LE budget code.quadraticRejectionRadius) :
    ∃ witness : Protocol (Word n) n,
      code.Feasible witness (otherMass budget) ∧
      QProb.Equiv (witness.proposal.probVal code.accept) (otherMass budget) ∧
      LE (code.oneFlipTaylor budget) (code.naturalSaving witness) := by
  obtain ⟨witness, fit, exactRate, low, _⟩ := code.exists_oneFlip_enclosure budget many small
  exact ⟨witness,fit,exactRate,low⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
