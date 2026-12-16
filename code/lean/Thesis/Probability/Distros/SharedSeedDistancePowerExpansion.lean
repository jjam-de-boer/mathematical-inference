import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedDistanceWitness

/-!
# Rational power comparison for the calibrated witness

Writing `b=(1-δ)/N`, the rational lower bound on both the witness's
odds scale and its logarithmic gain is `δ/(b+δ)`. This differs from
`Nδ` by a quadratic error. The scale-sensitive power comparison
keeps the correct order after taking the power `d+1`.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProduct FiniteProbRecord

local instance powerWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)


private theorem scale_power (k : Nat) (p : QProb) (m : Nat) :
    QProb.Equiv (oddsPower (QProb.scale k p) m) (QProb.scale (k^m) (oddsPower p m)) := by
  induction m with
  | zero => simp only [oddsPower,QProb.Equiv,QProb.scale,QProb.one,Nat.pow_zero,Nat.mul_one]
  | succ m ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.scale,QProb.mul,Nat.pow_succ]
    ac_rfl

private theorem power_mono {a b : QProb} (order : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul order ih

private def acceptedCell (N : Nat) (positive : 0 < N) (d : QProb) : QProb :=
  ⟨d.den-d.num,d.den*N,Nat.mul_pos d.den_pos positive⟩

private def upperCell (N : Nat) (positive : 0 < N) (d : QProb) : PositiveRatio :=
  ⟨d.den+(N-1)*d.num,d.den*N,Nat.add_pos_left d.den_pos _,Nat.mul_pos d.den_pos positive⟩

private theorem accepted_add_reject (N : Nat) (positive : 0 < N) (d : QProb) (unit : QProb.LE d QProb.one) :
    QProb.Equiv (QProb.add (acceptedCell N positive d) d) (upperCell N positive d).toQProb := by
  let D := d.den
  let R := d.num
  have split : (D-R)+R = D := Nat.sub_add_cancel (num_le_den unit)
  have size : N-1+1 = N := by omega
  have counts : (D-R)+R*N = D+(N-1)*R := by
    calc
      _ = (D-R)+R*(1+(N-1)) := by rw [Nat.add_comm 1 (N-1),size]
      _ = D+(N-1)*R := by rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,split,Nat.mul_comm R]
  change ((D-R)*D+R*(D*N))*(D*N) = (D+(N-1)*R)*((D*N)*D)
  rw [← counts,Nat.add_mul,Nat.add_mul]
  ac_rfl

private theorem accepted_plus_uniform_reject (N : Nat) (positive : 0 < N) (d : QProb)
    (unit : QProb.LE d QProb.one) :
    let uniform : QProb := ⟨1,N,positive⟩
    QProb.Equiv (QProb.add (acceptedCell N positive d) (QProb.mul uniform d)) uniform := by
  intro uniform
  let D := d.den
  let R := d.num
  have split : (D-R)+R = D := Nat.sub_add_cancel (num_le_den unit)
  change ((D-R)*(N*D)+(1*R)*(D*N))*N = 1*((D*N)*(N*D))
  rw [Nat.one_mul,Nat.one_mul,Nat.mul_comm D N]
  have addTogether : (D-R)*(N*D)+R*(N*D) = D*(N*D) := by rw [← Nat.add_mul,split]
  rw [addTogether]
  ac_rfl

/-- Expand the rational witness lower bound, keeping a finite
remainder of degree `k+2`. No identifying or optimizing condition is
placed on the law from which the rejection budget was obtained. -/
theorem witness_power_expansion (N : Nat) (positive : 0 < N) (d : QProb) (unit : QProb.LE d QProb.one)
    (k : Nat) :
    let b := acceptedCell N positive d
    let raised := upperCell N positive d
    let ratio := QProb.div d raised.toQProb raised.num_pos
    QProb.LE (QProb.scale (N^k) (oddsPower d (k+1)))
      (QProb.add (QProb.mul b (oddsPower ratio (k+1)))
        (QProb.scale ((1+(k+1)*(N-1))*N^k) (oddsPower d (k+2)))) := by
  intro b raised ratio
  let f : QProb := ⟨1,N,positive⟩
  let root := QProb.scale N d
  let slack := QProb.scale (N-1) d
  let U := oddsPower root (k+1)
  let V := oddsPower ratio (k+1)
  let W := QProb.mul f U
  have compare : QProb.LE ratio root := by
    let D := d.den
    let R := d.num
    let S := (N-1)*R
    change (R*(D*N))*D ≤ (N*R)*(D*(D+S))
    have order : (N*R)*D ≤ (N*R)*(D+S) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have scaled := Nat.mul_le_mul_right D order
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled
  have relation : QProb.Equiv (QProb.add ratio (QProb.mul ratio slack)) root := by
    let D := d.den
    let R := d.num
    let S := (N-1)*R
    let M := D+S
    let H := R*(D*N)
    change (H*((D*M)*D)+(H*S)*(D*M))*D = (N*R)*((D*M)*((D*M)*D))
    have step : H*((D*M)*D)+(H*S)*(D*M) = H*((D*M)*M) := by
      change H*((D*M)*D)+H*S*(D*M) = H*((D*M)*(D+S))
      simp only [Nat.mul_add]
      ac_rfl
    rw [step]
    unfold H
    ac_rfl

  have difference : QProb.LE root (QProb.add ratio (QProb.mul root slack)) :=
    QProb.le_congr relation (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.le_refl ratio) (QProb.mul_le_mul compare (QProb.le_refl slack)))
  have powers := oddsPower_le_add compare (QProb.le_refl root) difference k
  let correction := QProb.scale (k+1) (QProb.mul U slack)
  have move : QProb.Equiv (QProb.scale (k+1)
      (QProb.mul (oddsPower root k) (QProb.mul root slack))) correction := by
    simp only [correction,U,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
    ac_rfl
  have coupled : QProb.LE W (QProb.add (QProb.mul f V) (QProb.mul f correction)) :=
    QProb.le_congr (QProb.equiv_refl W)
      (QProb.equiv_trans (QProb.mul_add_distrib _ _ _) (QProb.add_congr (QProb.equiv_refl _) (QProb.mul_congr (QProb.equiv_refl _) move)))
      (QProb.mul_le_mul (QProb.le_refl f) powers)
  have allocate : QProb.Equiv (QProb.mul f V) (QProb.add (QProb.mul b V) (QProb.mul (QProb.mul f d) V)) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm (accepted_plus_uniform_reject N positive d unit)) (QProb.equiv_refl _))
      (QProb.add_mul_distrib _ _ _)
  have bound : QProb.LE W
      (QProb.add (QProb.add (QProb.mul b V) (QProb.mul (QProb.mul f d) U)) (QProb.mul f correction)) :=
    QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr allocate (QProb.equiv_refl _)) coupled)
      (QProb.add_le_add (QProb.add_le_add (QProb.le_refl _) (QProb.mul_le_mul (QProb.le_refl _) (power_mono compare (k+1))))
        (QProb.le_refl _))
  have W_eq : QProb.Equiv W (QProb.scale (N^k) (oddsPower d (k+1))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl f) (scale_power N d (k+1))) ?_
    simp only [f,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ,Nat.one_mul]
    ac_rfl
  let K := 1+(k+1)*(N-1)
  have firstTail : QProb.Equiv (QProb.mul (QProb.mul f d) U) (QProb.mul d W) := by
    simp only [W,QProb.Equiv,QProb.mul]
    ac_rfl
  have secondTail : QProb.Equiv (QProb.mul f correction) (QProb.scale ((k+1)*(N-1)) (QProb.mul d W)) := by
    simp only [correction,slack,W,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  have collectTail : QProb.Equiv (QProb.add (QProb.mul (QProb.mul f d) U) (QProb.mul f correction))
      (QProb.scale (K*N^k) (oddsPower d (k+2))) := by
    refine QProb.equiv_trans (QProb.add_congr firstTail secondTail) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den (QProb.mul d W).den (QProb.mul d W).den_pos
      (QProb.mul d W).num (((k+1)*(N-1))*(QProb.mul d W).num)) ?_
    have normalize : QProb.Equiv
        (⟨(QProb.mul d W).num+((k+1)*(N-1))*(QProb.mul d W).num,(QProb.mul d W).den,(QProb.mul d W).den_pos⟩ : QProb)
        (QProb.scale K (QProb.mul d W)) := by
      simp only [K,QProb.Equiv,QProb.scale,Nat.add_mul,Nat.one_mul]
    refine QProb.equiv_trans normalize (QProb.equiv_trans (QProb.scale_congr K (QProb.mul_congr (QProb.equiv_refl _) W_eq)) ?_)
    simp only [oddsPower,QProb.Equiv,QProb.scale,QProb.mul]
    ac_rfl
  exact QProb.le_congr W_eq (QProb.equiv_trans (QProb.add_assoc _ _ _)
    (QProb.add_congr (QProb.equiv_refl _) collectTail)) bound

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} (order : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_add (a b : QProb) :
    Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem monomial_le_one (weights : Weights n) (edge : List (Fin n)) :
    QProb.LE (monomial weights edge) QProb.one := by
  induction edge with
  | nil => exact QProb.le_refl _
  | cons i rest ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one QProb.one)
      (QProb.mul_le_mul (weights.bounded i) ih)

private theorem objective_le_count (edges : List (List (Fin n))) (weights : Weights n) :
    QProb.LE (objective edges weights) (QProb.ofNat edges.length) := by
  induction edges with
  | nil => exact QProb.le_refl _
  | cons edge rest ih =>
    apply QProb.le_congr (QProb.equiv_refl _) _
      (QProb.add_le_add (monomial_le_one weights edge) ih)
    simp only [QProb.Equiv,QProb.add,QProb.one,QProb.ofNat,List.length_cons,Nat.mul_one,Nat.add_comm]

/-- There are at most as many local monomials as accepted words.
Each monomial of normalized weights is at most one. -/
theorem local_objective_le_code_length (code : Code n) (center : Word n) (degree : Nat) (weights : Weights n) :
    QProb.LE (objective (hyperedges code center degree) weights) (QProb.ofNat code.grid.cells.length) := by
  have count : (hyperedges code center degree).length ≤ code.grid.cells.length := by
    simpa only [hyperedges,List.length_map] using
      List.length_filter_le (fun w => decide (distance center w = degree)) code.grid.cells
  exact QProb.le_trans (objective_le_count _ weights) (QProb.le_of_same_den rfl count)

/-- At the actual rejection of the corrected sampler, the rational
local score contributes `N^d · value · δ^(d+1)` nats above the exact
one-flip cost, with a stated degree-`d+2` allowance. The bound is
valid for any grid witness, including an approximate maximizer. -/
theorem witness_entropy_expansion (code : Code n) (center : Word n) (inside : center ∈ code.grid.cells)
    (degree : Nat) (positive : 0 < degree) (separated : SeparatedAt code degree)
    (weights : Weights n) (scale : QProb) (small : QProb.LT scale QProb.one)
    (normalized : QProb.Equiv (oddsTotal (fun i => QProb.mul scale (weights.prob i))) scale)
    (oddsSmall : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one) (pivot : Fin n) :
    let N := code.grid.cells.length
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct center odds inside
    let fit := code.oddsProduct_feasible center odds inside oddsSmall
    let a := W.proposal.probVal code.accept
    let d := code.rejection W
    let oneFlip := code.oneFlipWitness center a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot
    let V := objective (hyperedges code center degree) weights
    let lead := QProb.mul V (QProb.scale (N^degree) (oddsPower d (degree+1)))
    let C := (1+(degree+1)*(N-1))*N^(degree+1)
    LE (qreal lead) (add (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo)
      (qreal (QProb.scale C (oddsPower d (degree+2))))) := by
  intro N odds W fit a d oneFlip V lead C
  let b := code.baseline W
  let high := QProb.add b d
  let hLive : 0 < high.num := Nat.add_pos_left (Nat.mul_pos fit.supported d.den_pos) _
  let ratio := QProb.div d high hLive
  let profileCell := acceptedCell N code.positive d
  let profileRaised := upperCell N code.positive d
  let tail := oddsPower d (degree+2)
  let unit := W.proposal.probVal_le_one (complement code.accept)
  have split : a.num+d.num = a.den :=
    (eventMass_add_complement W.proposal.atoms code.accept).trans W.proposal.total_mass
  have bSame : b = profileCell := by
    have remain : d.den-d.num = a.num := by
      change d.den-d.num = a.num
      have den : d.den = a.den := rfl
      omega
    unfold profileCell acceptedCell b Code.baseline
    rw [remain]
    rfl
  have bEquiv : QProb.Equiv b profileCell := bSame ▸ QProb.equiv_refl _
  have highSame : QProb.Equiv high profileRaised.toQProb :=
    QProb.equiv_trans (QProb.add_congr bEquiv (QProb.equiv_refl _))
      (accepted_add_reject N code.positive d unit)
  have rSame := QProb.div_congr (QProb.equiv_refl d) (QProb.equiv_symm highSame) profileRaised.num_pos hLive
  have powSame {x y : QProb} (same : QProb.Equiv x y) (m : Nat) :
      QProb.Equiv (oddsPower x m) (oddsPower y m) := by
    induction m with
    | zero => exact QProb.equiv_refl _
    | succ k ih => exact QProb.mul_congr same ih
  have expand := witness_power_expansion N code.positive d unit degree
  have changeRight := QProb.add_congr (QProb.mul_congr (QProb.equiv_symm bEquiv)
      (powSame rSame (degree+1))) (QProb.equiv_refl (QProb.scale ((1+(degree+1)*(N-1))*N^degree) tail))
  have scaled := QProb.mul_le_mul (QProb.le_refl V) (QProb.le_congr (QProb.equiv_refl _) changeRight expand)
  have distribute := QProb.mul_add_distrib V (QProb.mul b (oddsPower ratio (degree+1)))
    (QProb.scale ((1+(degree+1)*(N-1))*N^degree) tail)
  have valueBound : QProb.LE V (QProb.ofNat N) := local_objective_le_code_length code center degree weights
  have tailBound : QProb.LE (QProb.mul V (QProb.scale ((1+(degree+1)*(N-1))*N^degree) tail))
      (QProb.scale C tail) := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.mul_le_mul valueBound (QProb.le_refl _))
    simp only [C,QProb.Equiv,QProb.ofNat,QProb.scale,QProb.mul,Nat.one_mul,Nat.pow_succ]
    ac_rfl
  have reorder : QProb.Equiv (QProb.mul V (QProb.mul b (oddsPower ratio (degree+1))))
      (QProb.mul (QProb.mul b V) (oddsPower ratio (degree+1))) := by
    simp only [QProb.Equiv,QProb.mul]
    ac_rfl
  have rational := QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) distribute scaled)
    (QProb.add_le_add (QProb.le_congr (QProb.equiv_refl _) reorder (QProb.le_refl _)) tailBound)
  have parts := (le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le rational)
  have entropy := code.oddsWitness_distance_entropy_rejection_lower center inside degree positive
    separated weights scale small normalized oddsSmall pivot
  exact le_trans parts (add_le_add entropy (le_refl _))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
