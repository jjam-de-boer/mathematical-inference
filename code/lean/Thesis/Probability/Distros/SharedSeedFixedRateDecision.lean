import Thesis.Probability.Distros.SharedSeedFixedRateSemanticGap
import Thesis.Probability.Distros.SharedSeedFrontierPrecision

/-!
# Decoding every valid finite answer

The comparison uses a signed rational approximation to the exact
midpoint. The one-call oracle may return any valid answer, including
an answer for an unattained frontier. The order proof uses a feasible
clique witness on a yes-instance and a uniform bound on all feasible
savings on a no-instance.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n))

/-- The separately checked rational rounding certificate. -/
structure MidpointRounded (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) (comparison : SignedRatio) : Prop where
  lower : (idealMidpoint graph k many-ᶜreadMass (fixedTolerance graph (by omega))) ≤ᶜ ofSignedRatio comparison
  upper : ofSignedRatio comparison ≤ᶜ (idealMidpoint graph k many+ᶜreadMass (fixedTolerance graph (by omega)))

/-- Test the numerical answer against the rounded threshold. -/
def decodeFixedDecision (comparison answer : SignedRatio) : Bool :=
  decide (SignedRatio.LE comparison answer)

private theorem add_same_cancel {a b d : ConstructiveReal} (bound : (a+ᶜd) ≤ᶜ (b+ᶜd)) :
    a ≤ᶜ b := (add_le_add_right_iff _ _ _).mp bound

set_option maxHeartbeats 650000 in
private theorem affirmative (T e S a b : ConstructiveReal)
    (e0 : zero ≤ᶜ e)
    (large : (T+ᶜqr[24,1]*ᶜe) ≤ᶜ S)
    (oracle : S ≤ᶜ (a+ᶜe))
    (rounded : b ≤ᶜ (T+ᶜe)) : b ≤ᶜ a := by
  have two : (qr[2,1]*ᶜe) ≤ᶜ (qr[24,1]*ᶜe) :=
    mul_le_mul_nonnegative_right e0 ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
  have before := le_trans (add_le_add (le_refl T) two) (le_trans large oracle)
  have pay : ((T+ᶜe)+ᶜe) ≤ᶜ (a+ᶜe) :=
    (le_congr (polynomialIdentity 2 [T,e] (pv[0]+ₚrc[2,1]*ₚpv[1])
      (pv[0]+ₚpv[1]+ₚpv[1]) (by decide +kernel)) (equiv_refl _)).mp before
  exact le_trans rounded (add_same_cancel pay)

set_option maxHeartbeats 650000 in
private theorem negative_margin (T e S a b : ConstructiveReal) (e0 : zero ≤ᶜ e)
    (small : S ≤ᶜ (T-ᶜqr[24,1]*ᶜe))
    (oracle : a ≤ᶜ (S+ᶜ(e+ᶜe))) (rounded : (T-ᶜe) ≤ᶜ b) :
    (a+ᶜe) ≤ᶜ b := by
  have transfer := add_le_add (le_trans oracle (add_le_add small (le_refl (e+ᶜe)))) (le_refl e)
  have scaled := mul_le_mul_nonnegative_right e0
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel) : qr[1,1] ≤ᶜ qr[21,1])
  have relaxed := add_le_add (le_refl T) ((neg_le_neg_iff _ _).mpr scaled)
  have gap := (le_congr
    (polynomialIdentity 2 [T,e] (pv[0]-ₚrc[21,1]*ₚpv[1])
      (pv[0]-ₚrc[24,1]*ₚpv[1]+ₚ(pv[1]+ₚpv[1])+ₚpv[1]) (by decide +kernel))
    (polynomialIdentity 2 [T,e] (pv[0]-ₚrc[1,1]*ₚpv[1]) (pv[0]-ₚpv[1])
      (by decide +kernel))).mp relaxed
  exact le_trans transfer (le_trans gap rounded)

private theorem positive_tolerance (positive : 0 < n) :
    ¬ (readMass (fixedTolerance graph positive) ≤ᶜ zero) := by
  intro impossible
  have rational := (ofSignedRatio_le_iff _ _).mp impossible
  simp [SignedRatio.LE, QProb.toSignedRatio, fixedTolerance, SignedRatio.zero, SignedRatio.Nonnegative, SignedRatio.sub,
    SignedRatio.add, SignedRatio.neg] at rational

/-- Upper bounds on the saving in nats range over arbitrary finite
rational seed laws. A protocol supplies its own finite seed support. -/
def SavingUpperBound {width : Nat} (query : Code width) (threshold : QProb)
    (bound : ConstructiveReal) : Prop :=
  ∀ {Z : Type} [DecidableEq Z] (model : Protocol Z width), query.Feasible model threshold →
    query.naturalSaving model ≤ᶜ bound

/-- Order characterization of the supremum of feasible savings.
Because saving is log(code size) minus unconditional seed entropy,
this is the corresponding infimum for entropy after reversing the
order and subtracting from that common reference price. -/
structure IsSavingSupremum {width : Nat} (query : Code width) (threshold : QProb)
    (supremum : ConstructiveReal) : Prop where
  upper : SavingUpperBound query threshold supremum
  least : ∀ bound, SavingUpperBound query threshold bound → supremum ≤ᶜ bound

/-- The serialized answer represents a rational approximation in nats.
The value of the frontier appears only in the proof of oracle accuracy. -/
def AllSeedAnswer {width : Nat} (query : Code width) (threshold error : QProb)
    (answer : SignedRatio) : Prop :=
  ∃ supremum, IsSavingSupremum query threshold supremum ∧
    supremum ≤ᶜ (ofSignedRatio answer +ᶜ readMass error) ∧
    ofSignedRatio answer ≤ᶜ (supremum +ᶜ readMass error)

set_option maxHeartbeats 850000 in
private theorem decodeFixedDecision_of_bounds (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (comparison answer : SignedRatio) (rounded : MidpointRounded graph k many kn comparison)
    (upper : SavingUpperBound (code graph) rate
      (ofSignedRatio answer +ᶜ readMass (fixedTolerance graph (by omega))))
    (bounded : ∀ bound, SavingUpperBound (code graph) rate bound →
      let error := readMass (fixedTolerance graph (by omega))
      ofSignedRatio answer ≤ᶜ (bound +ᶜ (error +ᶜ error))) :
    decodeFixedDecision comparison answer = true ↔ HasClique graph k := by
  let T := idealMidpoint graph k many
  let eps := fixedTolerance graph (by omega : 0 < n)
  let e := readMass eps
  let e0 := readMass_nonnegative eps
  let a := ofSignedRatio answer
  let b := ofSignedRatio comparison
  constructor
  · intro test
    let candidate := graph.largestClique (List.finRange n) (finRange_nodup n)
      (fun i => List.mem_finRange i)
    by_cases large : k ≤ candidate.vertices.length
    · exact ⟨candidate.vertices,candidate.clique,large⟩
    · exfalso
      have no : ¬ HasClique graph k := fun ⟨xs,cl,size⟩ => large (Nat.le_trans size (candidate.bounds xs cl))
      let bound := T -ᶜ qr[24,1] *ᶜ e
      have ceiling : SavingUpperBound (code graph) rate bound :=
        fun model fit => no_clique_saving graph model k many kn no fit
      have gap := negative_margin T e bound a b e0 (le_refl _) (bounded bound ceiling) rounded.lower
      have flips := (ofSignedRatio_le_iff _ _).mpr (of_decide_eq_true test)
      have impossible := le_trans gap flips
      have bad : e ≤ᶜ zero := add_same_cancel
        ((le_congr (add_comm a e) (equiv_symm (zero_add a))).mp impossible)
      exact positive_tolerance graph (by omega) bad
  · intro yes
    obtain ⟨model,fit,above⟩ := yes_clique_saving graph k many kn yes
    exact decide_eq_true ((ofSignedRatio_le_iff _ _).mp
      (affirmative T e ((code graph).naturalSaving model) a b e0 above (upper model fit) rounded.upper))

/-- The legacy near-witness contract supplies the same two decision
bounds. On the lower side use one additional copy of the query radius
as the positive approach margin. -/
theorem decodeFixedDecision_correct (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (comparison answer : SignedRatio) (rounded : MidpointRounded graph k many kn comparison)
    (valid : FrontierPrecision.Answers (code graph) fixedRejection (fixedTolerance graph (by omega)) answer) :
    decodeFixedDecision comparison answer = true ↔ HasClique graph k := by
  refine decodeFixedDecision_of_bounds graph k many kn comparison answer rounded
    (fun model fit => valid.upper model fit) ?_
  intro bound ceiling
  let eps := fixedTolerance graph (by omega : 0 < n)
  obtain ⟨model,fit,close⟩ := valid.approaches (positiveMass eps (by decide : 0 < 1))
  exact le_trans close (add_le_add (ceiling model fit) (le_refl _))

/-- An ordinary approximation to the all-seed frontier suffices.
Leastness applies directly to the universal no-instance bound, with
no search for a near-optimal law and no restriction on seed labels. -/
theorem decodeFixedDecision_correct_allSeeds (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (comparison answer : SignedRatio) (rounded : MidpointRounded graph k many kn comparison)
    (valid : AllSeedAnswer (code graph) rate (fixedTolerance graph (by omega)) answer) :
    decodeFixedDecision comparison answer = true ↔ HasClique graph k := by
  obtain ⟨supremum,isSupremum,below,above⟩ := valid
  refine decodeFixedDecision_of_bounds graph k many kn comparison answer rounded
    (fun model fit => le_trans (isSupremum.upper model fit) below) ?_
  intro bound ceiling
  let error := readMass (fixedTolerance graph (by omega : 0 < n))
  have error_le : error ≤ᶜ (error +ᶜ error) :=
    (le_congr (zero_add error) (equiv_refl _)).mp
      (add_le_add (readMass_nonnegative (fixedTolerance graph (by omega : 0 < n))) (le_refl error))
  exact le_trans above (add_le_add (isSupremum.least bound ceiling) error_le)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
