import Thesis.Probability.Distros.SharedSeedFixedRateSemanticGap
import Thesis.Probability.Distros.SharedSeedFrontierPrecision

/-!
# Decoding every valid finite answer

The comparison uses a signed rational approximation to the exact
midpoint. The one-call oracle may return any valid answer, including
an answer for an unattained frontier. Its approach clause is used
with one additional copy of the declared tolerance.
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

set_option maxHeartbeats 850000 in
/-- Each valid answer decodes the original CLIQUE predicate correctly.
The rounding certificate and oracle error both use the same explicit
tolerance supplied in the query. -/
theorem decodeFixedDecision_correct (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (comparison answer : SignedRatio) (rounded : MidpointRounded graph k many kn comparison)
    (valid : FrontierPrecision.Answers (code graph) fixedRejection (fixedTolerance graph (by omega)) answer) :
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
      let margin := positiveMass eps (by decide : 0 < 1)
      obtain ⟨model,fit,close⟩ := valid.approaches margin
      have allowed : (code graph).Feasible model rate := fit
      have upper : a ≤ᶜ ((code graph).naturalSaving model+ᶜ(e+ᶜe)) := close
      have gap := negative_margin T e ((code graph).naturalSaving model) a b e0
        (no_clique_saving graph model k many kn no allowed) upper rounded.lower
      have flips := (ofSignedRatio_le_iff _ _).mpr (of_decide_eq_true test)
      have impossible := le_trans gap flips
      have bad : e ≤ᶜ zero := add_same_cancel
        ((le_congr (add_comm a e) (equiv_symm (zero_add a))).mp impossible)
      exact positive_tolerance graph (by omega) bad
  · intro yes
    obtain ⟨model,fit,above⟩ := yes_clique_saving graph k many kn yes
    have allowed : (code graph).Feasible model (otherMass fixedRejection) := fit
    have oracle : (code graph).naturalSaving model ≤ᶜ (a+ᶜe) := valid.upper model allowed
    exact decide_eq_true ((ofSignedRatio_le_iff _ _).mp
      (affirmative T e ((code graph).naturalSaving model) a b e0 above oracle rounded.upper))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
