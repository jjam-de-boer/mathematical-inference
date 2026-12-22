import Thesis.Probability.Distros.SharedSeedFixedRateGapMargin
import Thesis.Probability.Distros.SharedSeedFixedRateWitnessBound

/-!
# The semantic CLIQUE decision gap

The oracle reports saving against the uniform accepted grid, in nats.
A clique at the threshold gives an actual witness above the midpoint.
On a no-instance the all-seed bound places every feasible saving below
the midpoint. The comparison uses a certified rational approximation
to that midpoint, and the oracle's approach clause avoids any claim
that the entropy infimum is attained.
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

/-- The CLIQUE decision predicate used at the input boundary. -/
def HasClique (k : Nat) : Prop := ∃ xs : List (Fin n), graph.Clique xs ∧ k ≤ xs.length

/-- The fixed budget of one third is part of every oracle query. -/
def fixedRejection : QProb := ⟨1,3,by decide⟩

private abbrev gridPrice : ConstructiveReal := ((code graph).logSize).interpret*ᶜlnTwo

/-- Exact natural-unit comparison value, before rational rounding. -/
def idealMidpoint (k : Nat) (many : 2 ≤ k) : ConstructiveReal :=
  let c := readMass (cellMass graph)
  let s := readMass (referenceOdds graph)
  let f := readMass (factorMidpoint k many)
  gridPrice graph-ᶜbaselineNats graph+ᶜlogGap graph*ᶜ(c*ᶜs*ᶜs*ᶜf)

private theorem saving_value {Z : Type u} [DecidableEq Z] (model : Protocol Z (dimension graph)) :
    Equiv ((code graph).naturalSaving model) (gridPrice graph-ᶜmodel.cost.interpret*ᶜlnTwo) := by
  let a := (code graph).logSize
  let b := model.cost
  change Equiv ((ExactLog.add a (ExactLog.neg b)).interpret*ᶜlnTwo) _
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_add _ _)
    (add_congr (equiv_refl _) (ExactLog.interpret_neg b))) (equiv_refl lnTwo))
    (sub_mul _ _ _)

private theorem factor_midpoint_offsets (k : Nat) (many : 2 ≤ k) :
    let a := readMass (cliqueValue (k-1) (by omega))
    let b := readMass (cliqueValue k (by omega))
    let m := readMass (factorMidpoint k many)
    let d := readMass (factorSpacing k many)
    Equiv b (m+ᶜqr[1,2]*ᶜd) ∧ Equiv a (m-ᶜqr[1,2]*ᶜd) := by
  intro a b m d
  let low := cliqueValue (k-1) (by omega)
  let high := cliqueValue k (by omega)
  have read : Equiv m (qr[1,2]*ᶜ(a+ᶜb)) :=
    equiv_trans (readMass_mul ⟨1,2,by decide⟩ (QProb.add low high))
      (mul_congr (equiv_refl _) (readMass_add low high))
  have gap : Equiv (a+ᶜd) b :=
    equiv_trans (equiv_symm (readMass_add low (factorSpacing k many))) (readMass_equiv (factorSpacing_exact k many))
  have normal := equiv_trans read (mul_congr (equiv_refl _)
    (add_congr (equiv_refl a) (equiv_symm gap)))
  constructor
  · exact equiv_trans (equiv_symm gap) (equiv_trans (polynomialIdentity 2 [a,d]
      (pv[0]+ₚpv[1])
      (rc[1,2]*ₚ(pv[0]+ₚ(pv[0]+ₚpv[1]))+ₚrc[1,2]*ₚpv[1]) (by decide +kernel))
      (add_congr (equiv_symm normal) (equiv_refl _)))
  · exact equiv_trans (polynomialIdentity 2 [a,d] pv[0]
      (rc[1,2]*ₚ(pv[0]+ₚ(pv[0]+ₚpv[1]))-ₚrc[1,2]*ₚpv[1]) (by decide +kernel))
      (add_congr (equiv_symm normal) (equiv_refl _))

set_option maxHeartbeats 650000 in
private theorem margin_below (base ell c s mid diff err : ConstructiveReal)
    (reserve : (qr[24,1]*ᶜerr) ≤ᶜ
      (ell*ᶜ(qr[1,2]*ᶜc*ᶜs*ᶜs*ᶜdiff-ᶜqr[12,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)))) :
    (base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜ(mid-ᶜqr[1,2]*ᶜdiff))+ᶜqr[12,1]*ᶜell*ᶜ(c*ᶜc*ᶜc*ᶜc)) ≤ᶜ
      (base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜmid)-ᶜqr[24,1]*ᶜerr) := by
  let X := base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜmid)
  have negated := add_le_add (le_refl X) ((neg_le_neg_iff _ _).mpr reserve)
  exact (le_congr
    (polynomialIdentity 6 [base,ell,c,s,mid,diff]
      (pv[0]+ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4])+ₚ
        .neg (pv[1]*ₚ(rc[1,2]*ₚpv[2]*ₚpv[3]*ₚpv[3]*ₚpv[5]-ₚrc[12,1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2]))))
      (pv[0]+ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚ(pv[4]-ₚrc[1,2]*ₚpv[5]))+ₚrc[12,1]*ₚpv[1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2]))
      (by decide +kernel)) (equiv_refl _)).mp negated

set_option maxHeartbeats 650000 in
private theorem margin_above (base ell c s mid diff err : ConstructiveReal)
    (ell0 : zero ≤ᶜ ell)
    (reserve : (qr[24,1]*ᶜerr) ≤ᶜ
      (ell*ᶜ(qr[1,2]*ᶜc*ᶜs*ᶜs*ᶜdiff-ᶜqr[12,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)))) :
    (base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜmid)+ᶜqr[24,1]*ᶜerr) ≤ᶜ
      (base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜ(mid+ᶜqr[1,2]*ᶜdiff))-ᶜqr[2,1]*ᶜell*ᶜ(c*ᶜc*ᶜc*ᶜc)) := by
  let X := base+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜmid)
  let Q := c*ᶜc*ᶜc*ᶜc
  have Q0 : zero ≤ᶜ Q := (le_congr (equiv_refl _) (polynomialIdentity 1 [c]
    ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0])) (pv[0]*ₚpv[0]*ₚpv[0]*ₚpv[0])
    (by decide +kernel))).mp (square_nonnegative (c*ᶜc))
  have relax := mul_le_mul_nonnegative_right Q0
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel) : qr[2,1] ≤ᶜ qr[12,1])
  have slack := add_le_add (le_refl (qr[1,2]*ᶜc*ᶜs*ᶜs*ᶜdiff)) ((neg_le_neg_iff _ _).mpr relax)
  have raised := add_le_add (le_refl X) (le_trans reserve (mul_le_mul_nonnegative ell0 slack))
  exact (le_congr (equiv_refl _) (polynomialIdentity 6 [base,ell,c,s,mid,diff]
    (pv[0]+ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4])+ₚ
      pv[1]*ₚ(rc[1,2]*ₚpv[2]*ₚpv[3]*ₚpv[3]*ₚpv[5]-ₚrc[2,1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2])))
    (pv[0]+ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚ(pv[4]+ₚrc[1,2]*ₚpv[5]))-ₚrc[2,1]*ₚpv[1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2]))
    (by decide +kernel))).mp raised

set_option maxHeartbeats 850000 in
/-- Every feasible saving on a no-instance is below the exact midpoint. -/
theorem no_clique_saving {Z : Type u} [DecidableEq Z] (model : Protocol Z (dimension graph))
    (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) (no : ¬ HasClique graph k)
    (fit : (code graph).Feasible model rate) :
    (code graph).naturalSaving model ≤ᶜ
      (idealMidpoint graph k many-ᶜqr[24,1]*ᶜreadMass (fixedTolerance graph (by omega))) := by
  let c := readMass (cellMass graph)
  let s := readMass (referenceOdds graph)
  let mid := readMass (factorMidpoint k many)
  let d := readMass (factorSpacing k many)
  let low := readMass (cliqueValue (k-1) (by omega))
  let ell := logGap graph
  let H := baselineNats graph
  let N := gridPrice graph
  let err := readMass (fixedTolerance graph (by omega : 0 < n))
  have limit (xs : List (Fin n)) (cl : graph.Clique xs) : xs.length ≤ k-1 := by
    have short : ¬ k ≤ xs.length := fun big => no ⟨xs,cl,big⟩
    omega
  have ent := all_seed_rejection_budget graph model (by omega) fit (k-1) (by omega) limit
  have priced := add_le_add (le_refl N) ((neg_le_neg_iff _ _).mpr ent)
  have move : (code graph).naturalSaving model ≤ᶜ
      (N-ᶜH+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜlow)+ᶜqr[12,1]*ᶜell*ᶜ(c*ᶜc*ᶜc*ᶜc)) :=
    (le_congr (equiv_symm (saving_value graph model)) (polynomialIdentity 6 [N,H,ell,c,s,low]
      (pv[0]+ₚ .neg (pv[1]-ₚpv[2]*ₚ(pv[3]*ₚpv[4]*ₚpv[4]*ₚpv[5])-ₚ
        rc[12,1]*ₚpv[2]*ₚ(pv[3]*ₚpv[3]*ₚpv[3]*ₚpv[3])))
      (pv[0]-ₚpv[1]+ₚpv[2]*ₚ(pv[3]*ₚpv[4]*ₚpv[4]*ₚpv[5])+ₚ
        rc[12,1]*ₚpv[2]*ₚ(pv[3]*ₚpv[3]*ₚpv[3]*ₚpv[3])) (by decide +kernel))).mp priced
  have factor := (factor_midpoint_offsets k many).2
  have aligned := (le_congr (equiv_refl _) (add_congr (add_congr (equiv_refl (N-ᶜH))
    (mul_congr (equiv_refl ell) (mul_congr (equiv_refl (c*ᶜs*ᶜs)) factor)))
    (equiv_refl _))).mp move
  exact le_trans aligned (margin_below (N-ᶜH) ell c s mid d err (midpoint_margin graph k many kn))

set_option maxHeartbeats 850000 in
/-- A yes-instance supplies a rational feasible protocol strictly above the
midpoint with room for the declared comparison error. -/
theorem yes_clique_saving (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) (yes : HasClique graph k) :
    ∃ model : Protocol (Word (dimension graph)) (dimension graph), (code graph).Feasible model rate ∧
      (idealMidpoint graph k many+ᶜqr[24,1]*ᶜreadMass (fixedTolerance graph (by omega))) ≤ᶜ
        (code graph).naturalSaving model := by
  obtain ⟨xs,cl,size⟩ := yes
  let ys := xs.take k
  have exactSize : ys.length = k := by simp only [ys,List.length_take, Nat.min_eq_left size]
  have clique : graph.Clique ys := cl.sublist (List.take_sublist k xs)
  have positive : 0 < ys.length := by omega
  let model := cliqueWitness graph ys positive
  let c := readMass (cellMass graph)
  let s := readMass (referenceOdds graph)
  let mid := readMass (factorMidpoint k many)
  let d := readMass (factorSpacing k many)
  let ell := logGap graph
  let H := baselineNats graph
  let N := gridPrice graph
  let err := readMass (fixedTolerance graph (by omega : 0 < n))
  refine ⟨model,(cliqueWitness_certified graph ys positive (by omega) clique).fit,?_⟩
  have cost := cliqueWitness_entropy_upper graph ys positive (by omega) clique
  have factor : Equiv (readMass (cliqueValue ys.length positive)) (mid+ᶜqr[1,2]*ᶜd) := by
    refine equiv_trans ?_ (factor_midpoint_offsets k many).1
    have exactCount : QProb.Equiv (cliqueValue ys.length positive) (cliqueValue k (by omega)) := by
      change (ys.length-1)*(2*k) = (k-1)*(2*ys.length)
      rw [exactSize]
    exact readMass_equiv exactCount
  have moved := add_le_add (le_refl N) ((neg_le_neg_iff _ _).mpr cost)
  have toSaving : (N-ᶜH+ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜ(mid+ᶜqr[1,2]*ᶜd))-ᶜqr[2,1]*ᶜell*ᶜ(c*ᶜc*ᶜc*ᶜc)) ≤ᶜ
      (code graph).naturalSaving model := by
    apply (le_congr ?_ (equiv_symm (saving_value graph model))).mp moved
    let val := readMass (cliqueValue ys.length positive)
    refine equiv_trans (polynomialIdentity 6 [N,H,ell,c,s,val]
      (pv[0]+ₚ .neg (pv[1]-ₚpv[2]*ₚ(pv[3]*ₚpv[4]*ₚpv[4]*ₚpv[5])+ₚ
        rc[2,1]*ₚpv[2]*ₚ(pv[3]*ₚpv[3]*ₚpv[3]*ₚpv[3])))
      (pv[0]-ₚpv[1]+ₚpv[2]*ₚ(pv[3]*ₚpv[4]*ₚpv[4]*ₚpv[5])-ₚ
        rc[2,1]*ₚpv[2]*ₚ(pv[3]*ₚpv[3]*ₚpv[3]*ₚpv[3])) (by decide +kernel)) ?_
    exact add_congr (add_congr (equiv_refl (N-ᶜH))
      (mul_congr (equiv_refl ell) (mul_congr (equiv_refl _) factor))) (equiv_refl _)
  have ell0 := le_trans (readMass_nonnegative (QProb.ofNat 6)) (logGap_ge_six graph (by omega))
  exact le_trans (margin_above (N-ᶜH) ell c s mid d err ell0 (midpoint_margin graph k many kn)) toSaving

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
