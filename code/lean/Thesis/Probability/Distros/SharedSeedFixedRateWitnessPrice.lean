import Thesis.Probability.Distros.SharedSeedFixedRateModelEntropy
import Thesis.Probability.Distros.SharedSeedFixedRateReference

/-!
# Entropy pricing of deterministic corrections

Each correction has the part of its uniform cell that the heavy product
did not supply. The supporting tangent prices the correction against
that uniform cell, with an additive credit equal to the deleted mass.
The declared correction masses still sum to the complement of the
heavy seed. The argument includes completely depleted cells.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private theorem read_listSum {A : Type u} (cells : List A) (f : A → QProb) :
    Equiv (listSum (cells.map (fun x => readMass (f x)))) (readMass (QProb.listSum (cells.map f))) := by
  induction cells with
  | nil => exact equiv_refl _
  | cons x tail ih =>
    exact equiv_trans (add_congr (equiv_refl (readMass (f x))) ih)
      (equiv_symm (readMass_add (f x) (QProb.listSum (tail.map f))))

private theorem read_norm {q p : QProb} (total : QProb.Equiv (QProb.add q p) QProb.one) :
    Equiv (readMass q) (one-ᶜreadMass p) := by
  let Q := readMass q
  let P := readMass p
  have asReal : Equiv (Q+ᶜP) one :=
    equiv_trans (equiv_symm (readMass_add q p)) (readMass_equiv total)
  exact equiv_trans (polynomialIdentity 2 [Q,P] pv[0] (pv[0]+ₚpv[1]-ₚpv[1]) (by decide +kernel))
    (add_congr asReal (equiv_refl (neg P)))

set_option maxHeartbeats 600000 in
private theorem correction_cell (b u capMass : QProb)
    (bUnit : b.num ≤ b.den) (capMassUnit : capMass.num ≤ capMass.den) (live : 0 < capMass.num)
    (residual : QProb.Equiv (QProb.add b u) capMass) :
    entropyNatsCell b ≤ᶜ
      (readMass b*ᶜlogNats (positiveMass capMass live).inv+ᶜreadMass u) := by
  let B := readMass b
  let U := readMass u
  let cap := readMass capMass
  let p := positiveMass capMass live
  have capEq : Equiv (B+ᶜU) cap :=
    equiv_trans (equiv_symm (readMass_add b u)) (readMass_equiv residual)
  have diff : Equiv (cap-ᶜB) U :=
    equiv_trans (add_congr (equiv_symm capEq) (equiv_refl _))
      (polynomialIdentity 2 [B,U] (pv[0]+ₚpv[1]-ₚpv[0]) pv[1] (by decide +kernel))
  have inverse : Equiv (logNats p.inv) (neg (logNats p)) :=
    equiv_trans (mul_congr (ExactLog.interpret_neg (ExactLog.log p)) (equiv_refl lnTwo)) (neg_mul _ _)
  have changeUnits : Equiv (neg (B*ᶜlogNats p)) (B*ᶜlogNats p.inv) :=
    equiv_trans (equiv_symm (mul_neg _ _)) (mul_congr (equiv_refl B) (equiv_symm inverse))
  exact (le_congr (equiv_refl _) (add_congr changeUnits diff)).mp
    (entropyNatsCell_cross b capMass bUnit capMassUnit live)

set_option maxHeartbeats 600000 in
/-- Price a corrected seed law once the heavy label is separated from
the deterministic outside labels. All accepted residuals are exact. -/
theorem witness_correction_price {A : Type u} (cells : List A)
    (heavy cap : QProb) (capUnit : cap.num ≤ cap.den) (capLive : 0 < cap.num) (b u : A → QProb)
    (bounded : ∀ x ∈ cells, (b x).num ≤ (b x).den)
    (residual : ∀ x ∈ cells, QProb.Equiv (QProb.add (b x) (u x)) cap)
    (normalize : QProb.Equiv (QProb.add (QProb.listSum (cells.map b)) heavy) QProb.one) :
    let price := logNats (positiveMass cap capLive).inv
    (entropyNatsCell heavy+ᶜlistSum (cells.map (fun x => entropyNatsCell (b x)))) ≤ᶜ
      (headEntropy heavy price+ᶜreadMass (QProb.listSum (cells.map u))) := by
  intro price
  let f := fun x => readMass (b x)*ᶜprice
  let g := fun x => readMass (u x)
  have point := listSum_map_mono cells (fun x => entropyNatsCell (b x))
    (fun x => f x+ᶜg x) (fun x seen => correction_cell (b x) (u x) cap
      (bounded x seen) capUnit capLive (residual x seen))
  have multiple : Equiv (listSum (cells.map f)) ((one-ᶜreadMass heavy)*ᶜprice) := by
    refine equiv_trans ?_ (mul_congr (equiv_trans (read_listSum cells b) (read_norm normalize)) (equiv_refl price))
    simpa only [List.map_map,Function.comp_def,f] using
      equiv_symm (listSum_mul (cells.map (fun x => readMass (b x))) price)
  have transfer := (le_congr (equiv_refl _) (equiv_trans (listSum_map_add _ _ _)
    (add_congr multiple (read_listSum cells u)))).mp point
  exact (le_congr (equiv_refl _) (equiv_symm (add_assoc _ _ _))).mp
    (add_le_add (le_refl (entropyNatsCell heavy)) transfer)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
