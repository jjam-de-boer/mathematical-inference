import Thesis.Probability.Distros.SharedSeedFixedRateSecant
import Thesis.Probability.Distros.SharedSeedFixedRateReadout

/-!
# Entropy and relative scores on the same integer ticket scale

Entropy is initially computed for actual normalized rational cells,
whereas the residual score is counted in ticket units. Multiplying
the entropy by the common denominator gives an exact decomposition.
In this form no precision budget is spent transferring from the
probability law to the arithmetic of the proof.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private abbrev natValue (n : Nat) : ConstructiveReal := readMass (QProb.ofNat n)

/-- Multiplication by the retained denominator recovers the integer
ticket numerator without reducing or rounding the fraction. -/
theorem denominator_mul_mass (q : QProb) :
    Equiv (natValue q.den *ᶜ readMass q) (natValue q.num) := by
  refine equiv_trans (equiv_symm (readMass_mul (QProb.ofNat q.den) q)) (readMass_equiv ?_)
  simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one,Nat.mul_comm]

private theorem lift_log_scale (n : Nat) (x : ExactLog) :
    Equiv ((ExactLog.scaleNat n x).interpret *ᶜ lnTwo)
      (natValue n *ᶜ (x.interpret *ᶜ lnTwo)) := by
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_scaleNat n x)
    (ConstructiveReal.scaleNat_mul n x.interpret)) (equiv_refl _)) (mul_assoc _ _ _)

private theorem listLog_nats (A : Type u) (values : List A) (f : A → ExactLog) :
    Equiv ((ExactLog.listSum (values.map f)).interpret*ᶜlnTwo)
      (listSum (values.map (fun x => (f x).interpret*ᶜlnTwo))) := by
  refine equiv_trans (mul_congr (ExactLog.interpret_listSum _) (equiv_refl _)) ?_
  simpa only [List.map_map,Function.comp_def] using
    listSum_mul ((values.map f).map ExactLog.interpret) lnTwo

set_option maxHeartbeats 420000 in
/-- Exact decomposition of a finite collection of entropy terms into its
total mass times the common reference log, minus its relative score.
The null terms remain in the collection and need no logarithm at zero. -/
theorem counted_entropy_scores (den base : Nat) (denPos : 0 < den) (basePos : 0 < base)
    (weights : List Nat) :
    Equiv (natValue den *ᶜ listSum (weights.map (fun w => entropyNatsCell ⟨w,den,denPos⟩)) +ᶜ
        listSum (weights.map (fun w => massScoreNats base w basePos)))
      (natValue weights.sum *ᶜ logNats ⟨den,base,denPos,basePos⟩) := by
  let first := ticketEntropy den denPos weights
  let second := ExactLog.listSum (weights.map (fun w => massScore base w basePos))
  let value := ExactLog.log (⟨den,base,denPos,basePos⟩ : PositiveRatio)
  have exactAccount := entropy_add_scores den base denPos basePos weights
  have large := mul_congr (ExactLog.interpret_congr exactAccount) (equiv_refl lnTwo)
  have split : Equiv ((ExactLog.add (ExactLog.scaleNat den first) second).interpret*ᶜlnTwo)
      ((ExactLog.scaleNat den first).interpret*ᶜlnTwo+ᶜsecond.interpret*ᶜlnTwo) :=
    equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl lnTwo)) (add_mul _ _ _)
  have left := equiv_trans split (add_congr
    (equiv_trans (lift_log_scale den first)
      (mul_congr (equiv_refl (natValue den)) (listLog_nats Nat weights
        (fun w => entropyTerm ⟨w,den,denPos⟩))))
    (listLog_nats Nat weights (fun w => massScore base w basePos)))
  exact equiv_trans (equiv_symm left) (equiv_trans large (lift_log_scale weights.sum value))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
