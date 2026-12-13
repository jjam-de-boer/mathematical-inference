import Thesis.Probability.Distros.SharedSeedParityFair

/-!
# Single-check binary linear codes with free coordinates

A parity mask defines a binary linear code by requiring the dot product
with the mask to vanish over `F₂`. The dual has the zero character and
one extra character when the mask is nonzero. The two-character formula
survives free coordinates. The full-word modal mass bound need not
survive, since a private fair bit in an ignored slot can remain random
under certain acceptance.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

/-- The nonzero dual character reads only the masked coordinates. -/
def maskedOdd (mask word : Word n) : Bool := odd (fun i => mask i && word i)

/-- The signed difference of accepted and rejected counts is the product
of the active one-bit biases, times the unmasked denominators. Adding
the zero-character count (the denominator) and dividing by two gives
the usual two-character probability formula for the kernel of the mask. -/
theorem masked_component_counts [DecidableEq Z] (model : Protocol Z n) (z : Z) (mask : Word n) :
    (eventMass (model.component z).atoms (fun word => !maskedOdd mask word) : Int)-
      (eventMass (model.component z).atoms (maskedOdd mask) : Int) =
      iProduct n (fun i => if mask i then ((QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).den : Int)-2*(model.chance z i).num
        else (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).den) := by
  rw [← signedMass_character]
  have factor : (fun word : Word n => characterSign (maskedOdd mask word)) =
      (fun word => iProduct n (fun i => characterSign (mask i && word i))) :=
    funext (fun word => (iProduct_characterSign n (fun i => mask i && word i)).symm)
  rw [factor]
  refine (record_signedMass_rectangular n (fun _ => Bool) (fun i => QProb.bernoulliRecord (model.chance z i)
    (model.bounded z i)) (fun i bit => characterSign (mask i && bit))).trans ?_
  apply iProduct_congr
  intro i
  let p := model.chance z i
  let localLaw := QProb.bernoulliRecord p (model.bounded z i)
  have bounded : p.num ≤ p.den := by
    simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using model.bounded z i
  have den : localLaw.den = p.den := Nat.sub_add_cancel bounded
  cases active : mask i
  · simp only [active,Bool.false_and,characterSign,Bool.false_eq_true,if_false]
    change localLaw.signedMass (fun _ => 1) = _
    rw [signedMass_const,Int.mul_one]
  · simp only [active,Bool.true_and,if_true]
    change localLaw.signedMass characterSign = (localLaw.den : Int)-2*(p.num : Int)
    rw [den]
    exact bernoulli_sign p (model.bounded z i)

private def twoBitMask (i : Fin 3) : Bool := decide (i.val < 2)

/-- A constant seed fixes the first two bits to zero and leaves an
ignored third bit fair. The code check itself still involves two bits. -/
def freeBitWitness : Protocol Unit 3 where
  seed := (fair 3).seed
  grid := (fair 3).grid
  support := (fair 3).support
  chance := fun _ i => if twoBitMask i then QProb.zero else half
  bounded := by intro z i; cases mask : twoBitMask i <;> simp only [mask,Bool.false_eq_true,if_false,if_true] <;> decide

/-- The analogue of `parity_mode_count` is false with a free coordinate.
The literal three-bit record has acceptance one, rejection zero and
modal singleton mass one half. Restricting the readout to active bits
would lose this obstruction. -/
theorem freeBit_counterexample :
    let r := freeBitWitness.component ()
    eventMass r.atoms (fun w => !maskedOdd twoBitMask w) = r.den ∧
      eventMass r.atoms (maskedOdd twoBitMask) = 0 ∧
      2*eventMass r.atoms (singletonEvent (freeBitWitness.modalWord ())) = r.den ∧
      0 < r.den := by decide +kernel

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
