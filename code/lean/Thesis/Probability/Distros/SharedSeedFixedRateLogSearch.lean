import Thesis.Probability.Distros.SharedSeedFixedRateLogWalk
import Thesis.Probability.CountedFractions

/-!
# A finite rational logarithm search

The search uses a denominator (D) specified by the precision calculation.
It starts with the numerator and denominator of the log argument and
walks upwards in consecutive powers of ((D+1)/D). The elementary
Bernoulli inequality gives a stopping sentinel after (D) times the
argument numerator. That number is polynomial for the explicit arguments
and inverse-polynomial precisions used by this reduction.

The search is a conservative polynomial-time construction for this
family. No complexity claim in the binary length of an arbitrary
precision denominator follows from this clock.
-/
namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord

/-- Compute the number of grid steps using charged binary cross-products.
The return value is the numerator of the logarithm estimate over (D). -/
def logSearch (D a b : Nat) : Counted Nat :=
  let step := BinaryNatural.encodeCounted D
  let successor := Scalar.natAdd D 1
  let next := BinaryNatural.encodeCounted successor.value
  let left := BinaryNatural.encodeCounted a
  let right := BinaryNatural.encodeCounted b
  let rounds := Scalar.natMul D a
  let walk := logWalk step.value next.value rounds.value left.value right.value
  ⟨walk.value,successor.visits+step.visits+next.visits+left.visits+right.visits+rounds.visits+walk.visits+12⟩

private theorem bernoulli_step (D j : Nat) :
    D^j*(D+j) ≤ D*(D+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have inner : D*(D+(j+1)) ≤ (D+j)*(D+1) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      rw [Nat.mul_comm j D]
      omega
    rw [Nat.pow_succ D,Nat.pow_succ (D+1)]
    calc
      D^j*D*(D+(j+1)) = D^j*(D*(D+(j+1))) := Nat.mul_assoc ..
      _ ≤ D^j*((D+j)*(D+1)) := Nat.mul_le_mul_left _ inner
      _ = (D^j*(D+j))*(D+1) := (Nat.mul_assoc ..).symm
      _ ≤ (D*(D+1)^j)*(D+1) := Nat.mul_le_mul_right _ ih
      _ = D*((D+1)^j*(D+1)) := Nat.mul_assoc ..

private theorem search_stops (D a b : Nat) (dp : 0 < D) (bp : 0 < b) :
    a * D^(D*a+1) < b * (D+1)^(D*a+1) := by
  let j := D*a+1
  let p := D^j
  let q := (D+1)^j
  have pPos : 0 < p := Nat.pow_pos dp
  have before : D*a < D+j := by dsimp [j]; omega
  have multiplied := Nat.mul_lt_mul_of_pos_left before pPos
  have bound : p*(D+j) ≤ D*q := bernoulli_step D j
  have greater : D*q ≤ D*(b*q) := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_left q bp)
  have cut : D*(a*p) < D*(b*q) := by
    have swap : D*(a*p) = p*(D*a) := by ac_rfl
    rw [swap]
    exact Nat.lt_of_lt_of_le multiplied (Nat.le_trans bound greater)
  apply Nat.lt_of_not_ge
  intro backwards
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left D backwards) cut

/-- No powers are evaluated by the search itself. These are the exact
inequalities certified by its word comparisons. -/
theorem logSearch_bracket (D a b : Nat) (dp : 0 < D) (bp : 0 < b) (ordered : b ≤ a) :
    let j := (logSearch D a b).value
    j ≤ D*a ∧ b*(D+1)^j ≤ a*D^j ∧ a*D^(j+1) < b*(D+1)^(j+1) := by
  let d := BinaryNatural.encode D
  let s := BinaryNatural.encode (D+1)
  let x := BinaryNatural.encode a
  let y := BinaryNatural.encode b
  have start : BinaryNatural.decode y ≤ BinaryNatural.decode x := by
    simpa only [x,y,BinaryNatural.decode_encode] using ordered
  have stop : BinaryNatural.decode x * BinaryNatural.decode d ^ (D*a+1) <
      BinaryNatural.decode y * BinaryNatural.decode s ^ (D*a+1) := by
    simpa only [x,y,d,s,BinaryNatural.decode_encode] using search_stops D a b dp bp
  have bracket := logWalk_bracket d s (D*a) x y start stop
  have steps := logWalk_bounded d s (D*a) x y
  simp only [logSearch,BinaryNatural.encodeCounted_value,Scalar.natMul,Scalar.natAdd]
  exact ⟨steps,by simpa only [x,y,d,s,BinaryNatural.decode_encode] using bracket⟩

/-- A conservative word-width cap in terms of the magnitudes of the
small rational input fields and the number of rounds. -/
def logSearchWidth (D a b : Nat) : Nat := D+1+a+b+2*(D+(D+1))*(D*a)

/-- Charged polynomial including initial encodings, the loop clock and
all of the binary multiplication and comparison inside the search. -/
def logSearchBound (D a b : Nat) : Nat :=
  6*(D+(D+1)+a+b)+17+tariff (D+2)+tariff (D+a+1)+
    D*a*(3*tariff (logSearchWidth D a b)+8+logSearchWidth D a b+D*a)

theorem logSearch_visits (D a b : Nat) : (logSearch D a b).visits ≤ logSearchBound D a b := by
  let d := BinaryNatural.encode D
  let s := BinaryNatural.encode (D+1)
  let x := BinaryNatural.encode a
  let y := BinaryNatural.encode b
  let W := logSearchWidth D a b
  have d0 : d.length ≤ D := BinaryNatural.encode_length_le _
  have s0 : s.length ≤ D+1 := BinaryNatural.encode_length_le _
  have x0 : x.length ≤ a := BinaryNatural.encode_length_le _
  have y0 : y.length ≤ b := BinaryNatural.encode_length_le _
  have mul := Nat.mul_le_mul_right (D*a) (Nat.mul_le_mul_left 2 (Nat.add_le_add d0 s0))
  have fits : x.length+y.length+2*(d.length+s.length)*(D*a) ≤ W := by
    unfold W logSearchWidth
    omega
  have cost := logWalk_visits d s (D*a) W x y (by unfold W logSearchWidth; omega)
    (by unfold W logSearchWidth; omega) fits
  simp only [logSearch,BinaryNatural.encodeCounted_value,BinaryNatural.encodeCounted_visits,Scalar.natMul,Scalar.natAdd]
  change tariff (D+2)+(6*d.length+1)+(6*s.length+1)+(6*x.length+1)+(6*y.length+1)+tariff (D+a+1)+
    (logWalk d s (D*a) x y).visits+12 ≤ _
  unfold logSearchBound
  change _ ≤ 6*(D+(D+1)+a+b)+17+tariff (D+2)+tariff (D+a+1)+D*a*(3*tariff W+8+W+D*a)
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
