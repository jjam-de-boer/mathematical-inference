import Thesis.Examples.FourCycleRationalFit
import Thesis.CausalTransport.HiddenDAGProbability
import Thesis.Probability.QProbOrder

namespace Thesis.Causality.Examples.FourCycleApproximation

open Probability FiniteProbRecord FourCycleRationalFit

/-!
# Rational approximation without exact rational fitting

The even-parity law from `FourCycleRationalFit` is a limit of actual
finite rational models with the same four-cycle projection and exact
observational support. Each model takes the XOR of the two incident
edge bits at each vertex. A Pell recurrence gives rational edge weights
using only natural-number arithmetic. The event-mass calculation groups
the sixteen source words into complement pairs and proves a single error
bound for all observed events.

Consequently, a test based on finding a fit within every positive
tolerance, even while enforcing exact null events, cannot certify exact
rational feasibility in this class.
-/

private def earlierEdge (vertex : Fin 4) : Fin 4 :=
  ⟨(vertex.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

private def emit (bits : Fin 4 → Bool) (vertex : Fin 4) : Bool :=
  Bool.xor (bits (earlierEdge vertex)) (bits vertex)

private theorem previous_incident : ∀ vertex : Fin 4, endpoints (earlierEdge vertex) vertex = true := by
  decide +kernel

private theorem next_incident : ∀ vertex : Fin 4, endpoints vertex vertex = true := by
  decide +kernel

private def sources : LatentExtension signature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ bit; cases bit <;> decide
  valueDecidableEq := fun _ => inferInstance
  incident := endpoints

private def edgeLaw (positive negative : Nat) (nonzero : 0 < positive + negative) : FiniteProbRecord Bool :=
  ⟨[(false, positive), (true, negative)], positive + negative, nonzero, by
    change positive + (negative + 0) = positive + negative
    rw [Nat.add_zero]⟩

private def xorModel (positive negative : Nat) (nonzero : 0 < positive + negative) : ExactModel signature where
  latent := sources
  factor := fun _ => edgeLaw positive negative nonzero
  prior := FiniteProduct.record 4 (fun _ => Bool) (fun _ => edgeLaw positive negative nonzero)
  product_law := FiniteProduct.record_rectangular_probVal 4 _ _
  mechanism := fun vertex _ edgeBits =>
    Bool.xor (edgeBits (earlierEdge vertex) (previous_incident vertex)) (edgeBits vertex (next_incident vertex))

private theorem xor_eval (positive negative : Nat) (nonzero : 0 < positive + negative)
    (bits : sources.Assignment) : (xorModel positive negative nonzero).eval bits = emit bits := by
  funext vertex
  change (xorModel positive negative nonzero).evalNodeUnder
    (FiniteLatentSCM.noIntervention signature) bits vertex = _
  exact (xorModel positive negative nonzero).evalNodeUnder_unforced _ bits vertex rfl

private theorem compatible (positive negative : Nat) (nonzero : 0 < positive + negative) :
    Compatible (xorModel positive negative nonzero) graph.cliqueRootProjection.observedGraph := by
  constructor
  · change sources.CanonicalSemiMarkovian
    unfold LatentExtension.CanonicalSemiMarkovian
    decide +kernel
  · change ∀ first second : Fin 4, sources.projectedBidirected first second = graph.bidirected first second
    decide +kernel

private def rationalModel (positive negative : Nat) (nonzero : 0 < positive + negative) : ProjectedHiddenDAGModel graph :=
  .onCliqueGraph ((xorModel positive negative nonzero).toHiddenDAGSCM (compatible positive negative nonzero))

/-- Every chosen pair of nonnegative integer weights gives an actual
rational model on the declared four-cycle. Its complete observed law is
the image of four independent copies of the supplied edge record. -/
private theorem rationalModel_event (positive negative : Nat) (nonzero : 0 < positive + negative)
    (event : Event signature.Assignment) :
    QProb.Equiv ((rationalModel positive negative nonzero).model.observationalValue event)
      ((FiniteProduct.record 4 (fun _ => Bool) (fun _ => edgeLaw positive negative nonzero)).probVal
        (fun bits => event (emit bits))) := by
  let model := xorModel positive negative nonzero
  change QProb.Equiv
    ((model.toHiddenDAGSCM (P := graph.cliqueRootProjection) (compatible positive negative nonzero)).observationalValue event) _
  refine QProb.equiv_trans (q := model.observationalValue event)
    (model.toHiddenDAGSCM_observationalValue (P := graph.cliqueRootProjection) (compatible positive negative nonzero) event) ?_
  refine QProb.equiv_trans (model.observationalValue_eq event) ?_
  change QProb.Equiv (model.prior.probVal (fun bits => event (model.eval bits)))
    (model.prior.probVal (fun bits => event (emit bits)))
  apply model.prior.probVal_congr
  intro bits
  exact congrArg event (xor_eval positive negative nonzero bits)

/-- Successive positive integer solutions of `m² + 1 = 2d²`,
obtained by multiplying `m + d√2` by `3 + 2√2` at the level of integer
coefficients. The construction uses no square-root or real operation. -/
private def pell : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 =>
    let (a, b) := pell n
    (3 * a + 4 * b, 2 * a + 3 * b)

private theorem scaled_mul_scaled (k l a b : Nat) :
    (k * a) * (l * b) = (k * l) * (a * b) := by ac_rfl

private theorem sum_square (a b : Nat) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
  ac_rfl

private theorem pell_step (a b : Nat) (equal : a * a + 1 = 2 * (b * b)) :
    (3 * a + 4 * b) * (3 * a + 4 * b) + 1 = 2 * ((2 * a + 3 * b) * (2 * a + 3 * b)) := by
  rw [sum_square (3 * a) (4 * b), sum_square (2 * a) (3 * b)]
  rw [scaled_mul_scaled 3 3 a a, scaled_mul_scaled 3 4 a b, scaled_mul_scaled 4 4 b b,
    scaled_mul_scaled 2 2 a a, scaled_mul_scaled 2 3 a b, scaled_mul_scaled 3 3 b b]
  omega

private theorem pell_square (n : Nat) : (pell n).1 * (pell n).1 + 1 = 2 * ((pell n).2 * (pell n).2) := by
  induction n with
  | zero => rfl
  | succ n ih => exact pell_step _ _ ih

private theorem pell_denominator (n : Nat) : n + 1 ≤ (pell n).2 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change n + 1 + 1 ≤ 2 * (pell n).1 + 3 * (pell n).2
    omega

private theorem pell_under_twice (n : Nat) : (pell n).1 < 2 * (pell n).2 := by
  have square := pell_square n
  apply Nat.lt_of_not_ge
  intro h
  have large := Nat.mul_le_mul h h
  have denominator := pell_denominator n
  have positive : 0 < (pell n).2 * (pell n).2 := Nat.mul_pos (by omega) (by omega)
  have exposed : (2 * (pell n).2) * (2 * (pell n).2) = 4 * ((pell n).2 * (pell n).2) := by
    change (2 * (pell n).2) * (2 * (pell n).2) = (2 * 2) * ((pell n).2 * (pell n).2)
    ac_rfl
  rw [exposed] at large
  omega

private def word (a b c d : Bool) : signature.Assignment := fun vertex => [a,b,c,d].get vertex

private def rootWord (a b c d : Bool) : Fin 4 → Bool :=
  FiniteProduct.extend d (FiniteProduct.extend c (FiniteProduct.extend b
    (FiniteProduct.extend a (fun i : Fin 0 => Fin.elim0 i))))

private theorem emit_rootWord (a b c d : Bool) :
    emit (FiniteProduct.extend d (FiniteProduct.extend c (FiniteProduct.extend b
      (FiniteProduct.extend a (fun i : Fin 0 => Fin.elim0 i))))) =
        word (Bool.xor d a) (Bool.xor a b) (Bool.xor b c) (Bool.xor c d) := by
  funext vertex
  have all : ∀ a b c d : Bool, ∀ vertex : Fin 4,
      emit (rootWord a b c d) vertex = word (Bool.xor d a) (Bool.xor a b) (Bool.xor b c) (Bool.xor c d) vertex := by
    decide +kernel
  exact all a b c d vertex

private def indicator (value : Bool) : Nat := if value then 1 else 0

private theorem eventMass_cons {X : Type} (value : X) (mass : Nat) (rest : List (X × Nat)) (event : Event X) :
    FiniteProbRecord.eventMass ((value, mass) :: rest) event =
      indicator (event value) * mass + FiniteProbRecord.eventMass rest event := by
  cases valueAt : event value <;> simp only [FiniteProbRecord.eventMass, valueAt, indicator,
    Bool.false_eq_true, if_false, if_true, Nat.zero_mul, Nat.one_mul, Nat.zero_add]

private theorem eventMass_nil {X : Type} (event : Event X) : FiniteProbRecord.eventMass [] event = 0 := rfl

private def zeroCount (event : Event signature.Assignment) : Nat :=
  indicator (event (word false false false false))

private def adjacentCount (event : Event signature.Assignment) : Nat :=
  indicator (event (word true true false false)) + indicator (event (word false true true false)) +
    indicator (event (word false false true true)) + indicator (event (word true false false true))

private def balancedCount (event : Event signature.Assignment) : Nat :=
  indicator (event (word true false true false)) + indicator (event (word false true false true)) +
    indicator (event (word true true true true))

-- The two source words giving one observed word differ by global
-- complementation. Group their weights by the number of true source bits.
private def pureWeight (a b : Nat) : Nat := a * a * a * a + b * b * b * b
private def adjacentWeight (a b : Nat) : Nat := a * a * a * b + b * b * b * a
private def balancedWeight (a b : Nat) : Nat := 2 * (a * a * b * b)

private theorem observedMass (event : Event signature.Assignment) :
    (observed.probVal event).num = zeroCount event * 17 + adjacentCount event * 3 + balancedCount event := by
  change FiniteProbRecord.eventMass observed.atoms event = _
  simp only [observed, eventMass_cons, eventMass_nil, Nat.mul_one, Nat.add_zero]
  change indicator (event (word false false false false)) * 17 +
    (indicator (event (word true true false false)) * 3 +
    (indicator (event (word false true true false)) * 3 +
    (indicator (event (word false false true true)) * 3 +
    (indicator (event (word true false false true)) * 3 +
    (indicator (event (word true false true false)) +
    (indicator (event (word false true false true)) +
      indicator (event (word true true true true)))))))) = _
  simp only [zeroCount, adjacentCount, balancedCount]
  omega

private theorem rationalMass (a b : Nat) (positive : 0 < a + b) (event : Event signature.Assignment) :
    ((FiniteProduct.record 4 (fun _ => Bool) (fun _ => edgeLaw a b positive)).probVal
      (fun bits => event (emit bits))).num =
      zeroCount event * pureWeight a b + adjacentCount event * adjacentWeight a b +
        balancedCount event * balancedWeight a b := by
  change FiniteProbRecord.eventMass (FiniteProduct.atoms 4 (fun _ => Bool) (fun _ => edgeLaw a b positive))
    (fun bits => event (emit bits)) = _
  simp only [FiniteProduct.atoms, edgeLaw, FiniteProbRecord.weightedCartesian, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.mul_one, eventMass_cons,
    eventMass_nil, emit_rootWord, Bool.xor_false, Bool.xor_true,
    Bool.not_true, Bool.not_false, zeroCount, adjacentCount, balancedCount, pureWeight, adjacentWeight, balancedWeight]
  simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul]
  ac_rfl

/-- We use the two positive integer weights (2d+m,2d-m). The Pell
identity fixes their product at (2d^2+1), one unit above the product
that the algebraic fit would have at the same denominator. -/
private theorem weight_moments (m d : Nat) (small : m < 2 * d)
    (pellEq : m * m + 1 = 2 * (d * d)) :
    let a := 2 * d + m
    let b := 2 * d - m
    a + b = 4 * d ∧ a * b = 2 * (d * d) + 1 ∧ a * a + b * b + 2 = 12 * (d * d) := by
  let a := 2 * d + m
  let b := 2 * d - m
  change a + b = 4 * d ∧ a * b = 2 * (d * d) + 1 ∧ a * a + b * b + 2 = 12 * (d * d)
  have complement : b + m = 2 * d := Nat.sub_add_cancel (Nat.le_of_lt small)
  have total : a + b = 4 * d := by
    change 2 * d + m + b = _
    omega
  have productShift : a * b + m * m = 4 * (d * d) := by
    calc
      a * b + m * m = (2 * d) * b + m * (b + m) := by
        change (2 * d + m) * b + m * m = _
        rw [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
      _ = (2 * d) * (b + m) := by
        rw [complement, Nat.mul_comm m (2 * d), ← Nat.mul_add, complement]
      _ = _ := by rw [complement, scaled_mul_scaled]
  have product : a * b = 2 * (d * d) + 1 := by omega
  have totalSquared := sum_square a b
  rw [total, scaled_mul_scaled, product] at totalSquared
  exact ⟨total, product, by omega⟩

/-- After rescaling the observed law by (8u^2), for (u=d^2),
the three weight types have explicit integer corrections. The identity for each type is kept subtraction-free. -/
private theorem weight_corrections (a b u : Nat) (product : a * b = 2 * u + 1)
    (squares : a * a + b * b + 2 = 12 * u) :
    pureWeight a b + 56 * u = (8 * (u * u)) * 17 + 2 ∧
    adjacentWeight a b + 2 = (8 * (u * u)) * 3 + 8 * u ∧
    balancedWeight a b = 8 * (u * u) + 8 * u + 2 := by
  let squareSum := a * a + b * b
  have squareSumEq : squareSum + 2 = 12 * u := squares
  have sumSquared := sum_square squareSum 2
  rw [squareSumEq, scaled_mul_scaled 12 12 u u, Nat.mul_comm squareSum 2,
    ← Nat.mul_assoc 2 2 squareSum] at sumSquared
  have productSquared : (a * b) * (a * b) = 4 * (u * u) + 4 * u + 1 := by
    rw [product, sum_square (2 * u) 1, scaled_mul_scaled 2 2 u u, Nat.mul_one, ← Nat.mul_assoc 2 2 u]
  have pureId : pureWeight a b + 2 * ((a * b) * (a * b)) = squareSum * squareSum := by
    change _ = (a * a + b * b) * (a * a + b * b)
    rw [sum_square]
    unfold pureWeight
    ac_rfl
  have adjacentId : adjacentWeight a b + 2 * (a * b) = (a * b) * (squareSum + 2) := by
    change _ = (a * b) * ((a * a + b * b) + 2)
    simp only [adjacentWeight, Nat.mul_add]
    ac_rfl
  have balancedId : balancedWeight a b = 2 * ((a * b) * (a * b)) := by
    unfold balancedWeight
    ac_rfl
  rw [productSquared] at pureId balancedId
  rw [product, squareSumEq, Nat.add_mul, scaled_mul_scaled 2 12 u u, Nat.one_mul] at adjacentId
  have basePure : (8 * (u * u)) * 17 = 136 * (u * u) := by
    rw [Nat.mul_comm _ 17, ← Nat.mul_assoc]
  have baseAdjacent : (8 * (u * u)) * 3 = 24 * (u * u) := by
    rw [Nat.mul_comm _ 3, ← Nat.mul_assoc]
  rw [basePure, baseAdjacent]
  exact ⟨by omega, by omega, by omega⟩

private theorem indicator_le_one (value : Bool) : indicator value ≤ 1 := by cases value <;> decide

private theorem count_bounds (event : Event signature.Assignment) :
    zeroCount event ≤ 1 ∧ adjacentCount event ≤ 4 ∧ balancedCount event ≤ 3 := by
  refine ⟨indicator_le_one _, ?_, ?_⟩
  · unfold adjacentCount
    have first := indicator_le_one (event (word true true false false))
    have second := indicator_le_one (event (word false true true false))
    have third := indicator_le_one (event (word false false true true))
    have fourth := indicator_le_one (event (word true false false true))
    omega
  · unfold balancedCount
    have first := indicator_le_one (event (word true false true false))
    have second := indicator_le_one (event (word false true false true))
    have third := indicator_le_one (event (word true true true true))
    omega

/-- After clearing denominators the deficit and the surplus each cost at
most (64u). We count all eight possible observed rows, so the estimate
holds simultaneously for every Boolean event, including zero events. -/
private theorem mass_close (event : Event signature.Assignment) (a b u : Nat)
    (nonzero : 0 < a + b) (positive : 0 < u) (product : a * b = 2 * u + 1)
    (squares : a * a + b * b + 2 = 12 * u) :
    let prior := FiniteProduct.record 4 (fun _ => Bool) (fun _ => edgeLaw a b nonzero)
    let actual := (prior.probVal (fun bits => event (emit bits))).num
    let target := 8 * (u * u) * (observed.probVal event).num
    actual ≤ target + 64 * u ∧ target ≤ actual + 64 * u := by
  dsimp only
  rw [rationalMass, observedMass]
  let zeroRow := zeroCount event
  let adjacent := adjacentCount event
  let balanced := balancedCount event
  let actual := zeroRow * pureWeight a b + adjacent * adjacentWeight a b + balanced * balancedWeight a b
  let target := 8 * (u * u) * (zeroRow * 17 + adjacent * 3 + balanced)
  change actual ≤ target + 64 * u ∧ target ≤ actual + 64 * u
  obtain ⟨pureEq, adjacentEq, balancedEq⟩ := weight_corrections a b u product squares
  have balance : actual + (zeroRow * (56 * u) + adjacent * 2) =
      target + (zeroRow * 2 + adjacent * (8 * u) + balanced * (8 * u + 2)) := by
    calc
      _ = zeroRow * (pureWeight a b + 56 * u) + adjacent * (adjacentWeight a b + 2) +
          balanced * balancedWeight a b := by
        unfold actual
        simp only [Nat.mul_add]
        ac_rfl
      _ = _ := by
        rw [pureEq, adjacentEq, balancedEq]
        unfold target
        simp only [Nat.mul_add]
        ac_rfl
  have counts : zeroRow ≤ 1 ∧ adjacent ≤ 4 ∧ balanced ≤ 3 := count_bounds event
  obtain ⟨zeroBound, adjacentBound, balancedBound⟩ := counts
  have deficitZero := Nat.mul_le_mul_right (56 * u) zeroBound
  have deficitAdjacent := Nat.mul_le_mul_right 2 adjacentBound
  have surplusZero := Nat.mul_le_mul_right 2 zeroBound
  have surplusAdjacent := Nat.mul_le_mul_right (8 * u) adjacentBound
  have surplusBalanced := Nat.mul_le_mul_right (8 * u + 2) balancedBound
  have deficitConstant : 1 * (56 * u) = 56 * u := Nat.one_mul _
  have adjacentConstant : 4 * (8 * u) = 32 * u := by rw [← Nat.mul_assoc]
  have balancedConstant : 3 * (8 * u + 2) = 24 * u + 6 := by rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [deficitConstant] at deficitZero
  rw [adjacentConstant] at surplusAdjacent
  rw [balancedConstant] at surplusBalanced
  exact ⟨by omega, by omega⟩

private def positiveWeight (stage : Nat) : Nat := 2 * (pell stage).2 + (pell stage).1

private def negativeWeight (stage : Nat) : Nat := 2 * (pell stage).2 - (pell stage).1

private theorem stageNonzero (stage : Nat) : 0 < positiveWeight stage + negativeWeight stage := by
  have nonzero : 0 < negativeWeight stage := Nat.sub_pos_of_lt (pell_under_twice stage)
  omega

/-- A rational SCM on the unchanged four-cycle for each requested stage.
Its edge bits are independently sampled, all with the same bias. -/
def approximation (stage : Nat) : ProjectedHiddenDAGModel graph :=
  rationalModel (positiveWeight stage) (negativeWeight stage) (stageNonzero stage)

/-- Comparison on a common denominator, using a numerator bound.
The rational addition itself can retain a larger denominator. -/
private theorem le_add_of_common_den (p q error : QProb)
    (pqDen : p.den = q.den) (errorDen : error.den = q.den)
    (bound : p.num ≤ q.num + error.num) : QProb.LE p (QProb.add q error) := by
  let sum : QProb := ⟨q.num + error.num, q.den, q.den_pos⟩
  have eqError : QProb.Equiv error ⟨error.num, q.den, q.den_pos⟩ := by
    change error.num * q.den = error.num * error.den
    rw [errorDen]
  have eqSum : QProb.Equiv (QProb.add q error) sum :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl q) eqError)
      (QProb.add_mk_same_den q.den q.den_pos q.num error.num)
  exact QProb.le_congr (QProb.equiv_refl p) (QProb.equiv_symm eqSum)
    (QProb.le_of_same_den (q := sum) pqDen bound)

/-- Every observed event is within (1/(n+1)) of the obstructed law
in the rational model at stage (n). The model is chosen before the
event, so this is a single uniform approximation of the whole law. -/
theorem approximation_event (stage : Nat) (event : Event signature.Assignment) :
    let actual := (approximation stage).model.observationalValue event
    let target := observed.probVal event
    let error : QProb := ⟨1, stage + 1, Nat.succ_pos stage⟩
    QProb.LE actual (QProb.add target error) ∧ QProb.LE target (QProb.add actual error) := by
  let d := (pell stage).2
  let u := d * d
  let a := positiveWeight stage
  let b := negativeWeight stage
  have nonzero : 0 < a + b := stageNonzero stage
  have growth : stage + 1 ≤ d := pell_denominator stage
  have dPos : 0 < d := by omega
  have uPos : 0 < u := Nat.mul_pos dPos dPos
  obtain ⟨total, product, squares⟩ : a + b = 4 * d ∧ a * b = 2 * u + 1 ∧
      a * a + b * b + 2 = 12 * u :=
    weight_moments (pell stage).1 d (pell_under_twice stage) (pell_square stage)
  let prior := FiniteProduct.record 4 (fun _ => Bool) (fun _ => edgeLaw a b nonzero)
  let raw := prior.probVal (fun bits => event (emit bits))
  let actual := (approximation stage).model.observationalValue event
  let target := observed.probVal event
  let requested : QProb := ⟨1, stage + 1, Nat.succ_pos stage⟩
  have exactEvent : QProb.Equiv actual raw := rationalModel_event a b nonzero event
  let den := 256 * (u * u)
  have denPos : 0 < den := Nat.mul_pos (by decide) (Nat.mul_pos uPos uPos)
  have rawDen : raw.den = den := by
    change (a + b) * ((a + b) * ((a + b) * ((a + b) * 1))) = _
    rw [total, Nat.mul_one]
    calc
      _ = ((4 * d) * (4 * d)) * ((4 * d) * (4 * d)) := by ac_rfl
      _ = _ := by rw [scaled_mul_scaled 4 4 d d, scaled_mul_scaled 16 16 (d * d) (d * d)]
  let targetScaled : QProb := ⟨8 * (u * u) * target.num, den, denPos⟩
  let error : QProb := ⟨64 * u, den, denPos⟩
  have targetEq : QProb.Equiv target targetScaled := by
    change target.num * (256 * (u * u)) = (8 * (u * u) * target.num) * 32
    have scale : 256 * (u * u) = 32 * (8 * (u * u)) := by rw [← Nat.mul_assoc 32 8 (u * u)]
    rw [scale]
    ac_rfl
  have dLeU : d ≤ u := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d from dPos)
  have errorBound : QProb.LE error requested := by
    change (64 * u) * (stage + 1) ≤ 1 * (256 * (u * u))
    calc
      _ ≤ (64 * u) * u := Nat.mul_le_mul_left _ (Nat.le_trans growth dLeU)
      _ ≤ _ := by
        rw [Nat.one_mul, Nat.mul_assoc]
        exact Nat.mul_le_mul_right (u * u) (by decide)
  obtain ⟨upper, lower⟩ := mass_close event a b u nonzero uPos product squares
  have upperRaw : QProb.LE raw (QProb.add targetScaled error) :=
    le_add_of_common_den raw targetScaled error rawDen rfl upper
  have lowerRaw : QProb.LE targetScaled (QProb.add raw error) :=
    le_add_of_common_den targetScaled raw error rawDen.symm rawDen.symm lower
  change QProb.LE actual (QProb.add target requested) ∧ QProb.LE target (QProb.add actual requested)
  exact ⟨QProb.le_trans (QProb.le_congr exactEvent.symm
      (QProb.add_congr targetEq.symm (QProb.equiv_refl error)) upperRaw)
      (QProb.add_le_add (QProb.le_refl target) errorBound),
    QProb.le_trans (QProb.le_congr targetEq.symm
      (QProb.add_congr exactEvent.symm (QProb.equiv_refl error)) lowerRaw)
      (QProb.add_le_add (QProb.le_refl actual) errorBound)⟩

/-- The approximation preserves the exact observational support. Each
of the eight even-parity rows has a positive weight of the same type as
in the target law. Every odd row has zero weight throughout. -/
theorem approximation_event_null_iff (stage : Nat) (event : Event signature.Assignment) :
    ((approximation stage).model.observationalValue event).num = 0 ↔
      (observed.probVal event).num = 0 := by
  let a := positiveWeight stage
  let b := negativeWeight stage
  have bPos : 0 < b := Nat.sub_pos_of_lt (pell_under_twice stage)
  have aPos : 0 < a := by
    have dPos : 0 < (pell stage).2 := Nat.lt_of_lt_of_le (Nat.succ_pos stage) (pell_denominator stage)
    unfold a positiveWeight
    omega
  have purePos : 0 < pureWeight a b := by
    have left := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos aPos aPos) aPos) aPos
    unfold pureWeight
    omega
  have adjacentPos : 0 < adjacentWeight a b := by
    have left := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos aPos aPos) aPos) bPos
    unfold adjacentWeight
    omega
  have balancedPos : 0 < balancedWeight a b :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos aPos aPos) bPos) bPos)
  have transfer := rationalModel_event a b (stageNonzero stage) event
  change ((rationalModel a b (stageNonzero stage)).model.observationalValue event).num = 0 ↔ _
  rw [QProb.equiv_num_zero_iff transfer, rationalMass, observedMass]
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt purePos, Nat.ne_of_gt adjacentPos,
    Nat.ne_of_gt balancedPos, Nat.ne_of_gt (show 0 < 17 by decide), Nat.ne_of_gt (show 0 < 3 by decide),
    or_false]

/-- For every positive rational tolerance an actual finite rational model
meets that tolerance on every event and has the same null events. The
earlier four-cycle theorem excludes exact fits, irrespective
of its hidden DAG or hidden alphabets. -/
theorem approximate_but_no_exact_fit :
    (∀ error : QProb, 0 < error.num → ∃ model : ProjectedHiddenDAGModel graph, ∀ event,
      QProb.LE (model.model.observationalValue event) (QProb.add (observed.probVal event) error) ∧
      QProb.LE (observed.probVal event) (QProb.add (model.model.observationalValue event) error) ∧
      ((model.model.observationalValue event).num = 0 ↔ (observed.probVal event).num = 0)) ∧
    (∀ model : ProjectedHiddenDAGModel graph,
      (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) → False) := by
  refine ⟨?_, no_rational_fit⟩
  intro error positive
  have small : QProb.LE ⟨1, error.den + 1, Nat.succ_pos error.den⟩ error := by
    change 1 * error.den ≤ error.num * (error.den + 1)
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_succ _) (by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (error.den + 1) positive)
  refine ⟨approximation error.den, ?_⟩
  intro event
  obtain ⟨upper, lower⟩ := approximation_event error.den event
  exact ⟨QProb.le_trans upper (QProb.add_le_add (QProb.le_refl _) small),
    QProb.le_trans lower (QProb.add_le_add (QProb.le_refl _) small),
    approximation_event_null_iff error.den event⟩

end Thesis.Causality.Examples.FourCycleApproximation
