import Thesis.CausalTransport.SoundnessRegions

/-!
# Product witnesses for the causal rules

Independence of complementary latent coordinates gives conditional identities
between products of event probabilities. This layer states those identities
for a single product law and for rectangles formed across two interventions.
The conversion to equality of conditional ratios keeps the denominator
support assumptions separate from the product calculation.
-/

namespace Thesis
namespace Causality

open Probability

namespace Kernel

/-- Normalization removes the explicit `P(topEvent)` factor from the
denominator-free product identity. -/
theorem productRecord_inter_equiv_mul
    (model : FiniteLatentSCM S)
    (selected : Fin model.latent.count -> Bool)
    (selectedEvent unselectedEvent : model.latent.Assignment -> Bool)
    (selectedDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected selectedEvent)
    (unselectedDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected unselectedEvent) :
    QProb.Equiv
      ((productRecord model).probVal
        (Probability.inter selectedEvent unselectedEvent))
      (QProb.mul
        ((productRecord model).probVal selectedEvent)
        ((productRecord model).probVal unselectedEvent)) := by
  let intersection := (productRecord model).probVal
    (Probability.inter selectedEvent unselectedEvent)
  let whole := (productRecord model).probVal Probability.topEvent
  have independent := productRecord_complementary_independence model selected
    selectedEvent unselectedEvent selectedDepends unselectedDepends
  have normalized : QProb.Equiv whole QProb.one :=
    (productRecord model).normalization
  exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_one intersection))
    (QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl intersection)
        (QProb.equiv_symm normalized))
      (by simpa [intersection, whole] using QProb.equiv_symm independent))

/-- Conditional independence in cross-product form.  A common conditioning
event may have one component on each side of the latent-root partition. -/
theorem productRecord_conditional_independence_cross
    (model : FiniteLatentSCM S)
    (selected : Fin model.latent.count -> Bool)
    (selectedOutcome selectedCondition unselectedOutcome
      unselectedCondition : model.latent.Assignment -> Bool)
    (selectedOutcomeDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected selectedOutcome)
    (selectedConditionDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected selectedCondition)
    (unselectedOutcomeDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected unselectedOutcome)
    (unselectedConditionDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected unselectedCondition) :
    QProb.Equiv
      (QProb.mul
        ((productRecord model).probVal
          (Probability.inter
            (Probability.inter selectedOutcome selectedCondition)
            unselectedCondition))
        ((productRecord model).probVal
          (Probability.inter selectedCondition
            (Probability.inter unselectedOutcome unselectedCondition))))
      (QProb.mul
        ((productRecord model).probVal
          (Probability.inter
            (Probability.inter selectedOutcome selectedCondition)
            (Probability.inter unselectedOutcome unselectedCondition)))
        ((productRecord model).probVal
          (Probability.inter selectedCondition unselectedCondition))) := by
  let selectedJoint := Probability.inter selectedOutcome selectedCondition
  let unselectedJoint := Probability.inter unselectedOutcome unselectedCondition
  have selectedJointDepends := CanonicalFactorization.DependsOnSelected.inter
    model.latent.count model.latent.Value selected
      selectedOutcome selectedCondition selectedOutcomeDepends
      selectedConditionDepends
  have unselectedJointDepends :=
    CanonicalFactorization.DependsOnUnselected.inter model.latent.count
      model.latent.Value selected unselectedOutcome unselectedCondition
      unselectedOutcomeDepends unselectedConditionDepends
  have leftFactor := productRecord_inter_equiv_mul model selected
    selectedJoint unselectedCondition selectedJointDepends
    unselectedConditionDepends
  have rightFactor := productRecord_inter_equiv_mul model selected
    selectedCondition unselectedJoint selectedConditionDepends
    unselectedJointDepends
  have jointFactor := productRecord_inter_equiv_mul model selected
    selectedJoint unselectedJoint selectedJointDepends unselectedJointDepends
  have conditionFactor := productRecord_inter_equiv_mul model selected
    selectedCondition unselectedCondition selectedConditionDepends
    unselectedConditionDepends
  exact QProb.equiv_trans (QProb.mul_congr leftFactor rightFactor)
    (QProb.equiv_trans (by
      simp only [QProb.Equiv, QProb.mul]
      ac_rfl)
      (QProb.equiv_symm (QProb.mul_congr jointFactor conditionFactor)))

/-- Every kernel distribution is a pushforward of the canonical independent
latent product, including the action-free branch. -/
theorem distribution_probVal_productRecord
    (model : FiniteLatentSCM S) (kernel : Kernel S)
    (reference : S.Assignment) (event : S.Assignment -> Bool) :
    QProb.Equiv ((kernel.distribution model reference).probVal event)
      (productMass model kernel reference event) := by
  unfold productMass productRecord
  cases actionValue : kernel.hasAction with
  | true =>
      simpa [Kernel.distribution, actionValue,
        FiniteLatentSCM.interventionalValue] using
        model.interventionalValue_productRecord
          (kernel.intervention reference) event
  | false =>
      have noAction : forall node, kernel.action node = false :=
        (finAny_eq_false_iff kernel.action).mp (by
          simpa [Kernel.hasAction] using actionValue)
      have noIntervention : kernel.intervention reference =
          FiniteLatentSCM.noIntervention S := by
        funext node
        simp [Kernel.intervention, FiniteLatentSCM.noIntervention,
          noAction node]
      rw [noIntervention]
      simpa [Kernel.distribution, actionValue,
        FiniteLatentSCM.observationalValue,
        FiniteLatentSCM.evalUnder_noIntervention, productMass,
        productRecord] using
        model.observationalValue_productRecord event

/-- The denominator-free cross-product obligation for two conditional kernels. -/
structure CrossProductEquivalentAt (model : FiniteLatentSCM S)
    (left right : Kernel S) (assignment : S.Assignment) : Prop where
  cross : QProb.Equiv
    (QProb.mul
      ((left.distribution model assignment).probVal
        (left.numeratorEvent assignment))
      ((right.distribution model assignment).probVal
        (right.conditionEvent assignment)))
    (QProb.mul
      ((right.distribution model assignment).probVal
        (right.numeratorEvent assignment))
      ((left.distribution model assignment).probVal
        (left.conditionEvent assignment)))

/-- The same cross-product obligation after replacing the supplied latent
prior by its canonical independent product record. -/
structure ProductCrossProductEquivalentAt (model : FiniteLatentSCM S)
    (left right : Kernel S) (assignment : S.Assignment) : Prop where
  cross : QProb.Equiv
    (QProb.mul
      (productMass model left assignment (left.numeratorEvent assignment))
      (productMass model right assignment (right.conditionEvent assignment)))
    (QProb.mul
      (productMass model right assignment (right.numeratorEvent assignment))
      (productMass model left assignment (left.conditionEvent assignment)))

theorem ProductCrossProductEquivalentAt.symm
    {model : FiniteLatentSCM S} {left right : Kernel S}
    {assignment : S.Assignment}
    (equivalent : ProductCrossProductEquivalentAt
      model left right assignment) :
    ProductCrossProductEquivalentAt model right left assignment :=
  ⟨QProb.equiv_symm equivalent.cross⟩

/-- A concrete latent partition witnessing the conditional-independence
identity required by a pair of kernels.  The four equalities isolate the
intervention/structural-equation work; the four dependence fields isolate the
graph-separation work. -/
structure ProductConditionalIndependenceWitnessAt
    (model : FiniteLatentSCM S) (left right : Kernel S)
    (assignment : S.Assignment) where
  selected : Fin model.latent.count -> Bool
  selectedOutcome : model.latent.Assignment -> Bool
  selectedCondition : model.latent.Assignment -> Bool
  unselectedOutcome : model.latent.Assignment -> Bool
  unselectedCondition : model.latent.Assignment -> Bool
  selectedOutcomeDepends : CanonicalFactorization.DependsOnSelected
    model.latent.count model.latent.Value selected selectedOutcome
  selectedConditionDepends : CanonicalFactorization.DependsOnSelected
    model.latent.count model.latent.Value selected selectedCondition
  unselectedOutcomeDepends : CanonicalFactorization.DependsOnUnselected
    model.latent.count model.latent.Value selected unselectedOutcome
  unselectedConditionDepends : CanonicalFactorization.DependsOnUnselected
    model.latent.count model.latent.Value selected unselectedCondition
  leftNumerator :
    productPreimage model left assignment (left.numeratorEvent assignment) =
      Probability.inter
        (Probability.inter selectedOutcome selectedCondition)
        (Probability.inter unselectedOutcome unselectedCondition)
  rightCondition :
    productPreimage model right assignment (right.conditionEvent assignment) =
      Probability.inter selectedCondition unselectedCondition
  rightNumerator :
    productPreimage model right assignment (right.numeratorEvent assignment) =
      Probability.inter selectedCondition
        (Probability.inter unselectedOutcome unselectedCondition)
  leftCondition :
    productPreimage model left assignment (left.conditionEvent assignment) =
      Probability.inter
        (Probability.inter selectedOutcome selectedCondition)
        unselectedCondition

/-- A checked latent partition discharges the canonical-product cross-product
obligation. -/
theorem ProductConditionalIndependenceWitnessAt.toCrossProduct
    {model : FiniteLatentSCM S} {left right : Kernel S}
    {assignment : S.Assignment}
    (witness : ProductConditionalIndependenceWitnessAt
      model left right assignment) :
    ProductCrossProductEquivalentAt model left right assignment := by
  have conditional := productRecord_conditional_independence_cross model
    witness.selected witness.selectedOutcome witness.selectedCondition
    witness.unselectedOutcome witness.unselectedCondition
    witness.selectedOutcomeDepends witness.selectedConditionDepends
    witness.unselectedOutcomeDepends witness.unselectedConditionDepends
  constructor
  unfold productMass
  change QProb.Equiv
    (QProb.mul
      ((productRecord model).probVal
        (productPreimage model left assignment
          (left.numeratorEvent assignment)))
      ((productRecord model).probVal
        (productPreimage model right assignment
          (right.conditionEvent assignment))))
    (QProb.mul
      ((productRecord model).probVal
        (productPreimage model right assignment
          (right.numeratorEvent assignment)))
      ((productRecord model).probVal
        (productPreimage model left assignment
          (left.conditionEvent assignment))))
  rw [witness.leftNumerator, witness.rightCondition,
    witness.rightNumerator, witness.leftCondition]
  exact QProb.equiv_trans (QProb.equiv_symm conditional)
    (QProb.mul_comm _ _)

/-- A latent event factored across a selected/unselected partition of the
independent roots.  Unlike `ProductConditionalIndependenceWitnessAt`, this
does not require the four kernel events to share any of their two factors. -/
structure ProductEventRectangle (model : FiniteLatentSCM S)
    (selected : Fin model.latent.count -> Bool)
    (event : model.latent.Assignment -> Bool) where
  selectedPart : model.latent.Assignment -> Bool
  unselectedPart : model.latent.Assignment -> Bool
  selectedDepends : CanonicalFactorization.DependsOnSelected
    model.latent.count model.latent.Value selected selectedPart
  unselectedDepends : CanonicalFactorization.DependsOnUnselected
    model.latent.count model.latent.Value selected unselectedPart
  factorization : event = Probability.inter selectedPart unselectedPart

theorem ProductEventRectangle.probVal
    {model : FiniteLatentSCM S}
    {selected : Fin model.latent.count -> Bool}
    {event : model.latent.Assignment -> Bool}
    (rectangle : ProductEventRectangle model selected event) :
    QProb.Equiv ((productRecord model).probVal event)
      (QProb.mul
        ((productRecord model).probVal rectangle.selectedPart)
        ((productRecord model).probVal rectangle.unselectedPart)) := by
  cases rectangle with
  | mk selectedPart unselectedPart selectedDepends unselectedDepends
      factorization =>
      subst event
      exact productRecord_inter_equiv_mul model selected
        selectedPart unselectedPart selectedDepends unselectedDepends

/-- A general rectangular factorization of a kernel cross product.

The selected and unselected factors may differ in all four kernel events.
The two component cross identities are therefore expressive enough for
cross-world intervention arguments such as do-calculus Rule 3, without
imposing a pointwise inclusion between the two conditioning events. -/
structure ProductRectangularCrossProductWitnessAt
    (model : FiniteLatentSCM S) (left right : Kernel S)
    (assignment : S.Assignment) where
  selected : Fin model.latent.count -> Bool
  leftNumerator : ProductEventRectangle model selected
    (productPreimage model left assignment (left.numeratorEvent assignment))
  rightCondition : ProductEventRectangle model selected
    (productPreimage model right assignment (right.conditionEvent assignment))
  rightNumerator : ProductEventRectangle model selected
    (productPreimage model right assignment (right.numeratorEvent assignment))
  leftCondition : ProductEventRectangle model selected
    (productPreimage model left assignment (left.conditionEvent assignment))
  selectedCross : QProb.Equiv
    (QProb.mul
      ((productRecord model).probVal leftNumerator.selectedPart)
      ((productRecord model).probVal rightCondition.selectedPart))
    (QProb.mul
      ((productRecord model).probVal rightNumerator.selectedPart)
      ((productRecord model).probVal leftCondition.selectedPart))
  unselectedCross : QProb.Equiv
    (QProb.mul
      ((productRecord model).probVal leftNumerator.unselectedPart)
      ((productRecord model).probVal rightCondition.unselectedPart))
    (QProb.mul
      ((productRecord model).probVal rightNumerator.unselectedPart)
      ((productRecord model).probVal leftCondition.unselectedPart))

/--
Assemble a rectangular cross-product from factors shared in the only places
where the cross identity requires them to agree.

The two numerator events have the same selected-coordinate factor, and the
two conditioning events have the same selected-coordinate factor.  Their
unselected factors may differ between the left and right interventions.  The
selected cross identity is therefore reflexive, while the unselected identity
is commutativity of multiplication.

This shape is strictly more general than putting an entire conditioning
cylinder on the unselected side.  In particular, a rule-3 conditioner `W`
may legitimately share latent roots with `Y`: that common part belongs in
`selectedCondition`, while only the intervention-sensitive residuals need to
lie on the complementary coordinates.
-/
def ProductRectangularCrossProductWitnessAt.of_shared_factors
    (model : FiniteLatentSCM S) (left right : Kernel S)
    (assignment : S.Assignment)
    (selected : Fin model.latent.count -> Bool)
    (selectedNumerator selectedCondition leftResidual rightResidual :
      model.latent.Assignment -> Bool)
    (selectedNumeratorDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected selectedNumerator)
    (selectedConditionDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected selectedCondition)
    (leftResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected leftResidual)
    (rightResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected rightResidual)
    (leftNumerator :
      productPreimage model left assignment (left.numeratorEvent assignment) =
        Probability.inter selectedNumerator leftResidual)
    (rightCondition :
      productPreimage model right assignment (right.conditionEvent assignment) =
        Probability.inter selectedCondition rightResidual)
    (rightNumerator :
      productPreimage model right assignment
          (right.numeratorEvent assignment) =
        Probability.inter selectedNumerator rightResidual)
    (leftCondition :
      productPreimage model left assignment (left.conditionEvent assignment) =
        Probability.inter selectedCondition leftResidual) :
    ProductRectangularCrossProductWitnessAt model left right assignment where
  selected := selected
  leftNumerator :=
    { selectedPart := selectedNumerator
      unselectedPart := leftResidual
      selectedDepends := selectedNumeratorDepends
      unselectedDepends := leftResidualDepends
      factorization := leftNumerator }
  rightCondition :=
    { selectedPart := selectedCondition
      unselectedPart := rightResidual
      selectedDepends := selectedConditionDepends
      unselectedDepends := rightResidualDepends
      factorization := rightCondition }
  rightNumerator :=
    { selectedPart := selectedNumerator
      unselectedPart := rightResidual
      selectedDepends := selectedNumeratorDepends
      unselectedDepends := rightResidualDepends
      factorization := rightNumerator }
  leftCondition :=
    { selectedPart := selectedCondition
      unselectedPart := leftResidual
      selectedDepends := selectedConditionDepends
      unselectedDepends := leftResidualDepends
      factorization := leftCondition }
  selectedCross := QProb.equiv_refl _
  unselectedCross := QProb.mul_comm _ _

/-- Componentwise rectangular cross identities imply the kernel-level
canonical-product cross identity. -/
theorem ProductRectangularCrossProductWitnessAt.toCrossProduct
    {model : FiniteLatentSCM S} {left right : Kernel S}
    {assignment : S.Assignment}
    (witness : ProductRectangularCrossProductWitnessAt
      model left right assignment) :
    ProductCrossProductEquivalentAt model left right assignment := by
  have leftNumeratorFactor := witness.leftNumerator.probVal
  have rightConditionFactor := witness.rightCondition.probVal
  have rightNumeratorFactor := witness.rightNumerator.probVal
  have leftConditionFactor := witness.leftCondition.probVal
  constructor
  unfold productMass
  change QProb.Equiv
    (QProb.mul
      ((productRecord model).probVal
        (productPreimage model left assignment
          (left.numeratorEvent assignment)))
      ((productRecord model).probVal
        (productPreimage model right assignment
          (right.conditionEvent assignment))))
    (QProb.mul
      ((productRecord model).probVal
        (productPreimage model right assignment
          (right.numeratorEvent assignment)))
      ((productRecord model).probVal
        (productPreimage model left assignment
          (left.conditionEvent assignment))))
  exact QProb.equiv_trans
    (QProb.mul_congr leftNumeratorFactor rightConditionFactor)
    (QProb.equiv_trans (by
      simp only [QProb.Equiv, QProb.mul]
      ac_rfl)
      (QProb.equiv_trans
        (QProb.mul_congr witness.selectedCross witness.unselectedCross)
        (QProb.equiv_trans (by
          simp only [QProb.Equiv, QProb.mul]
          ac_rfl)
          (QProb.equiv_symm
            (QProb.mul_congr rightNumeratorFactor
              leftConditionFactor)))))

/-- A fully unselected mask makes every event a rectangle with constant
selected factor `true`. -/
def ProductEventRectangle.of_all_unselected (model : FiniteLatentSCM S)
    (event : model.latent.Assignment -> Bool) :
    ProductEventRectangle model (fun _ => false) event where
  selectedPart := fun _ => true
  unselectedPart := event
  selectedDepends :=
    CanonicalFactorization.DependsOnSelected.const _ _ _ true
  unselectedDepends := by
    intro left right agree
    have heq : left = right := funext fun i => agree i rfl
    subst heq
    rfl
  factorization := by
    funext roots
    simp [Probability.inter]

/-- Identical kernels have a rectangular cross-product: both sides share
the same numerator and condition, and a fully unselected mask makes the
two cross identities reflexive. -/
def ProductRectangularCrossProductWitnessAt.of_kernel_eq
    (model : FiniteLatentSCM S) (left right : Kernel S)
    (assignment : S.Assignment) (heq : left = right) :
    ProductRectangularCrossProductWitnessAt model left right assignment := by
  subst heq
  exact
    { selected := fun _ => false
      leftNumerator :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model left assignment
            (left.numeratorEvent assignment))
      rightCondition :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model left assignment
            (left.conditionEvent assignment))
      rightNumerator :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model left assignment
            (left.numeratorEvent assignment))
      leftCondition :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model left assignment
            (left.conditionEvent assignment))
      selectedCross := QProb.equiv_refl _
      unselectedCross := QProb.equiv_refl _ }

/-- Identical kernels also inhabit the stronger CI shape: the selected
factors are constantly true, the unselected factors are the shared
numerator and condition, and `P(Y, W)` already implies `W`. -/
def ProductConditionalIndependenceWitnessAt.of_kernel_eq
    (model : FiniteLatentSCM S) (left right : Kernel S)
    (assignment : S.Assignment) (heq : left = right) :
    ProductConditionalIndependenceWitnessAt model left right assignment := by
  subst heq
  let num :=
    productPreimage model left assignment (left.numeratorEvent assignment)
  let cond :=
    productPreimage model left assignment (left.conditionEvent assignment)
  let numRect := ProductEventRectangle.of_all_unselected model num
  let condRect := ProductEventRectangle.of_all_unselected model cond
  refine
    { selected := fun _ => false
      selectedOutcome := fun _ => true
      selectedCondition := fun _ => true
      unselectedOutcome := num
      unselectedCondition := cond
      selectedOutcomeDepends :=
        CanonicalFactorization.DependsOnSelected.const _ _ _ true
      selectedConditionDepends :=
        CanonicalFactorization.DependsOnSelected.const _ _ _ true
      unselectedOutcomeDepends := numRect.unselectedDepends
      unselectedConditionDepends := condRect.unselectedDepends
      leftNumerator := ?_
      rightCondition := ?_
      rightNumerator := ?_
      leftCondition := ?_ }
  · funext roots
    simp [num, cond, productPreimage, Kernel.numeratorEvent,
      Kernel.conditionEvent, Probability.inter]
  · funext roots
    simp [cond, productPreimage, Probability.inter]
  · funext roots
    simp [num, cond, productPreimage, Kernel.numeratorEvent,
      Kernel.conditionEvent, Probability.inter]
  · funext roots
    simp [cond, productPreimage, Probability.inter]

namespace SoundnessProduct

/-- Rotate the factors of a three-event cylinder after choosing the common
condition. Rules 1 and 3 use the same Boolean identity before applying the
product law. -/
theorem bool_and_rot_left (a b c : Bool) :
    ((a && b) && c) = ((c && a) && b) := by
  cases a <;> cases b <;> cases c <;> rfl

end SoundnessProduct

theorem ProductCrossProductEquivalentAt.toDistribution
    {model : FiniteLatentSCM S} {left right : Kernel S}
    {assignment : S.Assignment}
    (equivalent : ProductCrossProductEquivalentAt
      model left right assignment) :
    CrossProductEquivalentAt model left right assignment := by
  let leftNumerator := left.distribution_probVal_productRecord model assignment
    (left.numeratorEvent assignment)
  let leftDenominator := left.distribution_probVal_productRecord model assignment
    (left.conditionEvent assignment)
  let rightNumerator := right.distribution_probVal_productRecord model assignment
    (right.numeratorEvent assignment)
  let rightDenominator := right.distribution_probVal_productRecord model assignment
    (right.conditionEvent assignment)
  refine ⟨QProb.equiv_trans
    (QProb.mul_congr leftNumerator rightDenominator)
    (QProb.equiv_trans equivalent.cross
      (QProb.equiv_symm
        (QProb.mul_congr rightNumerator leftDenominator)))⟩

/-- A cross-product identity yields equality of both supported partial ratios. -/
noncomputable def CrossProductEquivalentAt.denote
    {model : FiniteLatentSCM S} {left right : Kernel S}
    {assignment : S.Assignment}
    (equivalent : CrossProductEquivalentAt model left right assignment)
    (leftSupported : ProbabilityTerm.SupportedAt model (.kernel left) assignment)
    (rightSupported : ProbabilityTerm.SupportedAt model (.kernel right) assignment) :
    ProbabilityResult.Equivalent
      (left.denote model assignment) (right.denote model assignment) := by
  let leftNumerator := (left.distribution model assignment).probVal
    (left.numeratorEvent assignment)
  let leftDenominator := (left.distribution model assignment).probVal
    (left.conditionEvent assignment)
  let rightNumerator := (right.distribution model assignment).probVal
    (right.numeratorEvent assignment)
  let rightDenominator := (right.distribution model assignment).probVal
    (right.conditionEvent assignment)
  have leftPositive : 0 < leftDenominator.num := by
    by_cases positive : 0 < leftDenominator.num
    · exact positive
    · change ProbabilityResult.Supported (left.denote model assignment)
        at leftSupported
      simp only [Kernel.denote, leftDenominator,
        ProbabilityResult.divide, dif_neg positive] at leftSupported
      rcases leftSupported with ⟨_, impossible⟩
      cases impossible
  have rightPositive : 0 < rightDenominator.num := by
    by_cases positive : 0 < rightDenominator.num
    · exact positive
    · change ProbabilityResult.Supported (right.denote model assignment)
        at rightSupported
      simp only [Kernel.denote, rightDenominator,
        ProbabilityResult.divide, dif_neg positive] at rightSupported
      rcases rightSupported with ⟨_, impossible⟩
      cases impossible
  simp only [Kernel.denote, leftDenominator, rightDenominator,
    ProbabilityResult.divide,
    dif_pos leftPositive, dif_pos rightPositive]
  exact .value (QProb.div_equiv_of_cross leftPositive rightPositive
    equivalent.cross)

end Kernel
end Causality
end Thesis
