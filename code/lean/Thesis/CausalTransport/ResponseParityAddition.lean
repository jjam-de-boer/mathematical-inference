import Thesis.CausalTransport.ResponseParityMultiplication

namespace Thesis.Causality.ResponseParityMeasurement.AdditionGate

open Probability FiniteProbRecord QualitativeTies

/-!
# Addition by complementary response rates

For each operand, two fixed report rows cancel that row's own positive
auxiliary factor. The resulting equations are (a=zr) and
(b=z(1-r)), using opposite demands for the same ratio arm.
Both claims concern the same extracted parity distribution in a
fitting native model.
-/

/-- Six distinct arms serve as the two operands, result, ratio and
two auxiliary rates. They can be embedded in a larger shared panel. -/
abbrev Layout (count : Nat) := TestedArms 6 count

variable {count : Nat} (layout : Layout count)

def operandSlot (side : Bool) : Fin 6 := if side then 1 else 0
def auxiliarySlot (side : Bool) : Fin 6 := if side then 5 else 4

def operand (side : Bool) : Fin count := layout.index (operandSlot side)
def result : Fin count := layout.index 2
def ratio : Fin count := layout.index 3
def auxiliary (side : Bool) : Fin count := layout.index (auxiliarySlot side)

private def tripleSlot (side : Bool) (i : Fin 3) : Fin 6 :=
  if i.val = 0 then 3 else if i.val = 1 then 2 else auxiliarySlot side

private def pairSlot (side : Bool) (i : Fin 2) : Fin 6 :=
  if i.val = 0 then operandSlot side else auxiliarySlot side

def tripleArms (side : Bool) : TestedArms 3 count where
  index := fun i => layout.index (tripleSlot side i)
  injective := by
    have distinct : ∀ side i j, tripleSlot side i = tripleSlot side j → i = j := by decide
    intro i j equal
    exact distinct side i j (layout.injective equal)

def pairArms (side : Bool) : TestedArms 2 count where
  index := fun i => layout.index (pairSlot side i)
  injective := by
    have distinct : ∀ side i j, pairSlot side i = pairSlot side j → i = j := by decide
    intro i j equal
    exact distinct side i j (layout.injective equal)

def demand (side : Bool) : Word count := fun i => if i = ratio layout then !side else true

private theorem operand_ne_ratio (side : Bool) : operand layout side ≠ ratio layout := by
  intro equal
  have slots := layout.injective equal
  cases side <;> contradiction

private theorem result_ne_ratio : result layout ≠ ratio layout := by
  intro equal
  have slots := layout.injective equal
  contradiction

private theorem auxiliary_ne_ratio (side : Bool) : auxiliary layout side ≠ ratio layout := by
  intro equal
  have slots := layout.injective equal
  cases side <;> contradiction

/-- Fixed all-pass mass on all four rows. -/
def fixedPass : BoundedRate := MultiplicationGate.fixedPass

private theorem fixedPass_small : fixedPass.val.LE EqualQuotas.quarter := by decide

private def selectSide (menu : Fin 4) : Bool := decide (2 ≤ menu.val)
private def selectTriple (menu : Fin 4) : Bool := menu.val % 2 == 0

def law : MenuLaw count 4 where
  selector := ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], 4, by decide, rfl⟩
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := fun menu =>
    if selectTriple menu then (tripleArms layout (selectSide menu)).active
    else (pairArms layout (selectSide menu)).active
  demand := fun menu => demand layout (selectSide menu)
  reports := fun menu =>
    if selectTriple menu then
      (EqualQuotas.asymmetricReport fixedPass fixedPass_small).map (tripleArms layout (selectSide menu)).reportRoute
    else (EqualQuotas.pairReport fixedPass).map (pairArms layout (selectSide menu)).reportRoute

theorem admissible : (law layout).Admissible where
  menuPositive := by
    have positive : ∀ menu : Fin 4,
        (show FiniteProbRecord (Fin 4) from ⟨[(0, 1), (1, 1), (2, 1), (3, 1)], 4, by decide, rfl⟩).EventPositive
          (singletonEvent menu) := by decide +kernel
    exact positive
  levels := by
    intro _ i _ bit
    cases bit <;> change 0 < 1 <;> decide
  reportsAdmitted := by
    intro menu
    cases selected : selectTriple menu with
    | false =>
      simpa only [law, selected, Bool.false_eq_true, if_false] using
        (pairArms layout (selectSide menu)).relabel_admitted (EqualQuotas.pairReport fixedPass)
    | true =>
      simpa only [law, selected, if_true] using
        (tripleArms layout (selectSide menu)).relabel_admitted (EqualQuotas.asymmetricReport fixedPass fixedPass_small)

theorem advertised_all_pass (menu : Fin 4) : (((law layout).reports menu).probVal Option.isNone).Equiv fixedPass.val := by
  cases selected : selectTriple menu with
  | false =>
    simp only [law, selected, Bool.false_eq_true, if_false]
    exact QProb.equiv_trans ((pairArms layout (selectSide menu)).relabel_all_pass _) (EqualQuotas.pairReport_all_pass fixedPass)
  | true =>
    simp only [law, selected, if_true]
    exact QProb.equiv_trans ((tripleArms layout (selectSide menu)).relabel_all_pass _)
      (EqualQuotas.asymmetricReport_all_pass fixedPass fixedPass_small)

private def rowRate (factors : Fin count → FiniteProbRecord Bool) (side : Bool) (i : Fin count) : QProb :=
  (factors i).probVal (singletonEvent (demand layout side i))

def ratioRate (factors : Fin count → FiniteProbRecord Bool) (side : Bool) : QProb :=
  (factors (ratio layout)).probVal (singletonEvent (!side))

private theorem ratio_eq (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    rowRate layout factors side (ratio layout) = ratioRate layout factors side := by
  simp only [rowRate, ratioRate, demand, if_true]

private theorem operand_eq (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    rowRate layout factors side (operand layout side) = MultiplicationGate.armRate factors (operand layout side) := by
  simp only [rowRate, MultiplicationGate.armRate, demand, if_neg (operand_ne_ratio layout side)]

private theorem result_eq (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    rowRate layout factors side (result layout) = MultiplicationGate.armRate factors (result layout) := by
  simp only [rowRate, MultiplicationGate.armRate, demand, if_neg (result_ne_ratio layout)]

private theorem auxiliary_eq (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    rowRate layout factors side (auxiliary layout side) = MultiplicationGate.armRate factors (auxiliary layout side) := by
  simp only [rowRate, MultiplicationGate.armRate, demand, if_neg (auxiliary_ne_ratio layout side)]

private theorem triple_product (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    (FiniteProduct.qProduct 3 (fun i => rowRate layout factors side ((tripleArms layout side).index i))).Equiv
      ((MultiplicationGate.armRate factors (auxiliary layout side)).mul
        ((MultiplicationGate.armRate factors (result layout)).mul (ratioRate layout factors side))) := by
  change ((rowRate layout factors side (auxiliary layout side)).mul
    ((rowRate layout factors side (result layout)).mul
      ((rowRate layout factors side (ratio layout)).mul QProb.one))).Equiv _
  rw [auxiliary_eq, result_eq, ratio_eq]
  exact QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _))

private theorem pair_product (factors : Fin count → FiniteProbRecord Bool) (side : Bool) :
    (FiniteProduct.qProduct 2 (fun i => rowRate layout factors side ((pairArms layout side).index i))).Equiv
      ((MultiplicationGate.armRate factors (auxiliary layout side)).mul
        (MultiplicationGate.armRate factors (operand layout side))) := by
  change ((rowRate layout factors side (auxiliary layout side)).mul
    ((rowRate layout factors side (operand layout side)).mul QProb.one)).Equiv _
  rw [auxiliary_eq, operand_eq]
  exact QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)

private def tripleMenu (side : Bool) : Fin 4 := if side then 2 else 0
private def pairMenu (side : Bool) : Fin 4 := if side then 3 else 1

private theorem triple_selected (side : Bool) :
    selectTriple (tripleMenu side) = true := by cases side <;> rfl
private theorem pair_selected (side : Bool) :
    selectTriple (pairMenu side) = false := by cases side <;> rfl
private theorem triple_side (side : Bool) :
    selectSide (tripleMenu side) = side := by cases side <;> rfl
private theorem pair_side (side : Bool) :
    selectSide (pairMenu side) = side := by cases side <;> rfl

private theorem complementary (factor : FiniteProbRecord Bool) :
    ((factor.probVal (singletonEvent true)).add (factor.probVal (singletonEvent false))).Equiv QProb.one := by
  have complement_eq : (fun bit => !(singletonEvent true bit)) = singletonEvent false := by
    funext bit
    cases bit <;> rfl
  have partition := (eventMass_add_complement factor.atoms (singletonEvent true)).trans factor.total_mass
  rw [complement_eq] at partition
  simp only [QProb.add, QProb.Equiv, QProb.one, probVal, Nat.mul_one, Nat.one_mul, ← Nat.add_mul]
  rw [partition]

/-- The four local products force addition, including when the rows
are embedded in a larger shared menu. -/
theorem addition_of_products
    (factors : Fin count → FiniteProbRecord Bool) (products : (law layout).ProductEquations factors) :
    let rates := MultiplicationGate.armRate factors
    (rates (result layout)).Equiv ((rates (operand layout false)).add (rates (operand layout true))) := by
  let rates := MultiplicationGate.armRate factors
  have operand_matches (side : Bool) :
      (rates (operand layout side)).Equiv ((rates (result layout)).mul (ratioRate layout factors side)) := by
    have large : fixedPass.val.Equiv
        (FiniteProduct.qProduct count (fun arm =>
          if (tripleArms layout side).active arm then rowRate layout factors side arm else QProb.one)) := by
      simpa only [law, triple_selected, triple_side, if_true, rowRate] using
        QProb.equiv_trans (QProb.equiv_symm (advertised_all_pass layout (tripleMenu side))) (products (tripleMenu side))
    have small : fixedPass.val.Equiv
        (FiniteProduct.qProduct count (fun arm =>
          if (pairArms layout side).active arm then rowRate layout factors side arm else QProb.one)) := by
      simpa only [law, pair_selected, pair_side, Bool.false_eq_true, if_false, rowRate] using
        QProb.equiv_trans (QProb.equiv_symm (advertised_all_pass layout (pairMenu side))) (products (pairMenu side))
    have withRatio := QProb.equiv_trans large
      (QProb.equiv_trans ((tripleArms layout side).qProduct_tested _) (triple_product layout factors side))
    have withOperand := QProb.equiv_trans small
      (QProb.equiv_trans ((pairArms layout side).qProduct_tested _) (pair_product layout factors side))
    have positive : 0 < (rates (auxiliary layout side)).num :=
      Nat.pos_of_mul_pos_right ((QProb.equiv_num_pos_iff withOperand).mp (by decide))
    exact FixedMeasurementArithmetic.mul_cancel_positive positive
      (QProb.equiv_trans (QProb.equiv_symm withOperand) withRatio)
  apply QProb.equiv_symm
  refine QProb.equiv_trans (QProb.add_congr (operand_matches false) (operand_matches true)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib _ _ _)) ?_
  exact QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) (complementary (factors (ratio layout)))) (QProb.mul_one _)

/-- Every native fit of the declared menu projection forces addition. -/
theorem fitted_addition
    {projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 4) count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 4) count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 4) count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv ((MenuNative.reference 0 (law layout)).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities 0 native projected)
    (rates (result layout)).Equiv ((rates (operand layout false)).add (rates (operand layout true))) :=
  addition_of_products layout _ (MenuNative.fitted_menu_products 0 native projected (admissible layout) fit)

/-- Fixed quota obligations for the four local rows against one shared
factor bank. Extra panel arms can have arbitrary independent factors. -/
structure RoutingConditions (factors : Fin count → FiniteProbRecord Bool) : Prop where
  operandSmall : ∀ side, (MultiplicationGate.armRate factors (operand layout side)).LE EqualQuotas.quarter
  resultSmall : (MultiplicationGate.armRate factors (result layout)).LE EqualQuotas.quarter
  ratioBound : ∀ side, (ratioRate layout factors side).LE EqualQuotas.threeQuarters
  auxiliarySmall : ∀ side, (MultiplicationGate.armRate factors (auxiliary layout side)).LE EqualQuotas.quarter
  triplePass : ∀ side, ((MultiplicationGate.armRate factors (auxiliary layout side)).mul
    ((MultiplicationGate.armRate factors (result layout)).mul (ratioRate layout factors side))).Equiv fixedPass.val
  pairPass : ∀ side, ((MultiplicationGate.armRate factors (auxiliary layout side)).mul
    (MultiplicationGate.armRate factors (operand layout side))).Equiv fixedPass.val

/-- Either type of row can be embedded into a larger menu with the
same underlying factors. -/
def localRow (factors : Fin count → FiniteProbRecord Bool)
    (wellRouted : RoutingConditions layout factors) (menu : Fin 4) :
    LocalMenuRouting factors ((law layout).active menu) ((law layout).demand menu)
      ((law layout).reports menu) := by
  let side := selectSide menu
  cases selected : selectTriple menu with
  | false =>
    simp only [law, selected, Bool.false_eq_true, if_false]
    apply LocalMenuRouting.ofPairQuotas factors (pairArms layout side) (demand layout side) fixedPass
    · exact QProb.equiv_trans (pair_product layout factors side) (wellRouted.pairPass side)
    · intro i
      have casesIndex : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases casesIndex i with rfl | rfl
      · change (rowRate layout factors side (operand layout side)).LE _
        rw [operand_eq]
        exact QProb.le_trans (wellRouted.operandSmall side) (by decide)
      · change (rowRate layout factors side (auxiliary layout side)).LE _
        rw [auxiliary_eq]
        exact QProb.le_trans (wellRouted.auxiliarySmall side) (by decide)
  | true =>
    simp only [law, selected, if_true]
    apply LocalMenuRouting.ofThreeArmCuts factors (tripleArms layout side) (demand layout side)
      (EqualQuotas.asymmetricReport fixedPass fixedPass_small)
    refine EqualQuotas.asymmetric_cuts _ _ fixedPass fixedPass_small
      (QProb.equiv_trans (triple_product layout factors side) (wellRouted.triplePass side)) ?_ ?_ ?_
    · change (rowRate layout factors side (ratio layout)).LE _
      rw [ratio_eq]
      exact wellRouted.ratioBound side
    · change (rowRate layout factors side (result layout)).LE _
      rw [result_eq]
      exact wellRouted.resultSmall
    · change (rowRate layout factors side (auxiliary layout side)).LE _
      rw [auxiliary_eq]
      exact wellRouted.auxiliarySmall side

def allocation (factors : Fin count → FiniteProbRecord Bool) (wellRouted : RoutingConditions layout factors) :
    MenuAllocation (law layout) :=
  MenuAllocation.ofLocalRows factors (localRow layout factors wellRouted)

end Thesis.Causality.ResponseParityMeasurement.AdditionGate
