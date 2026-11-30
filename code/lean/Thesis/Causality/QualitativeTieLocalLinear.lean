import Thesis.Causality.QualitativeTieLocalMixture
import Thesis.Causality.TinyRationalExecution

namespace Thesis.Causality.QualitativeTies.LocalTies
open Probability Probability.SignedRatio Probability.Distros.RationalLinear BitStream

/-!
# Two rational coordinates suffice after row elimination

The following integer forms represent twice a mass. This clears the only
denominator introduced by a row pin. With `p` the root success rate and `m`
the observed child success rate, every remaining comparison is between
affine forms of `p,m`. The mixture of two row endpoints `a,b`, each in
`{0,1/2,1}`, has doubled form `2a + (2b - 2a)p`.
-/

private def integer (value : Int) : SignedRatio := ⟨value, 1, by decide⟩

private structure Form where
  p : Int
  m : Int
  constant : Int

private def Form.fixed (constant : Int) : Form := ⟨0, 0, constant⟩
private def Form.root : Form := ⟨2, 0, 0⟩
private def Form.child : Form := ⟨0, 2, 0⟩

private def Form.coefficients (form : Form) (index : Fin 2) : Int :=
  if index.val = 0 then form.p else form.m

private def Form.eval (form : Form) (values : Fin 2 → SignedRatio) : SignedRatio :=
  (dot 2 form.coefficients values).add (integer form.constant)

private theorem Form.eval_terms (form : Form) (values : Fin 2 → SignedRatio) :
    (form.eval values).Equiv ((scaleInt form.m (values 1)).add
      ((scaleInt form.p (values 0)).add (integer form.constant))) := by
  apply equiv_trans (add_congr (add_congr (equiv_refl _) (add_zero _)) (equiv_refl _))
  exact add_assoc _ _ _

private theorem Form.eval_fixed (constant : Int) (values : Fin 2 → SignedRatio) :
    ((Form.fixed constant).eval values).Equiv (integer constant) :=
  equiv_trans (Form.eval_terms _ _) (equiv_trans
    (add_congr (zero_scaleInt _) (add_congr (zero_scaleInt _) (equiv_refl _)))
    (equiv_trans (zero_add _) (zero_add _)))

private theorem Form.eval_root (values : Fin 2 → SignedRatio) :
    (Form.root.eval values).Equiv (scaleInt 2 (values 0)) :=
  equiv_trans (Form.eval_terms _ _) (equiv_trans
    (add_congr (zero_scaleInt _) (add_zero _)) (zero_add _))

private theorem Form.eval_child (values : Fin 2 → SignedRatio) :
    (Form.child.eval values).Equiv (scaleInt 2 (values 1)) :=
  equiv_trans (Form.eval_terms _ _) (equiv_trans
    (add_congr (equiv_refl _) (equiv_trans (add_zero _) (zero_scaleInt _))) (add_zero _))

private theorem neg_one_scale (value : SignedRatio) : (scaleInt (-1) value).Equiv value.neg :=
  equiv_trans (neg_scaleInt 1 value) (neg_congr (one_scaleInt _))

private theorem dot_sub (left right : Fin 2 → Int) (values : Fin 2 → SignedRatio) :
    (dot 2 (fun i => left i - right i) values).Equiv ((dot 2 left values).sub (dot 2 right values)) := by
  have coefficients : (fun i => left i - right i) = (fun i => left i + (-1) * right i) := by
    funext i
    simp [Int.sub_eq_add_neg]
  rw [coefficients]
  exact equiv_trans (dot_add_coefficients _ _ _ _) (add_congr (equiv_refl _)
    (equiv_trans (dot_scale_coefficients _ _ _ _) (neg_one_scale _)))

private theorem neg_difference (a b : SignedRatio) : (a.sub b).neg.Equiv (b.sub a) :=
  equiv_trans (neg_add _ _) (equiv_trans (add_congr (equiv_refl _) (neg_neg _)) (add_comm _ _))

private def Form.inequality (left right : Form) : Inequality 2 :=
  ⟨fun i => left.coefficients i - right.coefficients i, integer (right.constant - left.constant)⟩

private theorem Form.inequality_holds (left right : Form) (values : Fin 2 → SignedRatio) :
    (left.inequality right).Holds values ↔ (left.eval values).LE (right.eval values) := by
  change ((integer (right.constant - left.constant)).sub
    (dot 2 (fun i => left.coefficients i - right.coefficients i) values)).Nonnegative ↔ _
  symm
  apply nonnegative_congr
  refine equiv_trans (sub_add_sub _ _ _ _) (equiv_trans (add_comm _ _) ?_)
  apply add_congr
  · simp [integer, SignedRatio.Equiv, SignedRatio.sub, SignedRatio.add, SignedRatio.neg, Int.sub_eq_add_neg]
  · exact equiv_trans (equiv_symm (neg_difference _ _)) (neg_congr (equiv_symm (dot_sub _ _ _)))

private def Form.equalities (left right : Form) : List (Inequality 2) :=
  [left.inequality right, right.inequality left]

private theorem Form.equalities_holds (left right : Form) (values : Fin 2 → SignedRatio) :
    Satisfies (left.equalities right) values ↔ (left.eval values).Equiv (right.eval values) := by
  simp only [Satisfies, equalities, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Form.inequality_holds]
  exact ⟨fun h => equiv_of_le_of_le h.1 h.2, fun h =>
    ⟨(le_congr (equiv_refl _) h).mp (le_refl _), (le_congr h (equiv_refl _)).mp (le_refl _)⟩⟩

private def valuation (p m : UnitRate) (index : Fin 2) : SignedRatio :=
  (if index.val = 0 then p.val else m.val).toSignedRatio

private theorem signed_complement (rate : UnitRate) :
    (rate.mass false).toSignedRatio.Equiv (one.sub rate.val.toSignedRatio) := by
  have bounded : rate.val.num ≤ rate.val.den := by simpa [QProb.LE, QProb.one] using rate.property
  simp only [UnitRate.mass, opposite, QProb.toSignedRatio, SignedRatio.Equiv, SignedRatio.sub,
    SignedRatio.add, SignedRatio.neg, SignedRatio.one, Nat.one_mul, Int.natCast_one, Int.one_mul, Int.mul_one,
    Bool.false_eq_true, if_false]
  rw [Int.natCast_sub bounded]
  rfl

private theorem doubled_complement (rate : UnitRate) :
    ((scaleInt (-2) rate.val.toSignedRatio).add (integer 2)).Equiv
      (scaleInt 2 (rate.mass false).toSignedRatio) := by
  refine equiv_trans (add_comm _ _) (equiv_trans
    (add_congr (equiv_symm (mul_one (integer 2))) (neg_scaleInt 2 _)) ?_)
  exact equiv_trans (equiv_symm (scaleInt_sub 2 _ _)) (scaleInt_congr 2 (equiv_symm (signed_complement rate)))

private def Pin.doubled : Pin → Int
  | .zero => 0
  | .half => 1
  | .one => 2

private theorem Pin.doubled_eq (pin : Pin) :
    (scaleInt 2 pin.rate.val.toSignedRatio).Equiv (integer pin.doubled) := by
  cases pin <;> rfl

private def Form.endpoint (a b : Pin) : Form := ⟨b.doubled - a.doubled, 0, a.doubled⟩

private theorem scale_product (k : Int) (a b : SignedRatio) :
    (scaleInt k (a.mul b)).Equiv (a.mul (scaleInt k b)) := by
  simp only [scaleInt, SignedRatio.Equiv, SignedRatio.mul, Int.natCast_mul]
  ac_rfl

private theorem Form.eval_endpoint (a b : Pin) (p m : UnitRate) :
    ((Form.endpoint a b).eval (valuation p m)).Equiv
      (scaleInt 2 (mix p a.rate.val b.rate.val).toSignedRatio) := by
  let v := p.val.toSignedRatio
  let c := (p.mass false).toSignedRatio
  have leftProduct : (c.mul (integer a.doubled)).Equiv ((integer a.doubled).sub (scaleInt a.doubled v)) :=
    equiv_trans (mul_comm _ _) (equiv_trans (mul_congr (equiv_refl _) (signed_complement p))
      (equiv_trans (mul_sub _ _ _) (add_congr (mul_one _) (equiv_refl _))))
  have rightProduct : (v.mul (integer b.doubled)).Equiv (scaleInt b.doubled v) := mul_comm _ _
  have rhs : (scaleInt 2 (mix p a.rate.val b.rate.val).toSignedRatio).Equiv
      (((integer a.doubled).sub (scaleInt a.doubled v)).add (scaleInt b.doubled v)) := by
    simp only [mix, QProb.toSignedRatio_add, QProb.toSignedRatio_mul]
    refine equiv_trans (scaleInt_add _ _ _) (add_congr ?_ ?_)
    · exact equiv_trans (scale_product _ _ _) (equiv_trans (mul_congr (equiv_refl _) a.doubled_eq) leftProduct)
    · exact equiv_trans (scale_product _ _ _) (equiv_trans (mul_congr (equiv_refl _) b.doubled_eq) rightProduct)
  refine equiv_trans (Form.eval_terms _ _) (equiv_trans
    (add_congr (zero_scaleInt _) (equiv_refl _)) (equiv_trans (zero_add _) (equiv_trans ?_ (equiv_symm rhs))))
  have factors : b.doubled - a.doubled = b.doubled + -a.doubled := Int.sub_eq_add_neg
  change ((scaleInt (b.doubled - a.doubled) v).add (integer a.doubled)).Equiv _
  rw [factors]
  refine equiv_trans (add_congr (equiv_trans (scaleInt_add_factor _ _ _) (add_congr (equiv_refl _) (neg_scaleInt _ _)))
    (equiv_refl _)) ?_
  exact equiv_trans (add_comm _ _) (equiv_trans (add_congr (equiv_refl _) (add_comm _ _)) (equiv_symm (add_assoc _ _ _)))

private def Form.mass (position : Position) (positive : Bool) : Form :=
  match position, positive with
  | .root, true => .root
  | .root, false => ⟨-2, 0, 2⟩
  | .child, true => .child
  | .child, false => ⟨0, -2, 2⟩

private theorem Form.eval_mass (position : Position) (positive : Bool) (p m : UnitRate) :
    ((Form.mass position positive).eval (valuation p m)).Equiv
      (scaleInt 2 (((match position with | .root => p | .child => m).mass positive).toSignedRatio)) := by
  cases position <;> cases positive
  · exact equiv_trans (Form.eval_terms _ _) (equiv_trans
      (add_congr (zero_scaleInt _) (equiv_refl _)) (equiv_trans (zero_add _) (doubled_complement p)))
  · exact Form.eval_root _
  · exact equiv_trans (Form.eval_terms _ _) (equiv_trans
      (add_congr (equiv_refl _) (equiv_trans (add_congr (zero_scaleInt _) (equiv_refl _)) (zero_add _)))
      (doubled_complement m))
  · exact Form.eval_child _

private def nonRootMass (p m : UnitRate) (regime : Regime) (reading : Reading) : QProb :=
  match regime, reading.position with
  | .observe, .child => m.mass reading.value
  | .observe, .root | .set .child _, .root => p.mass reading.value
  | .set .child bit, .child => bitMass bit reading.value
  | .set .root _, _ => QProb.zero

private def nonRootForm (regime : Regime) (reading : Reading) : Form :=
  match regime, reading.position with
  | .observe, position => Form.mass position reading.value
  | .set .child _, .root => Form.mass .root reading.value
  | .set .child bit, .child => Form.fixed (if bit = reading.value then 2 else 0)
  | .set .root _, _ => Form.fixed 0

private theorem nonRootForm_correct (regime : Regime) (reading : Reading) (p m : UnitRate) :
    ((nonRootForm regime reading).eval (valuation p m)).Equiv
      (scaleInt 2 (nonRootMass p m regime reading).toSignedRatio) := by
  obtain ⟨position, value⟩ := reading
  cases regime with
  | observe => cases position <;> exact Form.eval_mass _ _ _ _
  | set target bit =>
    cases target with
    | root => exact equiv_trans (Form.eval_fixed _ _) (equiv_symm (scaleInt_zero _))
    | child =>
      cases position with
      | root => exact Form.eval_mass _ _ _ _
      | child =>
        cases bit <;> cases value <;> exact equiv_trans (Form.eval_fixed _ _) (equiv_refl _)

private theorem nonRootMass_agrees (recipe : Recipe) (m : UnitRate) (regime : Regime) (reading : Reading)
    (mixture : QProb.Equiv (mix recipe.root (recipe.row false).val (recipe.row true).val) m.val)
    (notRoot : ∀ bit, regime ≠ .set .root bit) :
    QProb.Equiv (nonRootMass recipe.root m regime reading) (recipe.read regime reading) := by
  obtain ⟨position, value⟩ := reading
  cases regime with
  | observe =>
    cases position with
    | root => exact QProb.equiv_refl _
    | child =>
      apply QProb.equiv_trans _ (QProb.equiv_symm (recipe.read_observed_child value))
      cases value
      · exact opposite_congr (QProb.equiv_symm mixture)
      · exact QProb.equiv_symm mixture
  | set target bit =>
    cases target with
    | root => exact False.elim (notRoot bit rfl)
    | child => cases position <;> exact QProb.equiv_refl _

private def Judgment.constraints (judgment : Judgment) : List (Inequality 2) :=
  (nonRootForm judgment.regime judgment.left).equalities (nonRootForm judgment.regime judgment.right)

private theorem Judgment.constraints_correct (judgment : Judgment) (p m : UnitRate) :
    Satisfies judgment.constraints (valuation p m) ↔
      QProb.Equiv (nonRootMass p m judgment.regime judgment.left) (nonRootMass p m judgment.regime judgment.right) := by
  rw [constraints, Form.equalities_holds]
  have left := nonRootForm_correct judgment.regime judgment.left p m
  have right := nonRootForm_correct judgment.regime judgment.right p m
  have twice (a b : QProb) : (scaleInt 2 a.toSignedRatio).Equiv (scaleInt 2 b.toSignedRatio) ↔ QProb.Equiv a b := by
    constructor
    · intro same
      apply QProb.equiv_of_le_of_le
      · exact (toSignedRatio_le_iff _ _).mp ((scaleInt_le_iff 2 (by decide) _ _).mp
          ((le_congr same (equiv_refl _)).mpr (le_refl _)))
      · exact (toSignedRatio_le_iff _ _).mp ((scaleInt_le_iff 2 (by decide) _ _).mp
          ((le_congr (equiv_symm same) (equiv_refl _)).mpr (le_refl _)))
    · intro same
      exact scaleInt_congr _ (QProb.toSignedRatio_congr same)
  exact ⟨fun same => (twice _ _).mp (equiv_trans (equiv_symm left) (equiv_trans same right)),
    fun same => equiv_trans left (equiv_trans ((twice _ _).mpr same) (equiv_symm right))⟩

private theorem doubled_le (left right : Form) (values : Fin 2 → SignedRatio) {a b : SignedRatio}
    (leftValue : (left.eval values).Equiv (scaleInt 2 a)) (rightValue : (right.eval values).Equiv (scaleInt 2 b)) :
    (left.inequality right).Holds values ↔ SignedRatio.LE a b :=
  (Form.inequality_holds _ _ _).trans ((le_congr leftValue rightValue).trans (scaleInt_le_iff 2 (by decide) _ _))

private def unitRows : List (Inequality 2) :=
  [(Form.fixed 0).inequality .root, Form.root.inequality (.fixed 2),
    (Form.fixed 0).inequality .child, Form.child.inequality (.fixed 2)]

private theorem satisfies_cons (row : Inequality 2) (rows : List (Inequality 2)) (values : Fin 2 → SignedRatio) :
    Satisfies (row :: rows) values ↔ row.Holds values ∧ Satisfies rows values := by
  simp only [Satisfies, List.mem_cons, forall_eq_or_imp]

private theorem satisfies_append (left right : List (Inequality 2)) (values : Fin 2 → SignedRatio) :
    Satisfies (left ++ right) values ↔ Satisfies left values ∧ Satisfies right values := by
  simp only [Satisfies, List.mem_append, or_imp, forall_and]

private theorem satisfies_nil (values : Fin 2 → SignedRatio) : Satisfies [] values := by
  simp [Satisfies]

private theorem unitRows_holds (values : Fin 2 → SignedRatio) :
    Satisfies unitRows values ↔
      SignedRatio.LE .zero (values 0) ∧ (values 0).LE .one ∧
      SignedRatio.LE .zero (values 1) ∧ (values 1).LE .one := by
  have zeroEq := equiv_trans (Form.eval_fixed 0 values) (equiv_symm (scaleInt_zero 2))
  have oneEq := equiv_trans (Form.eval_fixed 2 values) (equiv_symm (mul_one (integer 2)))
  simp only [unitRows, satisfies_cons, doubled_le _ _ _ zeroEq (Form.eval_root _),
    doubled_le _ _ _ (Form.eval_root _) oneEq, doubled_le _ _ _ zeroEq (Form.eval_child _),
    doubled_le _ _ _ (Form.eval_child _) oneEq, satisfies_nil, and_true]

private def ofUnit (value : SignedRatio) (lo : SignedRatio.LE .zero value) (hi : value.LE .one) : UnitRate := by
  have sign : 0 ≤ value.num := (nonnegative_congr (sub_zero value)).mp lo
  let asProb : QProb := ⟨value.num.toNat, value.den, value.den_pos⟩
  have same : asProb.toSignedRatio = value := by
    cases value
    simp only [QProb.toSignedRatio, asProb, Int.toNat_of_nonneg sign]
  exact ⟨asProb, (toSignedRatio_le_iff _ _).mp (show SignedRatio.LE asProb.toSignedRatio .one from same ▸ hi)⟩

private theorem ofUnit_exact (v : SignedRatio) (lo : SignedRatio.LE .zero v) (hi : v.LE .one) :
    (ofUnit v lo hi).val.toSignedRatio = v := by
  have sign : 0 ≤ v.num := (nonnegative_congr (sub_zero v)).mp lo
  cases v
  simp only [ofUnit, QProb.toSignedRatio, Int.toNat_of_nonneg sign]

private def projectedRows (judgments : List Judgment) (a b : Range) : List (Inequality 2) :=
  unitRows ++ (Form.endpoint a.lowerPin b.lowerPin).inequality .child ::
    Form.child.inequality (Form.endpoint a.upperPin b.upperPin) :: judgments.flatMap Judgment.constraints

private theorem projectedRows_holds (judgments : List Judgment) (a b : Range) (p m : UnitRate) :
    Satisfies (projectedRows judgments a b) (valuation p m) ↔
      QProb.LE (mix p a.lower.val b.lower.val) m.val ∧ QProb.LE m.val (mix p a.upper.val b.upper.val) ∧
      ∀ j ∈ judgments, QProb.Equiv (nonRootMass p m j.regime j.left) (nonRootMass p m j.regime j.right) := by
  have zeroLE (v : QProb) : SignedRatio.LE .zero v.toSignedRatio := (toSignedRatio_le_iff _ _).mpr (QProb.zero_le _)
  have units : Satisfies unitRows (valuation p m) := (unitRows_holds _).mpr
    ⟨zeroLE p.val, (toSignedRatio_le_iff _ _).mpr p.property, zeroLE m.val, (toSignedRatio_le_iff _ _).mpr m.property⟩
  have childValue : valuation p m 1 = m.val.toSignedRatio := rfl
  simp only [projectedRows, satisfies_append, units, true_and, satisfies_cons,
    doubled_le _ _ _ (Form.eval_endpoint _ _ p m) (Form.eval_child _),
    doubled_le _ _ _ (Form.eval_child _) (Form.eval_endpoint _ _ p m), childValue,
    toSignedRatio_le_iff, Range.lower, Range.upper]
  have flat : Satisfies (judgments.flatMap Judgment.constraints) (valuation p m) ↔
      ∀ j ∈ judgments, Satisfies j.constraints (valuation p m) := by
    constructor
    · intro satisfied j mem row member
      exact satisfied row (List.mem_flatMap.mpr ⟨j, mem, member⟩)
    · intro satisfied row member
      obtain ⟨j, mem, rowMem⟩ := List.mem_flatMap.mp member
      exact satisfied j mem row rowMem
  simp only [flat, Judgment.constraints_correct]

private theorem feasible_of_recipe {judgments : List Judgment} {first second : Range} (recipe : Recipe)
    (left : (rowDemand false judgments).range = some first) (right : (rowDemand true judgments).range = some second)
    (valid : ∀ j ∈ judgments, j.Holds recipe) :
    ∃ values, Satisfies (projectedRows judgments first second) values := by
  have fits (bit : Bool) (range : Range) (eq : (rowDemand bit judgments).range = some range) :
      range.Contains (recipe.row bit) := by
    have held := (rowDemand_holds_iff _ _ bit).mpr (fun j mem _ => valid j mem)
    obtain ⟨actual, found, contains⟩ := (RowDemand.range_correct _ _).mp held
    cases Option.some.inj (eq.symm.trans found)
    exact contains
  have fits0 := fits false first left
  have fits1 := fits true second right
  let m := mixRate recipe.root (recipe.row false) (recipe.row true)
  refine ⟨valuation recipe.root m, (projectedRows_holds _ _ _ _ _).mpr
    ⟨mix_mono _ fits0.1 fits1.1, mix_mono _ fits0.2 fits1.2, ?_⟩⟩
  intro j mem
  by_cases setting : ∃ bit, j.regime = .set .root bit
  · obtain ⟨bit, eq⟩ := setting
    simp [nonRootMass, eq, QProb.equiv_refl]
  · have notRoot (bit : Bool) : j.regime ≠ .set .root bit := fun same => setting ⟨bit, same⟩
    have mass (reading : Reading) := nonRootMass_agrees recipe m j.regime reading (QProb.equiv_refl _) notRoot
    exact QProb.equiv_trans (mass j.left) (QProb.equiv_trans (valid j mem) (QProb.equiv_symm (mass j.right)))

private def recipeOfFeasibleCounted {judgments : List Judgment} {first second : Range}
    (left : (rowDemand false judgments).range = some first) (right : (rowDemand true judgments).range = some second)
    (values : Fin 2 → SignedRatio) (valid : Satisfies (projectedRows judgments first second) values) :
    Counted {recipe : Recipe // ∀ judgment ∈ judgments, judgment.Holds recipe} := by
  have units := (unitRows_holds values).mp ((satisfies_append _ _ _).mp valid).1
  let p := ofUnit (values 0) units.1 units.2.1
  let m := ofUnit (values 1) units.2.2.1 units.2.2.2
  have same : valuation p m = values := by
    funext i
    have positions : i = 0 ∨ i = 1 := by
      have below := i.isLt
      by_cases first : i.val = 0
      · exact .inl (Fin.ext first)
      · exact .inr (Fin.ext (by change i.val = 1; omega))
    rcases positions with rfl | rfl
    · exact ofUnit_exact _ _ _
    · exact ofUnit_exact _ _ _
  have projected := (projectedRows_holds judgments first second p m).mp (same ▸ valid)
  let rebuilt := fillMixtureCounted p m first second projected.1 projected.2.1
  let filled := rebuilt.value
  let recipe : Recipe := ⟨p, fun bit => if bit then filled.highRow else filled.lowRow⟩
  have row0 := (rowDemand_holds_iff judgments recipe false).mp
    ((RowDemand.range_correct _ _).mpr ⟨first, left, filled.lowValid⟩)
  have row1 := (rowDemand_holds_iff judgments recipe true).mp
    ((RowDemand.range_correct _ _).mpr ⟨second, right, filled.highValid⟩)
  refine ⟨⟨recipe, fun j mem => ?_⟩, rebuilt.visits + 25⟩
  by_cases setting : ∃ bit, j.regime = .set .root bit
  · obtain ⟨bit, eq⟩ := setting
    cases bit
    · exact row0 j mem eq
    · exact row1 j mem eq
  · have notRoot (bit : Bool) : j.regime ≠ .set .root bit := fun eq => setting ⟨bit, eq⟩
    have mass (reading : Reading) := nonRootMass_agrees recipe m j.regime reading filled.recovers notRoot
    exact QProb.equiv_trans (QProb.equiv_symm (mass j.left))
      (QProb.equiv_trans (projected.2.2 j mem) (mass j.right))

/-- Both results carry a kernel-checked justification. A positive result
has a computable rational recipe, prior to expanding any tickets. -/
inductive ComponentResult (judgments : List Judgment) where
  | feasible (recipe : Recipe) (valid : ∀ judgment ∈ judgments, judgment.Holds recipe)
  | infeasible (refutes : ∀ recipe : Recipe, ¬ ∀ judgment ∈ judgments, judgment.Holds recipe)

private def rowDemandRun (row : Bool) : List Judgment → Counted RowDemand
  | [] => ⟨.free, 1⟩
  | judgment :: rest =>
    let tail := rowDemandRun row rest
    ⟨(judgment.rowDemand row).merge tail.value, tail.visits + 20⟩

private theorem rowDemandRun_value (row : Bool) (judgments : List Judgment) :
    (rowDemandRun row judgments).value = rowDemand row judgments := by
  induction judgments with
  | nil => rfl
  | cons head tail ih => simp only [rowDemandRun, rowDemand, ih]

private def projectedRowsRun (judgments : List Judgment) (a b : Range) : Counted (List (Inequality 2)) :=
  let constraints := Counted.flatMap (fun judgment => ⟨judgment.constraints, 100⟩) judgments
  ⟨unitRows ++ (Form.endpoint a.lowerPin b.lowerPin).inequality .child ::
    Form.child.inequality (Form.endpoint a.upperPin b.upperPin) :: constraints.value,
    constraints.visits + 120⟩

private theorem projectedRowsRun_value (judgments : List Judgment) (a b : Range) :
    (projectedRowsRun judgments a b).value = projectedRows judgments a b := by
  simp only [projectedRowsRun, projectedRows, Counted.flatMap_value]

/-- The measured implementation is the component solver. It scans the two
intervention rows, emits the small exact projection, follows both
elimination levels, and reconstructs the chosen parent-row rates. -/
def solveComponentCounted (judgments : List Judgment) : Counted (ComponentResult judgments) := by
  have excluded (bit : Bool) (empty : (rowDemand bit judgments).range = none) :
      ∀ recipe : Recipe, ¬ ∀ j ∈ judgments, j.Holds recipe := by
    intro recipe satisfied
    have held := (rowDemand_holds_iff _ _ bit).mpr (fun j mem _ => satisfied j mem)
    obtain ⟨range, found, _⟩ := (RowDemand.range_correct _ _).mp held
    rw [empty] at found
    cases found
  let demandFalse := rowDemandRun false judgments
  let demandTrue := rowDemandRun true judgments
  have falseSame : demandFalse.value = rowDemand false judgments := rowDemandRun_value false judgments
  have trueSame : demandTrue.value = rowDemand true judgments := rowDemandRun_value true judgments
  let scans := demandFalse.visits + demandTrue.visits + 12
  match firstEq : demandFalse.value.range, secondEq : demandTrue.value.range with
  | none, _ => exact ⟨.infeasible (excluded false (falseSame ▸ firstEq)), scans⟩
  | _, none => exact ⟨.infeasible (excluded true (trueSame ▸ secondEq)), scans⟩
  | some first, some second =>
    have firstRange : (rowDemand false judgments).range = some first := falseSame ▸ firstEq
    have secondRange : (rowDemand true judgments).range = some second := trueSame ▸ secondEq
    let emitted := projectedRowsRun judgments first second
    let solved := solveCounted twoCoordinateExecution 2 emitted.value
    let checked : SolveResult 2 (projectedRows judgments first second) :=
      (projectedRowsRun_value judgments first second) ▸ solved.value
    match checked with
    | .feasible values valid =>
      let lifted := recipeOfFeasibleCounted firstRange secondRange values valid
      exact ⟨.feasible lifted.value.val lifted.value.property,
        scans + emitted.visits + solved.visits + lifted.visits + 3⟩
    | .infeasible certificate =>
      exact ⟨.infeasible (fun recipe valid =>
        certificate.not_exists (feasible_of_recipe recipe firstRange secondRange valid)),
        scans + emitted.visits + solved.visits + 3⟩

def solveComponent (judgments : List Judgment) : ComponentResult judgments :=
  (solveComponentCounted judgments).value

theorem solveComponentCounted_value (judgments : List Judgment) :
    (solveComponentCounted judgments).value = solveComponent judgments := rfl

end Thesis.Causality.QualitativeTies.LocalTies
