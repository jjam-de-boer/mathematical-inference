import Thesis.Examples.TwoSwitchConditionalEntropy
import Thesis.Probability.Distros.IndependentConditionalEntropyUpper
import Thesis.Probability.FiniteLinearResponse

/-!
# Specialize the upper solver to the unattained two-switch supremum

The two switches are unrestricted rational bits. A third independent
bit has exact mean one quarter. This is the same family as the
two-switch example, now presented to the generic solver as an exact
independent moment problem. The equivalence below works in both
directions, so a solver witness cannot come from an enlarged family.

The proof exercises the actual solver at arbitrary tolerance and
uses the sequence whose evidence tends to zero. A fine numerical
enumeration for this instance would involve a large number of bins.
A separate small executable check exercises rational chart search.
-/

namespace Thesis.Examples.TwoSwitchConditionalEntropy

open Probability Probability.FiniteProbRecord Probability.FiniteProduct Probability.Distros

private abbrev Values := fun _ : Fin 3 => Bool

private abbrev Draw := (Bool × Bool) × Bool

private def decode (unit : Assignment 3 Values) : Draw := ((unit 0, unit 1), unit 2)

private def productEvidence : Event (Assignment 3 Values) := evidence ∘ decode

private def productReadout : Assignment 3 Values → Outcome := outcome ∘ decode

private def quarter : QProb := ⟨1, 4, by decide⟩

private def coinMoment : MomentInterval Bool := MomentInterval.exact (fun b => if b then 1 else 0) quarter.toSignedRatio

private def switchProblem : PartialMomentProblem Bool := ⟨[false, true], false, by decide, by decide, []⟩

private def coinProblem : PartialMomentProblem Bool := ⟨[false, true], false, by decide, by decide, [coinMoment]⟩

private def factorProblem (i : Fin 3) : PartialMomentProblem Bool :=
  if i.val = 2 then coinProblem else switchProblem

private def problem : IndependentMomentProblem Values where
  localProblem := factorProblem
  exactMoments := by
    intro i row listed
    unfold factorProblem at listed
    split at listed
    · have only := List.mem_singleton.mp listed
      subst row
      exact SignedRatio.equiv_refl _
    · exact (List.not_mem_nil listed).elim
  alphabet := fun _ => [false, true]
  complete := fun _ b => by cases b <;> simp
  decEq := fun _ => inferInstance

private def switchLaw (u : Switch) : FiniteProbRecord Bool := (bernoulliDistro u.on u.off u.positive).record

private def coinLaw : FiniteProbRecord Bool := (bernoulliDistro 1 3 (by decide)).record

private def factors (u v : Switch) : IndependentMomentProblem.Factors Values :=
  fun i => Fin.cases (switchLaw u) (Fin.cases (switchLaw v) (fun _ => coinLaw)) i

private theorem mean_coin (law : FiniteProbRecord Bool) :
    SignedRatio.Equiv (coinMoment.mean ⟨law⟩) (law.probVal id).toSignedRatio := by
  let distro : Distro Bool := ⟨law⟩
  refine SignedRatio.equiv_trans (distro.rationalExpectation_congr _ _ ?_)
    (distro.rationalExpectation_indicator id)
  intro bit
  cases bit <;> exact SignedRatio.equiv_refl _

private theorem coinFit : coinMoment.LawHolds ⟨coinLaw⟩ := by
  have observed : QProb.Equiv (coinLaw.probVal id) quarter := by decide
  have same := SignedRatio.equiv_trans (mean_coin coinLaw) (QProb.toSignedRatio_congr observed)
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) same).mpr (SignedRatio.le_refl _),
    (SignedRatio.le_congr same (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _)⟩

private theorem factors_fit (u v : Switch) : problem.Fits (factors u v) := by
  intro i
  constructor
  · intro atom _ _
    by_cases atCoin : i.val = 2 <;> cases atom.1 <;>
      simp [problem, factorProblem, atCoin, switchProblem, coinProblem]
  · intro row present
    change row ∈ (factorProblem i).intervals at present
    unfold factorProblem at present
    split at present
    · rename_i last
      have atCoin : i = (2 : Fin 3) := Fin.ext last
      have only := List.mem_singleton.mp present
      rw [atCoin, only]
      exact coinFit
    · exact False.elim (List.not_mem_nil present)

private theorem bool_probVal_same (first second : FiniteProbRecord Bool)
    (same : QProb.Equiv (first.probVal id) (second.probVal id)) :
    (⟨first⟩ : Distro Bool).SameLaw ⟨second⟩ := by
  apply Distro.sameLaw_of_pmf
  have yes : singletonEvent true = (id : Event Bool) := by funext b; cases b <;> rfl
  have all : (fun b : Bool => singletonEvent true b || singletonEvent false b) = topEvent := by
    funext b
    cases b <;> rfl
  have separated : disjoint (singletonEvent true) (singletonEvent false) := by
    intro b trueCase falseCase
    cases b
    · exact Bool.noConfusion trueCase
    · exact Bool.noConfusion falseCase
  have totals (law : FiniteProbRecord Bool) :
      QProb.Equiv (QProb.add (law.probVal (singletonEvent true)) (law.probVal (singletonEvent false))) QProb.one := by
    have parts := law.probVal_union_disjoint (singletonEvent true) (singletonEvent false) separated
    change QProb.Equiv (law.probVal (fun b => singletonEvent true b || singletonEvent false b)) _ at parts
    rw [all] at parts
    exact QProb.equiv_trans (QProb.equiv_symm parts) law.normalization
  intro b
  cases b
  · change QProb.Equiv (first.probVal (singletonEvent false)) (second.probVal (singletonEvent false))
    apply QProb.add_cancel_left (common := first.probVal (singletonEvent true))
    refine QProb.equiv_trans (totals first) (QProb.equiv_trans (QProb.equiv_symm (totals second)) ?_)
    rw [yes]
    exact QProb.add_congr (QProb.equiv_symm same) (QProb.equiv_refl _)
  · change QProb.Equiv (first.probVal (singletonEvent true)) (second.probVal (singletonEvent true))
    rw [yes]
    exact same

private def switchOfLaw (law : FiniteProbRecord Bool) : Switch :=
  Switch.ofProbability (law.probVal id) (by
    have bound := (⟨law⟩ : Distro Bool).probVal_bounds id
    simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using bound.2)

private theorem switchOfLaw_same (law : FiniteProbRecord Bool) :
    (⟨law⟩ : Distro Bool).SameLaw ⟨switchLaw (switchOfLaw law)⟩ := by
  apply bool_probVal_same
  let u := switchOfLaw law
  have mass : QProb.Equiv ((switchLaw u).probVal id) u.activation := by
    have yes : singletonEvent true = (id : Event Bool) := by funext b; cases b <;> rfl
    rw [← yes]
    exact bernoulli_pmf_true u.on u.off u.positive
  have activation : u.activation = law.probVal id := Switch.ofProbability_activation _ _
  rw [activation] at mass
  exact QProb.equiv_symm mass

private theorem coin_of_fit (laws : IndependentMomentProblem.Factors Values) (fit : problem.Fits laws) :
    (⟨laws 2⟩ : Distro Bool).SameLaw ⟨coinLaw⟩ := by
  apply bool_probVal_same
  have holds : coinMoment.LawHolds ⟨laws 2⟩ :=
    (fit 2).2 coinMoment (show coinMoment ∈ [coinMoment] from List.mem_cons_self)
  have exactMean : SignedRatio.Equiv (coinMoment.mean ⟨laws 2⟩) quarter.toSignedRatio :=
    SignedRatio.equiv_of_le_of_le holds.2 holds.1
  have same := SignedRatio.equiv_trans (SignedRatio.equiv_symm (mean_coin (laws 2))) exactMean
  have quarterMass : QProb.Equiv (coinLaw.probVal id) quarter := by decide
  exact QProb.equiv_trans ((QProb.toSignedRatio_equiv_iff _ _).mp same) (QProb.equiv_symm quarterMass)

private theorem fitted_same (laws : IndependentMomentProblem.Factors Values) (fit : problem.Fits laws) :
    (⟨record 3 Values laws⟩ : Distro _).SameLaw
      ⟨record 3 Values (factors (switchOfLaw (laws 0)) (switchOfLaw (laws 1)))⟩ := by
  let standard := factors (switchOfLaw (laws 0)) (switchOfLaw (laws 1))
  intro event
  apply probVal_extensional_of_rectangles (record 3 Values laws) (record 3 Values standard)
    problem.alphabet problem.complete problem.decEq ?_ event
  intro queries
  refine QProb.equiv_trans (record_rectangular_probVal 3 Values laws queries) ?_
  refine QProb.equiv_trans (qProduct_congr 3 (fun i => ?_))
    (QProb.equiv_symm (record_rectangular_probVal 3 Values standard queries))
  refine Fin.cases ?_ (Fin.cases ?_ (fun last => ?_)) i <;> clear i
  · exact switchOfLaw_same (laws 0) (queries 0)
  · exact switchOfLaw_same (laws 1) (queries 1)
  · have lastZero : last = 0 := Fin.fin_one_eq_zero last
    subst last
    exact coin_of_fit laws fit (queries 2)

private theorem decoded_same (u v : Switch) :
    (⟨(record 3 Values (factors u v)).map decode⟩ : Distro Draw).SameLaw ⟨source u v⟩ := by
  apply Distro.sameLaw_of_pmf
  rintro ⟨⟨a, b⟩, c⟩
  let ea := singletonEvent a
  let eb := singletonEvent b
  let ec := singletonEvent c
  let events : (i : Fin 3) → Event (Values i) :=
    fun i => Fin.cases ea (Fin.cases eb (fun _ : Fin 1 => ec)) i
  have leaf : (fun unit => singletonEvent ((a, b), c) (decode unit)) = rectangularEvent 3 Values events := by
    funext unit
    change singletonEvent ((a, b), c) ((unit 0, unit 1), unit 2) =
      (ec (unit 2) && (eb (unit 1) && (ea (unit 0) && true)))
    simp only [ea, eb, ec, singletonEvent, Prod.mk.injEq, Bool.decide_and, Bool.and_true]
    ac_rfl
  have pair : singletonEvent ((a, b), c) = (fun draw : Draw => (ea draw.1.1 && eb draw.1.2) && ec draw.2) := by
    funext draw
    rcases draw with ⟨⟨x, y⟩, z⟩
    simp only [ea, eb, ec, singletonEvent, Prod.mk.injEq, Bool.decide_and, Bool.and_assoc]
  refine QProb.equiv_trans ((record 3 Values (factors u v)).map_probVal decode _) ?_
  rw [leaf]
  refine QProb.equiv_trans (record_rectangular_probVal 3 Values (factors u v) events) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (show QProb.Equiv ((source u v).probVal (singletonEvent ((a, b), c)))
    (QProb.mul (QProb.mul ((switchLaw u).probVal ea) ((switchLaw v).probVal eb)) (coinLaw.probVal ec)) from by
      rw [pair]
      exact QProb.equiv_trans (((switchLaw u).product (switchLaw v)).product_probVal coinLaw
        (fun pair => ea pair.1 && eb pair.2) ec)
        (QProb.mul_congr ((switchLaw u).product_probVal (switchLaw v) ea eb) (QProb.equiv_refl _))))
  change QProb.Equiv (QProb.mul (coinLaw.probVal ec)
    (QProb.mul ((switchLaw v).probVal eb) (QProb.mul ((switchLaw u).probVal ea) QProb.one))) _
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _))) ?_
  simp only [QProb.Equiv, QProb.mul]
  ac_rfl

private theorem conditional_entropy_decoded (u v : Switch)
    (point : IndependentMomentProblem.SupportedFactors (Value := Values) productEvidence)
    (same : (⟨record 3 Values point.val⟩ : Distro _).SameLaw ⟨record 3 Values (factors u v)⟩) :
    ∃ support : (source u v).EventPositive evidence,
      ExactLog.Equiv (point.readoutEntropy productEvidence productReadout grid grid_complete)
        (entropy (conditional u v support)) := by
  let joint := record 3 Values point.val
  have laws (event : Event Draw) :
      QProb.Equiv (joint.probVal (fun unit => event (decode unit))) ((source u v).probVal event) := by
    refine QProb.equiv_trans (same _) ?_
    exact QProb.equiv_trans (QProb.equiv_symm ((record 3 Values (factors u v)).map_probVal decode _)) (decoded_same u v event)
  have positive : (source u v).EventPositive evidence := (QProb.equiv_num_pos_iff (laws evidence)).mp point.property
  refine ⟨positive, ?_⟩
  apply Distro.entropy_sameLaw _ grid (fun atom _ _ => grid_complete atom.1) (fun atom _ _ => grid_complete atom.1)
  intro query
  have left := (joint.conditionOn productEvidence point.property).map_probVal productReadout query
  have right := ((source u v).conditionOn evidence positive).map_probVal outcome query
  refine QProb.equiv_trans left (QProb.equiv_trans (joint.conditionOn_probVal productEvidence _ point.property) ?_)
  refine QProb.equiv_trans (QProb.div_congr (laws (fun draw => evidence draw && query (outcome draw)))
    (laws evidence) point.property positive) ?_
  exact QProb.equiv_symm (QProb.equiv_trans right ((source u v).conditionOn_probVal evidence _ positive))

private def pointOfSwitches (u v : Switch) (positive : (source u v).EventPositive evidence) :
    IndependentMomentProblem.SupportedFactors (Value := Values) productEvidence :=
  ⟨factors u v, (QProb.equiv_num_pos_iff (QProb.equiv_trans
    (QProb.equiv_symm ((record 3 Values (factors u v)).map_probVal decode evidence)) (decoded_same u v evidence))).mpr positive⟩

private theorem pointOfSwitches_entropy (u v : Switch) (positive : (source u v).EventPositive evidence) :
    ExactLog.Equiv ((pointOfSwitches u v positive).readoutEntropy productEvidence productReadout grid grid_complete)
      (entropy (conditional u v positive)) := by
  obtain ⟨_, same⟩ := conditional_entropy_decoded u v (pointOfSwitches u v positive) (fun _ => QProb.equiv_refl _)
  exact same

private theorem fitted_below_reference (point : IndependentMomentProblem.SupportedFactors (Value := Values) productEvidence)
    (fit : problem.Fits point.val) :
    ¬ ExactLog.LE (entropy reference) (point.readoutEntropy productEvidence productReadout grid grid_complete) := by
  let u := switchOfLaw (point.val 0)
  let v := switchOfLaw (point.val 1)
  obtain ⟨positive, same⟩ := conditional_entropy_decoded u v point (fitted_same point.val fit)
  intro reached
  exact (conditional_entropy_strict u v positive).2 ((ExactLog.le_congr (ExactLog.equiv_refl _) same).mp reached)

private theorem solver_reference {tolerance : QProb}
    (sharp : problem.SharpConditionalEntropyUpper productEvidence productReadout grid grid_complete tolerance) :
    ExactLog.LE (entropy reference) (ExactLog.ofSignedRatio sharp.upper) := by
  apply supremum_le
  intro u v positive
  have bound := sharp.upper_bound (pointOfSwitches u v positive) (factors_fit u v)
  exact (ExactLog.le_congr (pointOfSwitches_entropy u v positive) (ExactLog.equiv_refl _)).mp bound

/-- The actual return value is bounded. Its rational upper endpoint
bounds the true unattained supremum, and its supported rational witness
is within the requested tolerance. The known zero-evidence limit path
consists entirely of admitted supported inputs. -/
theorem sharp_upper_solver (tolerance : QProb) (positive : 0 < tolerance.num) :
    match problem.solveConditionalEntropyUpper productEvidence productReadout grid grid_complete tolerance positive with
    | .unsupported _ => False
    | .bounded sharp =>
      ¬ ExactLog.LE (entropy reference) (sharp.witness.readoutEntropy productEvidence productReadout grid grid_complete) ∧
      ExactLog.LE (entropy reference) (ExactLog.ofSignedRatio sharp.upper) ∧
      ExactLog.LE (entropy reference)
        (ExactLog.add (sharp.witness.readoutEntropy productEvidence productReadout grid grid_complete)
          (ExactLog.ofSignedRatio tolerance.toSignedRatio)) := by
  cases result : problem.solveConditionalEntropyUpper productEvidence productReadout grid grid_complete tolerance positive with
  | unsupported excluded =>
    exact excluded (pointOfSwitches (stepSwitch 0) (stepSwitch 0) (step_supported 0)) (factors_fit _ _)
  | bounded sharp =>
    have top := solver_reference sharp
    refine ⟨fitted_below_reference sharp.witness sharp.fits, top, ExactLog.le_trans top ?_⟩
    have spent := (SignedRatio.sub_le_iff_le_add _ _ _).mp sharp.width
    have ordered := (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.add_comm _ _)).mp spent
    have close := (ExactLog.ofSignedRatio_le_iff _ _).mpr ((SignedRatio.le_iff_cross _ _).mp ordered)
    exact ExactLog.le_trans close (ExactLog.le_trans
      ((ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.ofSignedRatio_add _ _)).mpr (ExactLog.le_refl _))
      (ExactLog.add_le_add sharp.lower_bound (ExactLog.le_refl _)))

theorem solver_admits_small_evidence (tolerance : PositiveRatio) (m : Nat) (later : 2 * tolerance.den ≤ m) :
    ∃ point : IndependentMomentProblem.SupportedFactors (Value := Values) productEvidence,
      problem.Fits point.val ∧ QProb.LE ((record 3 Values point.val).probVal productEvidence) tolerance.toQProb := by
  refine ⟨pointOfSwitches (stepSwitch m) (stepSwitch m) (step_supported m), factors_fit _ _, ?_⟩
  have compared := QProb.equiv_trans (QProb.equiv_symm ((record 3 Values (factors (stepSwitch m) (stepSwitch m))).map_probVal decode evidence))
    (decoded_same (stepSwitch m) (stepSwitch m) evidence)
  exact QProb.le_congr (QProb.equiv_symm compared) (QProb.equiv_refl _) (step_evidence_small tolerance m later)

end Thesis.Examples.TwoSwitchConditionalEntropy
