import Thesis.CausalTransport.HiddenDAGCollapse
import Thesis.Causality.LatentRootGrouping
import Thesis.Probability.FiniteProductSplicing
import Thesis.Causality.ResponseParityMeasurement

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

/-!
# Read response parity under one native hard intervention

Each output has one directed parent, its own input proxy. Forcing the
proxies to different values gives the two relevant potential responses
in the same full-DAG execution. If synchronized settings reproduce
equal copies on positive support, the split setting measures the
parity of one response. Hidden topology is unrestricted in this lemma.
-/

structure CopiedInputs (S : ObservedSignature) where
  leftInput : Fin S.count
  rightInput : Fin S.count
  leftOutput : Fin S.count
  rightOutput : Fin S.count
  inputsDistinct : leftInput ≠ rightInput
  leftOutputAway : leftOutput ≠ leftInput ∧ leftOutput ≠ rightInput
  rightOutputAway : rightOutput ≠ leftInput ∧ rightOutput ≠ rightInput
  leftParent : ∀ i, S.directed i leftOutput = true → i = leftInput
  rightParent : ∀ i, S.directed i rightOutput = true → i = rightInput
  leftValue : Bool → S.Value leftInput
  rightValue : Bool → S.Value rightInput
  leftRead : S.Value leftOutput → Bool
  rightRead : S.Value rightOutput → Bool

namespace CopiedInputs

variable {S : ObservedSignature} (pair : CopiedInputs S)

def setting (left right : Bool) : HardIntervention S :=
  ((HardIntervention.empty S).set pair.leftInput (pair.leftValue left)).set
    pair.rightInput (pair.rightValue right)

private theorem setting_left (left right : Bool) :
    (pair.setting left right).value pair.leftInput = some (pair.leftValue left) :=
  (HardIntervention.set_away_from_target _ _ _ _ pair.inputsDistinct).trans
    (HardIntervention.set_at_target _ _ _)

private theorem setting_right (left right : Bool) :
    (pair.setting left right).value pair.rightInput = some (pair.rightValue right) :=
  HardIntervention.set_at_target _ _ _

private theorem setting_away (left right : Bool) {output : Fin S.count}
    (away : output ≠ pair.leftInput ∧ output ≠ pair.rightInput) :
    (pair.setting left right).value output = none :=
  (HardIntervention.set_away_from_target _ _ _ _ away.2).trans
    (HardIntervention.set_away_from_target _ _ _ _ away.1)

def readParity (demand : Bool) : Event S.Assignment :=
  fun observed => Bool.xor (pair.leftRead (observed pair.leftOutput)) (pair.rightRead (observed pair.rightOutput)) == demand

/-- The synchronized rows define the two potential responses of the
left copy on the same latent unit. -/
def leftResponse (model : FiniteLatentSCM S) (unit : model.latent.Assignment) (input : Bool) : Bool :=
  pair.leftRead (model.evalUnder (pair.setting input input).value unit pair.leftOutput)

private def rightResponse (model : FiniteLatentSCM S) (unit : model.latent.Assignment) (input : Bool) : Bool :=
  pair.rightRead (model.evalUnder (pair.setting input input).value unit pair.rightOutput)

/-- The structural part of the copied-input argument. The premise states
the equal-copy test in the synchronized experiments. For a graph with
independent supported factual settings, these zero-mass premises can be
obtained by restricting the corresponding observational tests. -/
theorem splitSetting_eq_parity (model : FiniteLatentSCM S)
    (equalRows : ∀ input,
      (model.interventionalValue (pair.setting input input).value (pair.readParity true)).num = 0)
    (demand : Bool) :
    (model.interventionalValue (pair.setting false true).value (pair.readParity demand)).Equiv
      (model.prior.probVal (fun unit => passes demand (pair.leftResponse model unit))) := by
  have left (unit : model.latent.Assignment) :
      model.evalUnder (pair.setting false true).value unit pair.leftOutput =
        model.evalUnder (pair.setting false false).value unit pair.leftOutput := by
    apply model.evalUnder_eq_of_same_forced_parents _ _ unit _
      (pair.setting_away _ _ pair.leftOutputAway) (pair.setting_away _ _ pair.leftOutputAway)
    · intro node parent
      rw [pair.leftParent node parent, pair.setting_left]
      rfl
    · intro node parent
      rw [pair.leftParent node parent, pair.setting_left, pair.setting_left]
  have right (unit : model.latent.Assignment) :
      model.evalUnder (pair.setting false true).value unit pair.rightOutput =
        model.evalUnder (pair.setting true true).value unit pair.rightOutput := by
    apply model.evalUnder_eq_of_same_forced_parents _ _ unit _
      (pair.setting_away _ _ pair.rightOutputAway) (pair.setting_away _ _ pair.rightOutputAway)
    · intro node parent
      rw [pair.rightParent node parent, pair.setting_right]
      rfl
    · intro node parent
      rw [pair.rightParent node parent, pair.setting_right, pair.setting_right]
  have copies (input : Bool) :
      (model.prior.probVal (fun unit => !(pair.leftResponse model unit input == pair.rightResponse model unit input))).num = 0 := by
    have native := model.interventionalValue_eq (pair.setting input input).value (pair.readParity true)
    have same := model.prior.probVal_congr
      (fun unit => pair.readParity true (model.evalUnder (pair.setting input input).value unit))
      (fun unit => !(pair.leftResponse model unit input == pair.rightResponse model unit input))
      (fun unit => by
        have boolean (a b : Bool) : (Bool.xor a b == true) = !(a == b) := by
          cases a <;> cases b <;> rfl
        exact boolean (pair.leftResponse model unit input) (pair.rightResponse model unit input))
    exact (QProb.equiv_num_zero_iff (QProb.equiv_trans native same)).mp (equalRows input)
  refine QProb.equiv_trans (model.interventionalValue_eq _ _) ?_
  refine QProb.equiv_trans (model.prior.probVal_congr _ _ (fun unit => ?_))
    (copiedInput_eq_parity model.prior (pair.leftResponse model) (pair.rightResponse model) copies demand)
  unfold readParity leftResponse rightResponse
  rw [left unit, right unit]

/-- The same identity for the actual native model and its full hidden
topology. Its response is read in the latent collapse, which preserves
the unit evaluator and every hard-intervention law. -/
theorem nativeSplitSetting_eq_parity {projection : FiniteLatentProjection S}
    (model : FiniteHiddenDAGSCM S projection)
    (equalRows : ∀ input, (model.interventionalValue (pair.setting input input) (pair.readParity true)).num = 0)
    (demand : Bool) :
    (model.interventionalValue (pair.setting false true) (pair.readParity demand)).Equiv
      (model.toLatentRootSCM.prior.probVal (fun unit => passes demand (pair.leftResponse model.toLatentRootSCM unit))) := by
  have zero (input : Bool) :
      (model.toLatentRootSCM.interventionalValue (pair.setting input input).value (pair.readParity true)).num = 0 := by
    rw [model.toLatentRootSCM_interventionalValue]
    exact equalRows input
  have result := pair.splitSetting_eq_parity model.toLatentRootSCM zero demand
  rw [model.toLatentRootSCM_interventionalValue] at result
  exact result

/-- The observed setting driver is insulated from both responses.
The two input proxies need only be copies on the factual support. -/
structure Driver (graph : ObservedGraph S) where
  node : Fin S.count
  read : S.Value node → Bool
  root : ∀ parent, S.directed parent node = false
  leftAway : node ≠ pair.leftOutput
  rightAway : node ≠ pair.rightOutput
  leftSeparate : graph.bidirected node pair.leftOutput = false
  rightSeparate : graph.bidirected node pair.rightOutput = false

variable {graph : ObservedGraph S}

def Driver.violation (driver : pair.Driver graph) (observed : S.Assignment) : Bool :=
  let setting := driver.read (observed driver.node)
  (!(observed pair.leftInput == pair.leftValue setting)) ||
    (!(observed pair.rightInput == pair.rightValue setting)) ||
      pair.readParity true observed

/-- Factual violations provide the synchronized-row premises of the
native split theorem. Positive mass at both driver readings and the
absence of confounding with the outputs make every row test informative. -/
theorem nativeSplitSetting_eq_parity_of_observed {projection : FiniteLatentProjection S}
    (native : FiniteHiddenDAGSCM S projection)
    (projected : ∀ first second, projection.observedGraph.bidirected first second = graph.bidirected first second)
    (driver : pair.Driver graph)
    (zero : (native.observationalValue (Driver.violation pair driver)).num = 0)
    (positive : ∀ input, 0 <
      (native.observationalValue (fun observed => driver.read (observed driver.node) == input)).num)
    (demand : Bool) :
    (native.interventionalValue (pair.setting false true) (pair.readParity demand)).Equiv
      (native.toLatentRootSCM.prior.probVal
        (fun unit => passes demand (pair.leftResponse native.toLatentRootSCM unit))) := by
  let model := native.toLatentRootSCM
  let setting := fun unit => driver.read (model.eval unit driver.node)
  let rejects := fun unit input => pair.readParity true (model.evalUnder (pair.setting input input).value unit)
  let selected := fun source => model.latent.incident source driver.node
  have settingLocal (left right : model.latent.Assignment) :
      setting (FiniteProduct.splice selected left right) = setting left := by
    apply congrArg driver.read
    apply model.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
    · intro parent edge
      rw [driver.root parent] at edge
      cases edge
    · intro source present
      simp only [FiniteProduct.splice, selected, present, if_true]
  have noShare (source : Fin model.latent.count) (child : Fin S.count)
      (away : driver.node ≠ child) (separate : graph.bidirected driver.node child = false)
      (incident : model.latent.incident source child = true) : selected source = false := by
    cases found : selected source
    · rfl
    · have agrees (first second : Fin S.count) :
          model.latent.projectedBidirected first second = graph.bidirected first second :=
        (native.toLatentRootSCM_projectedGraph first second).trans (projected first second)
      have clique := model.rootChildMask_isClique graph agrees source driver.node child found incident away
      rw [separate] at clique
      cases clique
  have rowsLocal (left right : model.latent.Assignment) :
      rejects (FiniteProduct.splice selected left right) = rejects right := by
    funext input
    have correct (child : Fin S.count) (proxy : Fin S.count) (value : S.Value proxy)
        (away : child ≠ pair.leftInput ∧ child ≠ pair.rightInput)
        (driverAway : driver.node ≠ child) (separate : graph.bidirected driver.node child = false)
        (onlyParent : ∀ parent, S.directed parent child = true → parent = proxy)
        (forceProxy : (pair.setting input input).value proxy = some value) :
        model.evalUnder (pair.setting input input).value (FiniteProduct.splice selected left right) child =
          model.evalUnder (pair.setting input input).value right child := by
      apply model.evalNodeUnder_unforced_congr_incident _ _ _ _ (pair.setting_away _ _ away)
      · intro parent edge
        rw [onlyParent parent edge]
        exact (model.evalUnder_effectiveness _ _ _ _ forceProxy).trans
          (model.evalUnder_effectiveness _ _ _ _ forceProxy).symm
      · intro source incident
        simp only [FiniteProduct.splice, noShare source child driverAway separate incident, Bool.false_eq_true, if_false]
    unfold rejects readParity
    rw [correct pair.leftOutput pair.leftInput (pair.leftValue input) pair.leftOutputAway
      driver.leftAway driver.leftSeparate pair.leftParent (pair.setting_left _ _)]
    rw [correct pair.rightOutput pair.rightInput (pair.rightValue input) pair.rightOutputAway
      driver.rightAway driver.rightSeparate pair.rightParent (pair.setting_right _ _)]
  have factualZero : (model.prior.probVal (fun unit => Driver.violation pair driver (model.eval unit))).num = 0 := by
    apply (QProb.equiv_num_zero_iff (model.observationalValue_eq _)).mp
    simpa only [model, native.toLatentRootSCM_observationalValue] using zero
  have tested (unit : model.latent.Assignment) :
      rejects unit (setting unit) = true → Driver.violation pair driver (model.eval unit) = true := by
    intro bad
    let input := setting unit
    by_cases leftEqual : model.eval unit pair.leftInput = pair.leftValue input
    · by_cases rightEqual : model.eval unit pair.rightInput = pair.rightValue input
      · have printed (child : Fin S.count) (proxy : Fin S.count) (value : S.Value proxy)
            (away : child ≠ pair.leftInput ∧ child ≠ pair.rightInput)
            (onlyParent : ∀ parent, S.directed parent child = true → parent = proxy)
            (forced : (pair.setting input input).value proxy = some value)
            (factual : model.eval unit proxy = value) :
            model.evalUnder (pair.setting input input).value unit child = model.eval unit child := by
          change model.evalNodeUnder _ _ _ = model.evalNodeUnder _ _ _
          rw [model.evalNodeUnder_unforced _ unit child (pair.setting_away _ _ away),
            model.evalNodeUnder_unforced (FiniteLatentSCM.noIntervention S) unit child rfl]
          congr 1
          funext parent edge
          rw [onlyParent parent edge]
          exact (model.evalUnder_effectiveness _ unit _ _ forced).trans factual.symm
        have left := printed pair.leftOutput pair.leftInput (pair.leftValue input) pair.leftOutputAway
          pair.leftParent (pair.setting_left _ _) leftEqual
        have right := printed pair.rightOutput pair.rightInput (pair.rightValue input) pair.rightOutputAway
          pair.rightParent (pair.setting_right _ _) rightEqual
        change pair.readParity true (model.evalUnder (pair.setting input input).value unit) = true at bad
        unfold readParity at bad
        rw [left, right] at bad
        simp [Driver.violation, bad, readParity]
      · simp [Driver.violation, ← show input = driver.read (model.eval unit driver.node) from rfl, rightEqual]
    · simp [Driver.violation, ← show input = driver.read (model.eval unit driver.node) from rfl, leftEqual]
  have jointZero : (model.prior.probVal (fun unit => rejects unit (setting unit))).num = 0 := by
    change eventMass model.prior.atoms _ = 0
    have upper := eventMass_mono model.prior.atoms _ _ tested
    change eventMass model.prior.atoms _ = 0 at factualZero
    rw [factualZero] at upper
    exact Nat.eq_zero_of_le_zero upper
  have independent := FiniteProduct.readouts_product_probVal model.prior model.factor model.product_law
    model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
    selected setting rejects settingLocal rowsLocal (fun pair => pair.2 pair.1)
  have productZero := (QProb.equiv_num_zero_iff independent).mp jointZero
  apply pair.nativeSplitSetting_eq_parity native _ demand
  intro input
  have observed : 0 < (model.observationalValue (fun observed => driver.read (observed driver.node) == input)).num := by
    simpa only [model, native.toLatentRootSCM_observationalValue] using positive input
  have observedSupport := (QProb.equiv_num_pos_iff (model.observationalValue_eq _)).mp observed
  have sourceSupport : (model.prior.map setting).EventPositive (singletonEvent input) := by
    have agrees := model.prior.probVal_congr
      (fun unit => setting unit == input) (fun unit => singletonEvent input (setting unit))
      (fun unit => by cases setting unit <;> cases input <;> rfl)
    exact (QProb.equiv_num_pos_iff (model.prior.map_probVal setting _)).mpr
      ((QProb.equiv_num_pos_iff agrees).mp observedSupport)
  have rowZero := zero_at_supported_setting (model.prior.map setting) (model.prior.map rejects)
    (fun x row => row x) input sourceSupport productZero
  have priorZero := (QProb.equiv_num_zero_iff (model.prior.map_probVal rejects _)).mp rowZero
  have forcedZero := (QProb.equiv_num_zero_iff
    (model.interventionalValue_eq (pair.setting input input).value (pair.readParity true))).mpr priorZero
  simpa only [model, native.toLatentRootSCM_interventionalValue] using forcedZero

end CopiedInputs
end Thesis.Causality.ResponseParityMeasurement
