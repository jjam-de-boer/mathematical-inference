import Thesis.CausalTransport.HiddenDAGCollapse
import Thesis.Causality.LatentRootGrouping
import Thesis.Probability.FiniteProductSplicing
import Thesis.Probability.FiniteLinearResponse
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

/-- An event read from the two actual outputs of one experiment. -/
def readOutputs (score : Bool → Bool → Bool) : Event S.Assignment :=
  fun observed => score (pair.leftRead (observed pair.leftOutput)) (pair.rightRead (observed pair.rightOutput))

def readParity (demand : Bool) : Event S.Assignment :=
  fun observed => Bool.xor (pair.leftRead (observed pair.leftOutput)) (pair.rightRead (observed pair.rightOutput)) == demand

/-- The synchronized rows define the two potential responses of the
left copy on the same latent unit. -/
def leftResponse (model : FiniteLatentSCM S) (unit : model.latent.Assignment) (input : Bool) : Bool :=
  pair.leftRead (model.evalUnder (pair.setting input input).value unit pair.leftOutput)

private def rightResponse (model : FiniteLatentSCM S) (unit : model.latent.Assignment) (input : Bool) : Bool :=
  pair.rightRead (model.evalUnder (pair.setting input input).value unit pair.rightOutput)

private theorem split_left (model : FiniteLatentSCM S) (unit : model.latent.Assignment) :
    model.evalUnder (pair.setting false true).value unit pair.leftOutput =
      model.evalUnder (pair.setting false false).value unit pair.leftOutput := by
  apply model.evalUnder_eq_of_same_forced_parents _ _ unit _
    (pair.setting_away _ _ pair.leftOutputAway) (pair.setting_away _ _ pair.leftOutputAway)
  · intro node parent
    rw [pair.leftParent node parent, pair.setting_left]
    rfl
  · intro node parent
    rw [pair.leftParent node parent, pair.setting_left, pair.setting_left]

private theorem split_right (model : FiniteLatentSCM S) (unit : model.latent.Assignment) :
    model.evalUnder (pair.setting false true).value unit pair.rightOutput =
      model.evalUnder (pair.setting true true).value unit pair.rightOutput := by
  apply model.evalUnder_eq_of_same_forced_parents _ _ unit _
    (pair.setting_away _ _ pair.rightOutputAway) (pair.setting_away _ _ pair.rightOutputAway)
  · intro node parent
    rw [pair.rightParent node parent, pair.setting_right]
    rfl
  · intro node parent
    rw [pair.rightParent node parent, pair.setting_right, pair.setting_right]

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
  rw [pair.split_left model unit, pair.split_right model unit]

/-- Each marginal of the split experiment uses just its own setting.
This comparison preserves the readouts even when their joint law changes. -/
theorem nativeSplit_marginals {projection : FiniteLatentProjection S}
    (native : FiniteHiddenDAGSCM S projection) :
    let left := pair.readOutputs (fun l _ => l)
    let right := pair.readOutputs (fun _ r => r)
    (native.interventionalValue (pair.setting false true) left).Equiv
      (native.interventionalValue (pair.setting false false) left) ∧
    (native.interventionalValue (pair.setting false true) right).Equiv
      (native.interventionalValue (pair.setting true true) right) := by
  let model := native.toLatentRootSCM
  dsimp only
  rw [← native.toLatentRootSCM_interventionalValue, ← native.toLatentRootSCM_interventionalValue,
    ← native.toLatentRootSCM_interventionalValue, ← native.toLatentRootSCM_interventionalValue]
  constructor
  all_goals
    refine QProb.equiv_trans (model.interventionalValue_eq _ _) ?_
    refine QProb.equiv_trans (probVal_congr model.prior _ _ ?_) (QProb.equiv_symm (model.interventionalValue_eq _ _))
    intro unit
  · exact congrArg pair.leftRead (pair.split_left model unit)
  · exact congrArg pair.rightRead (pair.split_right model unit)

/-- The selected off-diagonal cylinder reads one outcome at each output. -/
def offDiagonal : Event S.Assignment := pair.readOutputs (fun left right => !left && right)

/-- Equal one-bit marginals force equal off-diagonal masses in the
same joint law. Either off-diagonal cylinder then has half the parity
risk, including when both off-diagonal masses vanish. -/
theorem offDiagonal_eq_half_parity (law : FiniteProbRecord S.Assignment)
    (same : (law.probVal (pair.readOutputs (fun left _ => left))).Equiv
      (law.probVal (pair.readOutputs (fun _ right => right)))) :
    (law.probVal pair.offDiagonal).Equiv
      (QProb.mul ⟨1, 2, by decide⟩ (law.probVal (pair.readParity true))) := by
  let leftOnly := pair.readOutputs (fun left right => left && !right)
  let both := pair.readOutputs (fun left right => left && right)
  have split (first second : Bool → Bool → Bool)
      (disjoint : ∀ l r, first l r = true → second l r = true → False) :
      (law.probVal (pair.readOutputs (fun l r => first l r || second l r))).Equiv
        ((law.probVal (pair.readOutputs first)).add (law.probVal (pair.readOutputs second))) :=
    law.probVal_union_disjoint _ _ (fun sample => disjoint _ _)
  have leftParts : (law.probVal (pair.readOutputs (fun left _ => left))).Equiv
      ((law.probVal leftOnly).add (law.probVal both)) :=
    QProb.equiv_trans (law.probVal_congr _ _ (fun result => by
      unfold readOutputs
      cases pair.leftRead (result pair.leftOutput) <;> cases pair.rightRead (result pair.rightOutput) <;> rfl))
      (split _ _ (fun l r => by cases l <;> cases r <;> decide))
  have rightParts : (law.probVal (pair.readOutputs (fun _ right => right))).Equiv
      ((law.probVal pair.offDiagonal).add (law.probVal both)) :=
    QProb.equiv_trans (law.probVal_congr _ _ (fun result => by
      unfold readOutputs
      cases pair.leftRead (result pair.leftOutput) <;> cases pair.rightRead (result pair.rightOutput) <;> rfl))
      (split _ _ (fun l r => by cases l <;> cases r <;> decide))
  have off : (law.probVal leftOnly).Equiv (law.probVal pair.offDiagonal) :=
    QProb.add_cancel_right (QProb.equiv_trans (QProb.equiv_symm leftParts) (QProb.equiv_trans same rightParts))
  let cell := law.probVal pair.offDiagonal
  let half : QProb := ⟨1, 2, by decide⟩
  have parity : (law.probVal (pair.readParity true)).Equiv (cell.add cell) := by
    refine QProb.equiv_trans (law.probVal_congr _ (fun result => leftOnly result || pair.offDiagonal result) (fun result => ?_)) ?_
    · unfold readParity leftOnly offDiagonal readOutputs
      dsimp only
      cases pair.leftRead (result pair.leftOutput) <;> cases pair.rightRead (result pair.rightOutput) <;> rfl
    · exact QProb.equiv_trans (split (fun l r => l && !r) (fun l r => !l && r)
        (fun l r => by cases l <;> cases r <;> decide)) (QProb.add_congr off (QProb.equiv_refl _))
  apply QProb.equiv_symm
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl half) parity)
    (QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
      (QProb.equiv_trans (QProb.equiv_symm (QProb.add_mul_distrib half half cell))
        (QProb.equiv_trans (QProb.mul_congr (by decide : (half.add half).Equiv QProb.one)
          (QProb.equiv_refl _)) (QProb.one_mul _))))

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

/-- The synchronized setting row is readable from observation in every
fitting model with the stated driver separation. On positive atoms the
factual inputs equal the forced inputs. The driver and the forced outputs
then read disjoint sets of independent roots. -/
theorem synchronized_readout_factor {projection : FiniteLatentProjection S}
    (native : FiniteHiddenDAGSCM S projection)
    (projected : ∀ first second, projection.observedGraph.bidirected first second = graph.bidirected first second)
    (driver : pair.Driver graph)
    (zero : (native.observationalValue (Driver.violation pair driver)).num = 0)
    (input : Bool) (score : Bool → Bool → Bool) :
    let selected := fun observed : S.Assignment => driver.read (observed driver.node) == input
    (native.observationalValue (fun observed => selected observed && pair.readOutputs score observed)).Equiv
      ((native.observationalValue selected).mul
        (native.interventionalValue (pair.setting input input) (pair.readOutputs score))) := by
  let model := native.toLatentRootSCM
  let setting := fun unit => driver.read (model.eval unit driver.node)
  let row := fun unit => pair.readOutputs score (model.evalUnder (pair.setting input input).value unit)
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
      row (FiniteProduct.splice selected left right) = row right := by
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
    unfold row readOutputs
    rw [correct pair.leftOutput pair.leftInput (pair.leftValue input) pair.leftOutputAway
      driver.leftAway driver.leftSeparate pair.leftParent (pair.setting_left _ _)]
    rw [correct pair.rightOutput pair.rightInput (pair.rightValue input) pair.rightOutputAway
      driver.rightAway driver.rightSeparate pair.rightParent (pair.setting_right _ _)]
  let factual := fun unit => Driver.violation pair driver (model.eval unit)
  have factualZero : eventMass model.prior.atoms factual = 0 := by
    change (model.prior.probVal factual).num = 0
    apply (QProb.equiv_num_zero_iff (model.observationalValue_eq _)).mp
    simpa only [model, native.toLatentRootSCM_observationalValue] using zero
  let matchInput := fun unit => setting unit == input
  let observed := fun assignment : S.Assignment => (driver.read (assignment driver.node) == input) &&
    pair.readOutputs score assignment
  have agrees : (model.prior.probVal (fun unit => observed (model.eval unit))).Equiv
      (model.prior.probVal (fun unit => matchInput unit && row unit)) := by
    apply probVal_congr_on_atoms
    intro unit weight listed positive
    have noViolation : factual unit = false := by
      cases rejected : factual unit
      · rfl
      · have live := (eventMass_pos_iff_exists_atom model.prior.atoms factual).mpr
          ⟨(unit, weight), listed, positive, rejected⟩
        rw [factualZero] at live
        exact False.elim (Nat.lt_irrefl 0 live)
    change (matchInput unit && pair.readOutputs score (model.eval unit)) = (matchInput unit && row unit)
    cases rowMatch : matchInput unit
    · rfl
    · have inputEq : setting unit = input := beq_iff_eq.mp rowMatch
      have leftEq : model.eval unit pair.leftInput = pair.leftValue input := by
        by_cases same : model.eval unit pair.leftInput = pair.leftValue input
        · exact same
        · simp [factual, Driver.violation, ← show setting unit = driver.read (model.eval unit driver.node) from rfl,
            inputEq, same] at noViolation
      have rightEq : model.eval unit pair.rightInput = pair.rightValue input := by
        by_cases same : model.eval unit pair.rightInput = pair.rightValue input
        · exact same
        · simp [factual, Driver.violation, ← show setting unit = driver.read (model.eval unit driver.node) from rfl,
            inputEq, same] at noViolation
      have forced_eq (child : Fin S.count) (proxy : Fin S.count) (value : S.Value proxy)
          (away : child ≠ pair.leftInput ∧ child ≠ pair.rightInput)
          (onlyParent : ∀ parent, S.directed parent child = true → parent = proxy)
          (forced : (pair.setting input input).value proxy = some value)
          (factualValue : model.eval unit proxy = value) :
          model.evalUnder (pair.setting input input).value unit child = model.eval unit child := by
        change model.evalNodeUnder _ _ _ = model.evalNodeUnder _ _ _
        rw [model.evalNodeUnder_unforced _ unit child (pair.setting_away _ _ away),
          model.evalNodeUnder_unforced (FiniteLatentSCM.noIntervention S) unit child rfl]
        congr 1
        funext parent edge
        rw [onlyParent parent edge]
        exact (model.evalUnder_effectiveness _ unit _ _ forced).trans factualValue.symm
      unfold row readOutputs
      rw [forced_eq _ _ _ pair.leftOutputAway pair.leftParent (pair.setting_left _ _) leftEq,
        forced_eq _ _ _ pair.rightOutputAway pair.rightParent (pair.setting_right _ _) rightEq]
  have product := FiniteProduct.readouts_product_probVal model.prior model.factor model.product_law
    model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
    selected setting row settingLocal rowsLocal (fun result => (result.1 == input) && result.2)
  have rectangular := (model.prior.map setting).product_probVal (model.prior.map row) (fun bit => bit == input) id
  have driverMass := (model.prior.map_probVal setting (fun bit => bit == input))
  have rowMass := model.prior.map_probVal row id
  dsimp only
  rw [← native.toLatentRootSCM_observationalValue, ← native.toLatentRootSCM_observationalValue,
    ← native.toLatentRootSCM_interventionalValue]
  exact QProb.equiv_trans (model.observationalValue_eq observed)
    (QProb.equiv_trans agrees (QProb.equiv_trans product (QProb.equiv_trans rectangular
      (QProb.mul_congr (QProb.equiv_trans driverMass (QProb.equiv_symm (model.observationalValue_eq _)))
        (QProb.equiv_trans rowMass (QProb.equiv_symm (model.interventionalValue_eq _ _)))))))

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
  apply pair.nativeSplitSetting_eq_parity native _ demand
  intro input
  let level := fun observed : S.Assignment => driver.read (observed driver.node) == input
  let bad := fun observed => level observed && pair.readParity true observed
  have jointZero : (native.observationalValue bad).num = 0 := by
    change eventMass native.observationalDist.atoms bad = 0
    have bound := eventMass_mono native.observationalDist.atoms bad (Driver.violation pair driver)
      (fun result badAt => by
        have disagree := (Bool.and_eq_true_iff.mp badAt).2
        simp [Driver.violation, disagree])
    change eventMass native.observationalDist.atoms (Driver.violation pair driver) = 0 at zero
    exact Nat.eq_zero_of_le_zero (zero ▸ bound)
  have scaled := (QProb.equiv_num_zero_iff (pair.synchronized_readout_factor native projected driver zero input
    (fun left right => Bool.xor left right == true))).mp jointZero
  exact (Nat.mul_eq_zero.mp scaled).resolve_left (Nat.ne_of_gt (positive input))

end CopiedInputs
end Thesis.Causality.ResponseParityMeasurement
