import Thesis.CausalTransport.LatentRootNativeEvaluation
import Thesis.Causality.ResponseParityMenu
import Thesis.Probability.FiniteProductPairs

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative

open Probability FiniteProbRecord

variable {count menus : Nat}

/-!
# A native graph for a shared measurement menu

Each input setting has its own observed vertex and points to its own
binary response. The observed menu points only to the reporter. Each
arm source is shared by its response and the reporter. An independent
context source installs the settings and menu, and a private reporter
source supplies routing choices. The report can switch tests without
letting a response mechanism see the menu.
-/

@[elab_as_elim] private def splitLast {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (initial : (i : Fin n) → motive i.castSucc) (i : Fin (n + 1)) :
    motive i :=
  FiniteProduct.snocCases last initial i

abbrev Node (count : Nat) := Fin (count + count + 1 + 1)

def input (index : Fin count) : Node count := (Fin.castAdd count index).castSucc.castSucc
def output (index : Fin count) : Node count := (Fin.natAdd count index).castSucc.castSucc
def selector (count : Nat) : Node count := (Fin.last (count + count)).castSucc
def reporter (count : Nat) : Node count := Fin.last (count + count + 1)

private def Value (menus : Nat) : Node count → Type :=
  FiniteProduct.snocCases (Report count) (FiniteProduct.snocCases (Fin menus) (fun _ => Bool))

theorem valueInput (i : Fin count) : Value menus (input i) = Bool := by
  simp only [Value, input, FiniteProduct.snocCases_castSucc]

theorem valueOutput (i : Fin count) : Value menus (output i) = Bool := by
  simp only [Value, output, FiniteProduct.snocCases_castSucc]

theorem valueSelector (count : Nat) : Value menus (selector count) = Fin menus := by
  simp only [Value, selector, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last]

theorem valueReporter (count : Nat) : Value menus (reporter count) = Report count := by
  simp only [Value, reporter, FiniteProduct.snocCases_last]

private def boolList := [false, true]
private theorem boolComplete (value : Bool) : value ∈ boolList := by cases value <;> decide

private def reportCode (report : Report count) : Word count ⊕ (Fin count × Bool) :=
  match report with
  | .all signs => .inl signs
  | .failure index sign => .inr (index, sign)

private theorem reportCode_injective {left right : Report count} (same : reportCode left = reportCode right) :
    left = right := by
  cases left <;> cases right <;> simp_all [reportCode]

private def reportDecidableEq : DecidableEq (Report count) := fun left right => by
  letI : DecidableEq (Word count) := (wordWitness count).decidableEq
  by_cases same : reportCode left = reportCode right
  · exact isTrue (reportCode_injective same)
  · exact isFalse (fun equal => same (congrArg reportCode equal))

private def reportEnumeration (count : Nat) : List (Report count) := by
  letI := @reportDecidableEq count
  exact deduplicate (((wordWitness count).enumeration.map Report.all) ++
    ((List.finRange count).flatMap (fun i => boolList.map (Report.failure i))))

private theorem reportComplete (value : Report count) : value ∈ reportEnumeration count := by
  letI := @reportDecidableEq count
  apply (mem_deduplicate _ _).mpr
  cases value with
  | all signs =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨signs, (wordWitness count).enumeration_complete signs, rfl⟩)
  | failure index sign =>
    exact List.mem_append_right _ (List.mem_flatMap_of_mem (List.mem_finRange index)
      (List.mem_map.mpr ⟨sign, boolComplete sign, rfl⟩))

private def boolWitness : FiniteWitness Bool :=
  FiniteWitness.ofList boolList boolComplete (by decide)

private def reportWitness (count : Nat) : FiniteWitness (Report count) := by
  letI := @reportDecidableEq count
  exact FiniteWitness.ofList (reportEnumeration count) reportComplete (deduplicate_nodup _)

private def valueWitness : (node : Node count) → FiniteWitness (Value menus node) :=
  FiniteProduct.snocCases
    ((valueReporter count).symm ▸ reportWitness count)
    (FiniteProduct.snocCases ((valueSelector count).symm ▸ FiniteWitness.fin menus)
      (fun i => (show Value menus i.castSucc.castSucc = Bool by
        simp only [Value, FiniteProduct.snocCases_castSucc]).symm ▸ boolWitness))

private theorem witnessNodup (witness : FiniteWitness X) : witness.enumeration.Nodup := by
  have injective : ∀ a b, witness.decode a = witness.decode b → a = b :=
    fun a b equal => (witness.encode_decode a).symm.trans
      ((congrArg witness.encode equal).trans (witness.encode_decode b))
  exact (Probability.finRange_nodup _).map witness.decode (fun a b different equal => different (injective a b equal))

private def defaultValue (defaultMenu : Fin menus) : (node : Node count) → Value menus node :=
  FiniteProduct.snocCases
    ((valueReporter count).symm ▸ Report.all (fun _ => false))
    (FiniteProduct.snocCases ((valueSelector count).symm ▸ defaultMenu)
      (fun _ => by simpa only [Value, FiniteProduct.snocCases_castSucc] using false))

private def directed (parent : Node count) : Node count → Bool :=
  FiniteProduct.snocCases (decide (parent = selector count))
    (FiniteProduct.snocCases false
      (Fin.addCases (fun _ => false) (fun i => decide (parent = input i))))

private theorem directedEarlier {parent child : Node count} (edge : directed parent child = true) :
    parent.val < child.val := by
  revert edge
  refine splitLast (n := count + count + 1) ?_ (fun j => ?_) child
  · simp only [directed, FiniteProduct.snocCases_last, decide_eq_true_eq]
    rintro rfl
    simp [selector]
  · refine splitLast (n := count + count) ?_ (fun k => ?_) j
    · simp [directed]
    · refine Fin.addCases (m := count) (n := count) (fun i => ?_) (fun i => ?_) k
      · simp [directed]
      · simp only [directed, FiniteProduct.snocCases_castSucc, Fin.addCases_right, decide_eq_true_eq]
        rintro rfl
        change i.val < count + i.val
        have := i.isLt
        omega

abbrev signature (defaultMenu : Fin menus) (count : Nat) : ObservedSignature where
  count := count + count + 1 + 1
  Value := Value menus
  valueEnumeration := fun node => (valueWitness node).enumeration
  value_complete := fun node => (valueWitness node).enumeration_complete
  value_nodup := fun node => witnessNodup (valueWitness node)
  defaultValue := defaultValue defaultMenu
  valueDecidableEq := fun node => (valueWitness node).decidableEq
  directed := directed
  directed_earlier := directedEarlier

abbrev Root (count : Nat) := Fin (count + 1 + 1)
def arm (index : Fin count) : Root count := index.castSucc.castSucc
def privateReporter (count : Nat) : Root count := (Fin.last count).castSucc
def contextRoot (count : Nat) : Root count := Fin.last (count + 1)

private def NoiseValue (menus : Nat) : Root count → Type :=
  FiniteProduct.snocCases (Fin menus × Word count)
    (FiniteProduct.snocCases (MenuNoise count menus) (fun _ => Bool × Bool))

private theorem noiseArm (i : Fin count) : NoiseValue menus (arm i) = (Bool × Bool) := by
  simp only [NoiseValue, arm, FiniteProduct.snocCases_castSucc]

private theorem noisePrivate (count : Nat) : NoiseValue menus (privateReporter count) = MenuNoise count menus := by
  simp only [NoiseValue, privateReporter, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last]

private theorem noiseContext (count : Nat) : NoiseValue menus (contextRoot count) = (Fin menus × Word count) := by
  simp only [NoiseValue, contextRoot, FiniteProduct.snocCases_last]

private def tableWitness (count menus : Nat) : FiniteWitness (MenuNoise count menus) := by
  letI : DecidableEq (MenuNoise count menus) := FiniteProduct.assignmentDecidableEq menus (fun _ => RoutingTable count)
    (fun _ => FiniteProduct.assignmentDecidableEq _ (fun _ => Route count) (fun _ => (routeWitness count).decidableEq))
  let rows := FiniteFunctionTable.enumeration (wordWitness count) (routeWitness count).enumeration
  let tables := FiniteProduct.enumeration menus (fun _ => RoutingTable count) (fun _ => rows)
  have complete : ∀ row : RoutingTable count, row ∈ rows :=
    FiniteFunctionTable.enumeration_complete _ _ (routeWitness count).enumeration_complete
  exact FiniteWitness.ofList (deduplicate tables) (fun table =>
    (mem_deduplicate _ _).mpr (FiniteProduct.enumeration_complete _ _ _ (fun _ => complete) table))
    (deduplicate_nodup tables)

private def noiseWitness : (i : Root count) → FiniteWitness (NoiseValue menus i) :=
  FiniteProduct.snocCases
    ((noiseContext count).symm ▸ (FiniteWitness.fin menus).product (wordWitness count))
    (FiniteProduct.snocCases ((noisePrivate count).symm ▸ tableWitness count menus)
      (fun i => (noiseArm i).symm ▸ boolWitness.product boolWitness))

private def incident : Root count → Node count → Bool :=
  FiniteProduct.snocCases (fun child => decide (child = selector count ∨ child.val < count))
    (FiniteProduct.snocCases (fun child => decide (child = reporter count))
      (fun i child => decide (child = output i ∨ child = reporter count)))

def latent (defaultMenu : Fin menus) (count : Nat) : LatentExtension (signature defaultMenu count) where
  count := count + 1 + 1
  Value := NoiseValue menus
  valueEnumeration := fun i => (noiseWitness i).enumeration
  value_complete := fun i => (noiseWitness i).enumeration_complete
  valueDecidableEq := fun i => (noiseWitness i).decidableEq
  incident := incident

abbrev graph (defaultMenu : Fin menus) (count : Nat) : ObservedGraph (signature defaultMenu count) :=
  (latent defaultMenu count).rootProjection.observedGraph

private theorem selector_parent : directed (selector count) (reporter count) = true := by
  simp only [directed, reporter, FiniteProduct.snocCases_last, decide_eq_true_eq]

private theorem input_parent (i : Fin count) : directed (input i) (output i) = true := by
  simp only [directed, output, FiniteProduct.snocCases_castSucc, Fin.addCases_right, decide_eq_true_eq]

private theorem arm_at_output (i : Fin count) : incident (arm i) (output i) = true := by
  simp only [incident, arm, FiniteProduct.snocCases_castSucc, decide_eq_true_eq, true_or]

private theorem arm_at_report (i : Fin count) : incident (arm i) (reporter count) = true := by
  simp only [incident, arm, FiniteProduct.snocCases_castSucc, decide_eq_true_eq, or_true]

private theorem private_at_report : incident (privateReporter count) (reporter count) = true := by
  simp only [incident, privateReporter, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last, decide_eq_true_eq]

private theorem context_at_input (i : Fin count) : incident (contextRoot count) (input i) = true := by
  simpa only [incident, contextRoot, FiniteProduct.snocCases_last, decide_eq_true_eq] using
    (Or.inr (show (input i).val < count from i.isLt) :
      input i = selector count ∨ (input i).val < count)

private theorem context_at_selector : incident (contextRoot count) (selector count) = true := by
  simp only [incident, contextRoot, FiniteProduct.snocCases_last, decide_eq_true_eq, true_or]

/-- Every public assignment is expressed in the declared node alphabets. -/
def encodeObservation (defaultMenu : Fin menus) (view : MenuObservation count menus) :
    (signature defaultMenu count).Assignment :=
  FiniteProduct.snocCases (cast (valueReporter (menus := menus) count).symm view.2.2)
    (FiniteProduct.snocCases (cast (valueSelector count).symm view.1.1)
      (Fin.addCases
        (fun i => cast (valueInput (menus := menus) i).symm (view.1.2 i))
        (fun i => cast (valueOutput (menus := menus) i).symm (view.2.1 i))))

/-- The measured view keeps the menu, all input settings, all responses,
and the report. The finite type casts only identify the declared alphabets
at their respective vertices. -/
def decodeObservation (defaultMenu : Fin menus) (observed : (signature defaultMenu count).Assignment) :
    MenuObservation count menus :=
  ((cast (valueSelector count) (observed (selector count)),
    fun i => cast (valueInput i) (observed (input i))),
   (fun i => cast (valueOutput i) (observed (output i)),
    cast (valueReporter count) (observed (reporter count))))

theorem decode_encode (defaultMenu : Fin menus) (view : MenuObservation count menus) :
    decodeObservation defaultMenu (encodeObservation defaultMenu view) = view := by
  have undo {X Y : Type} (eq : X = Y) (value : Y) : cast eq (cast eq.symm value) = value := by
    cases eq
    rfl
  rcases view with ⟨⟨menu, settings⟩, replies, report⟩
  apply Prod.ext
  · apply Prod.ext
    · simp only [decodeObservation, encodeObservation, selector, FiniteProduct.snocCases_castSucc,
        FiniteProduct.snocCases_last, undo]
    · funext i
      simp only [decodeObservation, encodeObservation, input, FiniteProduct.snocCases_castSucc,
        Fin.addCases_left, undo]
  · apply Prod.ext
    · funext i
      simp only [decodeObservation, encodeObservation, output, FiniteProduct.snocCases_castSucc,
        Fin.addCases_right, undo]
    · simp only [decodeObservation, encodeObservation, reporter, FiniteProduct.snocCases_last, undo]

/-! Graph facts used by the converse. They are consequences of the
declared projection and do not depend on a particular allocation. -/

variable (defaultMenu : Fin menus)

theorem input_root (i : Fin count) (parent : Node count) :
    (signature defaultMenu count).directed parent (input i) = false := by
  simp only [directed, input, FiniteProduct.snocCases_castSucc, Fin.addCases_left]

theorem selector_root (parent : Node count) :
    (signature defaultMenu count).directed parent (selector count) = false := by
  simp only [directed, selector, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last]

theorem parent_of_output (i : Fin count) {parent : Node count}
    (edge : (signature defaultMenu count).directed parent (output i) = true) : parent = input i := by
  simpa only [directed, output, FiniteProduct.snocCases_castSucc, Fin.addCases_right, decide_eq_true_eq] using edge

theorem parent_of_reporter {parent : Node count}
    (edge : (signature defaultMenu count).directed parent (reporter count) = true) : parent = selector count := by
  simpa only [directed, reporter, FiniteProduct.snocCases_last, decide_eq_true_eq] using edge

/-- Fix the input of just one response arm. Its output remains free. -/
def armSetting (defaultMenu : Fin menus) (i : Fin count) (bit : Bool) :
    HardIntervention (signature defaultMenu count) :=
  (HardIntervention.empty _).set (input i) (cast (valueInput i).symm bit)

def armParents (defaultMenu : Fin menus) (i : Fin count) (bit : Bool) :
    (signature defaultMenu count).ParentValues (output i) :=
  fun _parent edge =>
    (parent_of_output defaultMenu i edge).symm ▸ cast (valueInput (menus := menus) i).symm bit

/-- Under the single-arm setting, its output evaluates the local
response row with the supplied bit, at the same underlying unit. -/
theorem armReply_under (defaultMenu : Fin menus) (root : ExactModel (signature defaultMenu count))
    (unit : root.latent.Assignment) (i : Fin count) (bit : Bool) :
    root.evalUnder (armSetting defaultMenu i bit).value unit (output i) =
      root.mechanism (output i) (armParents defaultMenu i bit) (fun source _ => unit source) := by
  have separate : output i ≠ input i := by
    intro equal
    have same := congrArg (fun node : Node count => node.val) equal
    change count + i.val = i.val at same
    have bound := i.isLt
    omega
  have unforced : (armSetting defaultMenu i bit).value (output i) = none := by
    unfold armSetting
    rw [HardIntervention.set_away_from_target _ _ _ _ separate]
    rfl
  have selected : (armSetting defaultMenu i bit).value (input i) = some (cast (valueInput i).symm bit) := by
    unfold armSetting
    apply HardIntervention.set_at_target
  have setInput := root.evalUnder_effectiveness (armSetting defaultMenu i bit).value unit (input i) _ selected
  change root.evalNodeUnder _ unit _ = _
  rw [root.evalNodeUnder_unforced _ _ _ unforced]
  congr 1
  funext parent edge
  have identified := parent_of_output defaultMenu i edge
  subst parent
  exact setInput

/-- The two hard settings are evaluated on the same native noise unit.
The readout is whether the two response values differ. -/
def armResponseParity (defaultMenu : Fin menus) {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (i : Fin count) (noise : native.NoiseAssignment) : Bool :=
  let reply := fun bit => cast (valueOutput i) (native.evalObserved (armSetting defaultMenu i bit) noise (output i))
  Bool.xor (reply false) (reply true)

/-- Only the selector and the setting vertices read the context source. -/
def InContext (node : Node count) : Prop := node = selector count ∨ node.val < count

theorem input_inContext (i : Fin count) : InContext (input i) := Or.inr i.isLt

theorem selector_inContext : InContext (selector count) := Or.inl rfl

theorem output_outsideContext (i : Fin count) : ¬ InContext (output i) := by
  rintro (same | earlier)
  · have values := congrArg Fin.val same
    have := i.isLt
    change count + i.val = count + count at values
    omega
  · change count + i.val < count at earlier
    omega

theorem reporter_outsideContext : ¬ InContext (reporter count) := by
  rintro (same | earlier)
  · have values := congrArg Fin.val same
    change count + count + 1 = count + count at values
    omega
  · change count + count + 1 < count at earlier
    omega

private theorem output_ne_reporter (i : Fin count) : output i ≠ reporter count := by
  intro same
  have values := congrArg Fin.val same
  have := i.isLt
  change count + i.val = count + count + 1 at values
  omega

/-- The measured response and the reporter share the arm source. -/
theorem output_reporter_connected (i : Fin count) :
    (graph defaultMenu count).bidirected (output i) (reporter count) = true := by
  change (latent defaultMenu count).projectedBidirected (output i) (reporter count) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, ?_⟩
  · cases h : Nat.beq (output i).val (reporter count).val
    · rfl
    · exact False.elim (output_ne_reporter i (Fin.ext (Nat.eq_of_beq_eq_true h)))
  · exact (finAny_eq_true_iff _).mpr ⟨arm i, Bool.and_eq_true_iff.mpr ⟨arm_at_output i, arm_at_report i⟩⟩

theorem output_injective {i j : Fin count} (same : output i = output j) : i = j := by
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val same)

private theorem bidirected_false {left right : Node count}
    (noShare : ∀ source : Root count, incident source left = true → incident source right = true → False) :
    (graph defaultMenu count).bidirected left right = false := by
  change (!(Nat.beq left.val right.val) &&
    finAny (count + 1 + 1) (fun source => incident source left && incident source right)) = false
  cases shared : finAny (count + 1 + 1) (fun source => incident source left && incident source right)
  · simp only [Bool.and_false]
  · obtain ⟨source, common⟩ := (finAny_eq_true_iff _).mp shared
    have both := Bool.and_eq_true_iff.mp common
    exact False.elim (noShare source both.1 both.2)

theorem context_separated {left right : Node count} (inside : InContext left) (outside : ¬ InContext right) :
    (graph defaultMenu count).bidirected left right = false := by
  apply bidirected_false
  intro source
  refine splitLast ?_ (fun prev => splitLast ?_ (fun armIndex => ?_) prev) source
  · intro _ reaches
    exact outside (by simpa only [incident, FiniteProduct.snocCases_last, decide_eq_true_eq] using reaches)
  · intro reaches _
    have same : left = reporter count := by
      simpa only [incident, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last, decide_eq_true_eq] using reaches
    exact reporter_outsideContext (same ▸ inside)
  · intro reaches _
    have branch : left = output armIndex ∨ left = reporter count := by
      simpa only [incident, FiniteProduct.snocCases_castSucc, decide_eq_true_eq] using reaches
    rcases branch with same | same
    · exact output_outsideContext armIndex (same ▸ inside)
    · exact reporter_outsideContext (same ▸ inside)

theorem outputs_separated (i j : Fin count) (different : i ≠ j) :
    (graph defaultMenu count).bidirected (output i) (output j) = false := by
  apply bidirected_false
  intro source
  refine splitLast ?_ (fun prev => splitLast ?_ (fun armIndex => ?_) prev) source
  · intro reaches _
    exact output_outsideContext i (by
      simpa only [incident, FiniteProduct.snocCases_last, decide_eq_true_eq] using reaches)
  · intro reaches _
    apply output_ne_reporter i
    simpa only [incident, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last, decide_eq_true_eq] using reaches
  · intro left right
    have source_left : output i = output armIndex := by
      simpa only [incident, FiniteProduct.snocCases_castSucc, decide_eq_true_eq, output_ne_reporter i, or_false] using left
    have source_right : output j = output armIndex := by
      simpa only [incident, FiniteProduct.snocCases_castSucc, decide_eq_true_eq, output_ne_reporter j, or_false] using right
    exact different (output_injective (source_left.trans source_right.symm))

private def mechanism (defaultMenu : Fin menus) (active : Fin menus → Word count) :
    (node : Node count) → (signature defaultMenu count).ParentValues node →
      (latent defaultMenu count).Inputs node → Value menus node :=
  FiniteProduct.snocCases
    (fun parents sources =>
      let menu := cast (valueSelector count) (parents (selector count) selector_parent)
      let noise := cast (noisePrivate count) (sources (privateReporter count) private_at_report)
      let arms := fun i => cast (noiseArm i) (sources (arm i) (arm_at_report i))
      let parities := fun i => (arms i).1
      let signs := fun i => (arms i).2
      cast (valueReporter count).symm (describeOn (active menu) (MenuAllocation.select menu noise parities) signs))
    (FiniteProduct.snocCases
      (fun _ sources =>
        let context := cast (noiseContext count) (sources (contextRoot count) context_at_selector)
        cast (valueSelector count).symm context.1)
      (Fin.addCases
        (fun i _ sources =>
          let context := cast (noiseContext count) (sources (contextRoot count) (context_at_input i))
          cast (valueInput i).symm (context.2 i))
        (fun i parents sources =>
          let setting := cast (valueInput i) (parents (input i) (input_parent i))
          let response := cast (noiseArm i) (sources (arm i) (arm_at_output i))
          cast (valueOutput i).symm (Bool.xor response.2 (setting && response.1)))))

private def factor {law : MenuLaw count menus} (allocation : MenuAllocation law) :
    (source : Root count) → FiniteProbRecord (NoiseValue menus source) :=
  FiniteProduct.snocCases (law.context.map (cast (noiseContext count).symm))
    (FiniteProduct.snocCases (allocation.noise.map (cast (noisePrivate count).symm))
      (fun i => ((allocation.factors i).product fairBit).map (cast (noiseArm i).symm)))

private def rootModel {law : MenuLaw count menus} (defaultMenu : Fin menus) (allocation : MenuAllocation law) :
    ExactModel (signature defaultMenu count) where
  latent := latent defaultMenu count
  factor := factor allocation
  prior := FiniteProduct.record _ _ (factor allocation)
  product_law := FiniteProduct.record_rectangular_probVal _ _ _
  mechanism := mechanism defaultMenu law.active

/-- All allocations for a menu live on the same full DAG and projection. -/
def model {law : MenuLaw count menus} (defaultMenu : Fin menus) (allocation : MenuAllocation law) :
    FiniteHiddenDAGSCM (signature defaultMenu count) (latent defaultMenu count).rootProjection :=
  LatentRootNative.model (rootModel defaultMenu allocation)

def reference (defaultMenu : Fin menus) (law : MenuLaw count menus) :
    FiniteProbRecord (signature defaultMenu count).Assignment :=
  law.reference.map (encodeObservation defaultMenu)

private theorem cast_roundtrip {X Y : Type} (eq : X = Y) (value : Y) :
    cast eq (cast eq.symm value) = value := by
  cases eq
  rfl

private def pack (context : Fin menus × Word count) (table : MenuNoise count menus)
    (arms : Fin count → Bool × Bool) : FiniteProduct.Assignment (count + 1 + 1) (NoiseValue menus) :=
  FiniteProduct.extend (cast (noiseContext count).symm context)
    (FiniteProduct.extend (cast (noisePrivate count).symm table)
      (fun i => cast (noiseArm i).symm (arms i)))

private theorem pack_context (context : Fin menus × Word count) (table : MenuNoise count menus)
    (arms : Fin count → Bool × Bool) :
    cast (noiseContext count) (pack context table arms (contextRoot count)) = context := by
  simp only [pack, contextRoot, FiniteProduct.extend_last]
  exact cast_roundtrip _ _

private theorem pack_table (context : Fin menus × Word count) (table : MenuNoise count menus)
    (arms : Fin count → Bool × Bool) :
    cast (noisePrivate count) (pack context table arms (privateReporter count)) = table := by
  simp only [pack, privateReporter, FiniteProduct.extend_castSucc, FiniteProduct.extend_last]
  exact cast_roundtrip _ _

private theorem pack_arm (context : Fin menus × Word count) (table : MenuNoise count menus)
    (arms : Fin count → Bool × Bool) (i : Fin count) :
    cast (noiseArm i) (pack context table arms (arm i)) = arms i := by
  simp only [pack, arm, FiniteProduct.extend_castSucc]
  exact cast_roundtrip _ _

private def pairedRead (active : Fin menus → Word count) (context : Fin menus × Word count) (table : MenuNoise count menus)
    (arms : Fin count → Bool × Bool) : MenuObservation count menus :=
  MenuAllocation.read active (context, (((fun i => (arms i).1), table), fun i => (arms i).2))

private theorem eval_pack {law : MenuLaw count menus} (defaultMenu : Fin menus) (allocation : MenuAllocation law)
    (context : Fin menus × Word count) (table : MenuNoise count menus) (arms : Fin count → Bool × Bool) :
    (rootModel defaultMenu allocation).eval (pack context table arms) =
      encodeObservation defaultMenu (pairedRead law.active context table arms) := by
  let root := rootModel defaultMenu allocation
  let units := pack context table arms
  have observedInput (i : Fin count) :
      root.eval units (input i) = cast (valueInput i).symm (context.2 i) := by
    change root.evalNodeUnder _ units _ = _
    rw [root.evalNodeUnder_unforced _ _ _ rfl]
    change mechanism defaultMenu law.active (input i) _ _ = _
    simp only [mechanism, input, FiniteProduct.snocCases_castSucc, Fin.addCases_left]
    rw [pack_context context table arms]
  have observedMenu : root.eval units (selector count) = cast (valueSelector count).symm context.1 := by
    change root.evalNodeUnder _ units _ = _
    rw [root.evalNodeUnder_unforced _ _ _ rfl]
    change mechanism defaultMenu law.active (selector count) _ _ = _
    simp only [mechanism, selector, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last]
    rw [pack_context context table arms]
  have observedOutput (i : Fin count) :
      root.eval units (output i) = cast (valueOutput i).symm
        (Bool.xor (arms i).2 (context.2 i && (arms i).1)) := by
    change root.evalNodeUnder _ units _ = _
    rw [root.evalNodeUnder_unforced _ _ _ rfl]
    change mechanism defaultMenu law.active (output i) _ _ = _
    simp only [mechanism, output, FiniteProduct.snocCases_castSucc, Fin.addCases_right]
    change cast (valueOutput i).symm
      (Bool.xor (cast (noiseArm i) (units (arm i))).2
        (cast (valueInput i) (root.eval units (input i)) &&
          (cast (noiseArm i) (units (arm i))).1)) = _
    rw [pack_arm context table arms i, observedInput i]
    simp only [cast_roundtrip] <;> rfl
  have observedReport : root.eval units (reporter count) = cast (valueReporter count).symm
      (describeOn (law.active context.1) (MenuAllocation.select context.1 table (fun i => (arms i).1)) (fun i => (arms i).2)) := by
    change root.evalNodeUnder _ units _ = _
    rw [root.evalNodeUnder_unforced _ _ _ rfl]
    change mechanism defaultMenu law.active (reporter count) _ _ = _
    simp only [mechanism, reporter, FiniteProduct.snocCases_last]
    change cast (valueReporter count).symm
      (describeOn (law.active (cast (valueSelector count) (root.eval units (selector count))))
        (MenuAllocation.select (cast (valueSelector count) (root.eval units (selector count)))
        (cast (noisePrivate count) (units (privateReporter count)))
        (fun i => (cast (noiseArm i) (units (arm i))).1))
        (fun i => (cast (noiseArm i) (units (arm i))).2)) = _
    have restoreParity : (fun i => (cast (noiseArm i) (units (arm i))).1) = fun i => (arms i).1 :=
      funext (fun i => congrArg Prod.fst (pack_arm context table arms i))
    have restoreSigns : (fun i => (cast (noiseArm i) (units (arm i))).2) = fun i => (arms i).2 :=
      funext (fun i => congrArg Prod.snd (pack_arm context table arms i))
    rw [pack_table context table arms, observedMenu, restoreParity, restoreSigns]
    exact congrArg (fun menu => cast (valueReporter count).symm
      (describeOn (law.active menu) (MenuAllocation.select menu table (fun i => (arms i).1)) (fun i => (arms i).2)))
      (cast_roundtrip _ _)
  funext node
  change root.eval units node = _
  refine splitLast ?_ (fun prev => splitLast ?_ (fun earlier => ?_) prev) node
  · simpa only [encodeObservation, FiniteProduct.snocCases_last] using observedReport
  · simpa only [encodeObservation, FiniteProduct.snocCases_last, FiniteProduct.snocCases_castSucc] using observedMenu
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) earlier
    · simpa only [encodeObservation, FiniteProduct.snocCases_castSucc, Fin.addCases_left] using observedInput i
    · simpa only [encodeObservation, FiniteProduct.snocCases_castSucc, Fin.addCases_right] using observedOutput i

private def pairedPrior {law : MenuLaw count menus} (allocation : MenuAllocation law) :
    FiniteProbRecord (Fin count → Bool × Bool) :=
  FiniteProduct.record count (fun _ => Bool × Bool) (fun i => (allocation.factors i).product fairBit)

private theorem prior_pack {law : MenuLaw count menus} (defaultMenu : Fin menus) (allocation : MenuAllocation law)
    (event : Event (FiniteProduct.Assignment (count + 1 + 1) (NoiseValue menus))) :
    ((rootModel defaultMenu allocation).prior.probVal event).Equiv
      ((law.context.product (allocation.noise.product (pairedPrior allocation))).probVal
        (fun unit => event (pack unit.1 unit.2.1 unit.2.2))) := by
  let rootFactors := factor allocation
  let responseAndReporter := FiniteProduct.record (count + 1) (fun i => NoiseValue menus i.castSucc)
    (fun i => rootFactors i.castSucc)
  let arms := FiniteProduct.record count (fun i => NoiseValue menus (arm i)) (fun i => rootFactors (arm i))
  refine QProb.equiv_trans (FiniteProduct.record_succ_probVal (count + 1) _ rootFactors event) ?_
  have outer : rootFactors (contextRoot count) = law.context.map (cast (noiseContext count).symm) := by
    simp only [rootFactors, factor, contextRoot, FiniteProduct.snocCases_last]
  change (((rootFactors (contextRoot count)).product responseAndReporter).probVal
    (fun unit => event (FiniteProduct.extend unit.1 unit.2))).Equiv _
  rw [outer]
  refine QProb.equiv_trans (law.context.product_map_left_probVal responseAndReporter (cast (noiseContext count).symm) _) ?_
  apply law.context.product_probVal_equiv_of_slices
  intro context
  refine QProb.equiv_trans (FiniteProduct.record_succ_probVal count (fun i => NoiseValue menus i.castSucc)
    (fun i => rootFactors i.castSucc) _) ?_
  have inner : rootFactors (privateReporter count) = allocation.noise.map (cast (noisePrivate count).symm) := by
    simp only [rootFactors, factor, privateReporter, FiniteProduct.snocCases_castSucc, FiniteProduct.snocCases_last]
  change (((rootFactors (privateReporter count)).product arms).probVal
    (fun unit => event (FiniteProduct.extend (cast (noiseContext count).symm context)
      (FiniteProduct.extend unit.1 unit.2)))).Equiv _
  rw [inner]
  refine QProb.equiv_trans (allocation.noise.product_map_left_probVal arms (cast (noisePrivate count).symm) _) ?_
  apply allocation.noise.product_probVal_equiv_of_slices
  intro table
  have armFactors : (fun i => rootFactors (arm i)) =
      fun i => ((allocation.factors i).product fairBit).map (cast (noiseArm i).symm) := by
    funext i
    simp only [rootFactors, factor, arm, FiniteProduct.snocCases_castSucc]
  change (arms.probVal (fun unit => event (FiniteProduct.extend (cast (noiseContext count).symm context)
    (FiniteProduct.extend (cast (noisePrivate count).symm table) unit)))).Equiv _
  unfold arms
  rw [armFactors]
  exact FiniteProduct.record_map_coordinates_probVal count (fun _ => Bool × Bool)
    (fun i => NoiseValue menus (arm i)) (fun i => (allocation.factors i).product fairBit)
    (fun i => cast (noiseArm i).symm) (fun i => (noiseWitness (arm i)).enumeration)
    (fun i => (noiseWitness (arm i)).enumeration_complete) (fun i => (noiseWitness (arm i)).decidableEq) _

/-- At each arm the native witness realizes its assigned parity factor
as the same-unit response contrast. This compares the two settings
under the one finite native noise law. -/
theorem model_armResponseParity_probVal {law : MenuLaw count menus} (defaultMenu : Fin menus)
    (allocation : MenuAllocation law) (i : Fin count) (event : Event Bool) :
    (((model defaultMenu allocation).prior).probVal
        (fun noise => event (armResponseParity defaultMenu (model defaultMenu allocation) i noise))).Equiv
      ((allocation.factors i).probVal event) := by
  let root := rootModel defaultMenu allocation
  let draw := fun (unit : root.latent.Assignment) => cast (noiseArm i) (unit (arm i))
  have reply (noise : (model defaultMenu allocation).NoiseAssignment) (bit : Bool) :
      cast (valueOutput i) ((model defaultMenu allocation).evalObserved
        (armSetting defaultMenu i bit) noise (output i)) =
      Bool.xor (draw (LatentRootNative.decodeNoise root noise)).2
        (bit && (draw (LatentRootNative.decodeNoise root noise)).1) := by
    have native := congrFun (LatentRootNative.evalObserved root (armSetting defaultMenu i bit) noise) (output i)
    rw [show (model defaultMenu allocation).evalObserved (armSetting defaultMenu i bit) noise (output i) = _
      from native, armReply_under]
    simp only [root, rootModel, mechanism, output, FiniteProduct.snocCases_castSucc, Fin.addCases_right]
    change cast (valueOutput i) (cast (valueOutput i).symm
      (Bool.xor (draw (LatentRootNative.decodeNoise root noise)).2
        (cast (valueInput i) (cast (valueInput i).symm bit) && (draw (LatentRootNative.decodeNoise root noise)).1))) = _
    rw [cast_roundtrip, cast_roundtrip]
    rfl
  have point (noise : (model defaultMenu allocation).NoiseAssignment) :
      armResponseParity defaultMenu (model defaultMenu allocation) i noise =
        (draw (LatentRootNative.decodeNoise root noise)).1 := by
    unfold armResponseParity
    dsimp only
    rw [reply noise false, reply noise true]
    cases (draw (LatentRootNative.decodeNoise root noise)).1 <;>
      cases (draw (LatentRootNative.decodeNoise root noise)).2 <;> rfl
  refine QProb.equiv_trans ((model defaultMenu allocation).prior.probVal_congr _ _
    (fun noise => congrArg event (point noise))) ?_
  refine QProb.equiv_trans (LatentRootNative.prior_probVal root (fun unit => event (draw unit).1)) ?_
  refine QProb.equiv_trans (FiniteProduct.record_coordinate_probVal_dependent _ _ (factor allocation)
    (arm i) (fun value => event (cast (noiseArm i) value).1)) ?_
  have fact : factor allocation (arm i) =
      ((allocation.factors i).product fairBit).map (cast (noiseArm i).symm) := by
    simp only [factor, arm, FiniteProduct.snocCases_castSucc]
  rw [fact]
  let source := (allocation.factors i).product fairBit
  refine QProb.equiv_trans (source.map_probVal (cast (noiseArm i).symm) _) ?_
  refine QProb.equiv_trans (source.probVal_congr _ (fun pair => event pair.1 && topEvent pair.2)
    (fun pair => by simp only [cast_roundtrip, topEvent, Bool.and_true])) ?_
  refine QProb.equiv_trans ((allocation.factors i).product_probVal fairBit event topEvent) ?_
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) fairBit.normalization) (QProb.mul_one _)

/-- An executable finite hidden-DAG witness for each allocation. Its
entire observational law agrees with the compiled reference table,
including every null cell and all observations across the menu. -/
theorem model_fits {law : MenuLaw count menus} (defaultMenu : Fin menus) (allocation : MenuAllocation law)
    (event : Event (signature defaultMenu count).Assignment) :
    ((model defaultMenu allocation).observationalValue event).Equiv
      ((reference defaultMenu law).probVal event) := by
  let root := rootModel defaultMenu allocation
  let showPublic : Event (MenuObservation count menus) := fun view => event (encodeObservation defaultMenu view)
  let source := law.context.product (allocation.noise.product (pairedPrior allocation))
  refine QProb.equiv_trans (LatentRootNative.observationalValue root event) ?_
  refine QProb.equiv_trans (root.observationalValue_eq event) ?_
  refine QProb.equiv_trans (prior_pack defaultMenu allocation _) ?_
  refine QProb.equiv_trans (source.probVal_congr _
    (fun unit => showPublic (pairedRead law.active unit.1 unit.2.1 unit.2.2))
    (fun unit => congrArg event (eval_pack defaultMenu allocation unit.1 unit.2.1 unit.2.2))) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (law.reference.map_probVal (encodeObservation defaultMenu) event))
  refine QProb.equiv_trans ?_ (allocation.replay showPublic)
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    ((law.context.product ((allocation.parityPrior.product allocation.noise).product (fairSigns count))).map_probVal
      (MenuAllocation.read law.active) showPublic))
  apply law.context.product_probVal_equiv_of_slices
  intro context
  let recordArms := allocation.parityPrior.product (fairSigns count)
  let test : Event (MenuNoise count menus × (Fin count → Bool × Bool)) :=
    fun unit => showPublic (pairedRead law.active context unit.1 unit.2)
  refine QProb.equiv_trans (allocation.noise.product_probVal_equiv_of_slices (pairedPrior allocation)
    recordArms test (fun unit => test (unit.1, fun i => (unit.2.1 i, unit.2.2 i))) ?_) ?_
  · intro table
    exact QProb.equiv_symm (FiniteProduct.record_splitPairs_probVal count allocation.factors
      (fun _ => fairBit) boolList boolList boolComplete boolComplete (fun arms => test (table, arms)))
  · refine QProb.equiv_trans (allocation.noise.product_probVal_equiv_of_slices recordArms
      ((fairSigns count).product allocation.parityPrior) _
      (fun unit => test (unit.1, fun i => (unit.2.2 i, unit.2.1 i))) (fun table =>
        allocation.parityPrior.product_swap_probVal (fairSigns count)
          (fun tracks => test (table, fun i => (tracks.1 i, tracks.2 i))))) ?_
    exact product_cycle_probVal allocation.parityPrior allocation.noise (fairSigns count)
      (fun pair => showPublic (MenuAllocation.read law.active (context, pair)))

end Thesis.Causality.ResponseParityMeasurement.MenuNative
