import Thesis.CausalTransport.WholeHostDesignPrecisionSampling
import Thesis.Examples.CoupledReplacement
import Thesis.Probability.AffineInterval

/-!
# A native tagged replacement with positive measurement precision

The fine and macro output laws are fixed. The original host's tag may
have arbitrary bias, and every pair of old and new tags is an allowed
link. The test compares the tag-one risks. A band can leave the old law
unknown while allowing a common macro to meet the tolerance.
-/

namespace Thesis.Examples.WholeHostPrecision

open Probability Probability.Distros Causality
open FeedForwardSCM CoupledSerialHost WholeHost SharedResponse CausalAbstractionSynthesis
open SignedRatio ReplacementExperimentDesign RationalLinear
open Thesis.Examples.CoupledReplacement (serialFace)

private def unitAlphabet : Alphabet Unit :=
  ⟨FiniteWitness.ofList [()] (fun x => by cases x; decide) (by decide), ()⟩

def fine : ObservedSignature := signature (fun _ : Fin 2 => Unit) (fun _ => unitAlphabet)
def coarse : ObservedSignature := signature (fun _ : Fin 1 => Unit) (fun _ => unitAlphabet)

def protocol : Protocol fine coarse where
  aggregation := {
    cluster := fun _ => NodeSet.singleton ⟨0, by decide⟩
    cluster_nonempty _ := ⟨⟨0, by decide⟩, by decide⟩
    cluster_disjoint first second different := by
      have a : first.val < 1 := first.isLt
      have b : second.val < 1 := second.isLt
      exact False.elim (different (Fin.ext (by omega)))
    assignmentMap := fun _ _ => ()
    coordinate_local _ _ _ _ := rfl }
  omega := fun action => if action = .empty fine then some (.empty coarse) else none
  required := [.empty coarse]

def original : Base fine Bool Bool Bool Bool Bool Bool Unit 1 1 where
  ledger := ⟨[], by simp⟩
  face := serialFace
  upstream := ⟨fun _ => .empty fine, fun _ => false, Alphabet.bool⟩
  downstream := ⟨Unit, Distro.pointMass (), fun _ => false, fun _ _ => false⟩
  downstreamUnits := unitAlphabet
  outsideDefault := ()
  evidence := []
  uniqueIds := by simp

def installed : Installation original coarse where
  port := ⟨fun _ => .empty coarse, fun _ => false, Alphabet.bool⟩
  Link := Bool × Bool
  links := ⟨Alphabet.bool.labels.product Alphabet.bool.labels, (false, false)⟩
  old := fun pair => (fun _ _ => (), pair.1)
  new := fun pair => (fun _ _ => (), pair.2)
  evidence := []
  uniqueIds := by simp [original]

def tagOne : Test Bool Bool Bool Bool Bool Bool Unit 1 1 where
  firstRoute _ _ _ _ := false
  nextRoute _ _ _ _ _ := false
  test tag _ _ _ _ := tag

def trial : BeforeTrial (BeforeRun Bool Bool Bool Bool Bool Bool Unit 1 1) :=
  ⟨1, .single tagOne⟩

def design : ObservationDesign installed :=
  ⟨[trial], by simp [original, installed, trial], 1⟩

def tolerance : QProb := ⟨1, 4, by decide⟩

def threshold := design.checkPrecision protocol tolerance [tagOne]

def oldTag : Event original.Cell := fun cell => cell.2.1.2
def newTag : Event (TaggedUnit coarse Bool) := Prod.snd

def oldCell (tag : Bool) : original.Cell := ((), (fun _ _ => (), tag), ())
def targetCell (tag : Bool) : TaggedUnit coarse Bool := (fun _ _ => (), tag)

private theorem old_roundtrip (cell : original.Cell) : oldCell (oldTag cell) = cell := by
  rcases cell with ⟨⟨⟩, ⟨table, tag⟩, ⟨⟩⟩
  apply congrArg (fun t : Table fine => (((), (t, tag), ()) : original.Cell))
  funext child parents
  cases table child parents
  rfl

private theorem target_roundtrip (cell : TaggedUnit coarse Bool) : targetCell (newTag cell) = cell := by
  rcases cell with ⟨table, tag⟩
  apply congrArg (fun t : Table coarse => (t, tag))
  funext child parents
  cases table child parents
  rfl

private theorem certain_same (point : A) (unique : ∀ a : A, a = point)
    (left right : FiniteProbRecord A) (event : Event A) :
    QProb.Equiv (left.probVal event) (right.probVal event) := by
  cases truth : event point
  · have values : event = bottomEvent := funext (fun a => by rw [unique a]; exact truth)
    rw [values]
    exact QProb.equiv_trans left.probVal_false (QProb.equiv_symm right.probVal_false)
  · have values : event = topEvent := funext (fun a => by rw [unique a]; exact truth)
    rw [values]
    exact QProb.equiv_trans left.normalization (QProb.equiv_symm right.normalization)

theorem everyOriginalFits (law : Distro original.Cell) : original.Fits law := by
  refine ⟨fun event => certain_same () (fun a => by cases a; rfl) _ _ event,
    fun event => certain_same () (fun a => by cases a; rfl) _ _ event, ?_, ?_, ?_⟩
  all_goals exact fun _ impossible => False.elim (List.not_mem_nil impossible)

def biasedOriginal (rate : QProb) (bounded : QProb.LE rate QProb.one) : Distro original.Cell :=
  (Distro.mk (rate.bernoulliRecord bounded)).map oldCell

def biasedMacro (rate : QProb) (bounded : QProb.LE rate QProb.one) : Distro (TaggedUnit coarse Bool) :=
  (Distro.mk (rate.bernoulliRecord bounded)).map targetCell

theorem old_rate (rate : QProb) (bounded : QProb.LE rate QProb.one) :
    QProb.Equiv ((biasedOriginal rate bounded).record.probVal oldTag) rate :=
  QProb.equiv_trans ((Distro.mk (rate.bernoulliRecord bounded)).map_probVal oldCell oldTag)
    (rate.bernoulliRecord_probVal bounded)

theorem new_rate (rate : QProb) (bounded : QProb.LE rate QProb.one) :
    QProb.Equiv ((biasedMacro rate bounded).record.probVal newTag) rate :=
  QProb.equiv_trans ((Distro.mk (rate.bernoulliRecord bounded)).map_probVal targetCell newTag)
    (rate.bernoulliRecord_probVal bounded)

/-- Every chosen new marginal extends every old joint law. The product
here supplies a witness. Safety will quantify over all fitted joints. -/
def independentLift (old : Distro original.Cell) (target : Distro (TaggedUnit coarse Bool)) : Distro installed.Cell :=
  (old.product target).map (fun pair => ((), (oldTag pair.1, newTag pair.2), ()))

theorem native_coverage (target : Distro (TaggedUnit coarse Bool)) : installed.Covers target := by
  intro old _
  let link : original.Cell × TaggedUnit coarse Bool → installed.Cell :=
    fun pair => ((), (oldTag pair.1, newTag pair.2), ())
  let joint := independentLift old target
  have left : (installed.project joint).SameLaw old := by
    intro event
    refine QProb.equiv_trans (joint.map_probVal installed.forget event)
      (QProb.equiv_trans ((old.product target).map_probVal link _) ?_)
    refine QProb.equiv_trans ((old.product target).record.probVal_congr _ (fun pair => event pair.1)
      (fun pair => congrArg event (old_roundtrip pair.1))) ?_
    refine QProb.equiv_trans (by simpa only [topEvent, Bool.and_true] using
      (old.record.product_probVal target.record event topEvent)) ?_
    exact
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) target.record.normalization) (QProb.mul_one _))
  have right : (installed.macroPrior joint).SameLaw target := by
    intro event
    refine QProb.equiv_trans (joint.map_probVal installed.macroUnit event)
      (QProb.equiv_trans ((old.product target).map_probVal link _) ?_)
    refine QProb.equiv_trans ((old.product target).record.probVal_congr _ (fun pair => event pair.2)
      (fun pair => congrArg event (target_roundtrip pair.2))) ?_
    exact old.record.product_probVal_right target.record event
  exact ⟨joint, ⟨⟨everyOriginalFits _, fun _ impossible => False.elim (List.not_mem_nil impossible)⟩, right⟩, left⟩

theorem all_retained (old : Distro original.Cell) (target : Distro (TaggedUnit coarse Bool)) :
    ObservationDesign.Matches installed protocol target old := by
  intro comparison _ event
  exact QProb.equiv_trans (taggedModel_interventionalValue coarse installed.port.tags.labels target.record
    comparison.2.value event) (by
      have unique (a : coarse.Assignment) : a = fun _ => () := by
        funext i
        cases a i
        rfl
      let actual := (target.map (fun unit => eval coarse comparison.2.value unit.1)).record
      have mapped := target.map_probVal (fun unit => eval coarse comparison.2.value unit.1) event
      exact QProb.equiv_trans (QProb.equiv_symm mapped)
        (certain_same (fun _ => ()) unique actual (original.retainedLaw protocol old comparison.1) event))

/-- All couplings have the same signed risk change at fixed marginals.
This follows from the actual native before/after replay. -/
theorem change_is_difference (old : Distro original.Cell) (target : Distro (TaggedUnit coarse Bool))
    (joint : Distro installed.Cell) (fits : installed.FixedFits target joint)
    (keeps : (installed.project joint).SameLaw old) :
    Equiv ((installed.replay (installed.project joint) target joint).change tagOne)
      (sub (target.record.probVal newTag).toSignedRatio (old.record.probVal oldTag).toSignedRatio) := by
  let host := installed.replay (installed.project joint) target joint
  have risk (phase : Phase) (event : Event installed.Cell)
      (same : ∀ cell, installed.verdict (phase, tagOne) cell = event cell) :
      QProb.Equiv (host.risk (phase, tagOne)) (joint.record.probVal event) := by
    refine QProb.equiv_trans (host.risk_eq_responseLaw (phase, tagOne)) ?_
    have response : host.responseLaw = joint := by
      simp only [host, Installation.replay, Host.ofLaw, Host.responseLaw, Distro.map_id]
    rw [response]
    exact joint.record.probVal_congr _ _ (fun cell =>
      (installed.native_verdict (installed.project joint) target (phase, tagOne) cell).trans (same cell))
  refine ratio_sub_congr (QProb.toSignedRatio_congr ?_) (QProb.toSignedRatio_congr ?_)
  · exact QProb.equiv_trans (risk .after (newTag ∘ installed.macroUnit) (fun _ => rfl))
      (QProb.equiv_trans (QProb.equiv_symm (joint.map_probVal installed.macroUnit newTag)) (fits.2 newTag))
  · exact QProb.equiv_trans (risk .before (oldTag ∘ installed.forget) (fun _ => rfl))
      (QProb.equiv_trans (QProb.equiv_symm (joint.map_probVal installed.forget oldTag)) (keeps oldTag))

/-- For a binary experiment, giving the center of the true category
fixes the false category. Both categories give the same band condition. -/
def TagBand (center radius : SignedRatio) (rate : SignedRatio) : Prop :=
  LE rate (add center radius) ∧ LE center (add rate radius)

theorem tagBand_iff (center rate : SignedRatio) (width : QProb) :
    TagBand center width.toSignedRatio rate ↔ Within width (sub center rate) := by
  let r := width.toSignedRatio
  have forward : LE (neg r) (sub center rate) ↔ LE rate (add center r) := by
    change LE (neg r) (sub center rate) ↔ _
    rw [← add_le_iff_le_sub, le_congr (add_comm _ _) (equiv_refl _), add_le_iff_le_sub]
    exact le_congr (equiv_refl _) (add_congr (equiv_refl _) (neg_neg _))
  have backward : LE (sub center rate) r ↔ LE center (add rate r) :=
    (sub_le_iff_le_add _ _ _).trans (le_congr (equiv_refl _) (add_comm _ _))
  exact (and_congr forward backward).symm

def rateOf (old : Distro original.Cell) : SignedRatio := (old.record.probVal oldTag).toSignedRatio

/-- An exact semantic statement of the replacement problem on the
categorical report simplex of this native binary experiment. -/
def NativePasses (radius : SignedRatio) : Prop :=
  ∀ center : QProb, QProb.LE center QProb.one →
    ∃ target : Distro (TaggedUnit coarse Bool),
      ∀ old : Distro original.Cell, original.Fits old → TagBand center.toSignedRatio radius (rateOf old) →
        ObservationDesign.Matches installed protocol target old ∧
        (∃ joint, installed.FixedFits target joint ∧ (installed.project joint).SameLaw old) ∧
        ∀ joint, installed.FixedFits target joint → (installed.project joint).SameLaw old →
          Safe tolerance [tagOne] (installed.replay (installed.project joint) target joint)

theorem native_passes (radius : SignedRatio) (fits : LE radius tolerance.toSignedRatio) :
    NativePasses radius := by
  intro center allowed
  let target := biasedMacro center allowed
  refine ⟨target, fun old oldFits band => ⟨all_retained old target, native_coverage target old oldFits, ?_⟩⟩
  intro joint installedFits keeps test listed
  cases List.mem_singleton.mp listed
  have difference := equiv_trans (change_is_difference old target joint installedFits keeps)
    (ratio_sub_congr (QProb.toSignedRatio_congr (new_rate center allowed)) (equiv_refl _))
  have inside := (tagBand_iff center.toSignedRatio (rateOf old) tolerance).mp
    ⟨le_trans band.1 (add_le_add (le_refl _) fits), le_trans band.2 (add_le_add (le_refl _) fits)⟩
  exact ⟨(le_congr (equiv_refl _) difference).mpr inside.1, (le_congr difference (equiv_refl _)).mpr inside.2⟩

private def half : QProb := ⟨1, 2, by decide⟩

theorem native_fails (radius : SignedRatio) (tooWide : ¬ LE radius tolerance.toSignedRatio) :
    ¬ NativePasses radius := by
  intro supplies
  let mid := half.toSignedRatio
  let tol := tolerance.toSignedRatio
  let step := if LE radius mid then radius else mid
  have step_le_radius : LE step radius := by
    unfold step
    split
    · exact le_refl _
    · rename_i beyond
      exact (le_total radius mid).resolve_left beyond
  have step_le_mid : LE step mid := by unfold step; split <;> first | assumption | exact le_refl _
  have large : ¬ LE step tol := by
    unfold step
    split
    · exact tooWide
    · decide
  have enough : LE tol step := (le_total step tol).resolve_left large
  have step_pos : LE zero step := le_trans (by decide : LE zero tol) enough
  let lo := sub mid step
  let hi := add mid step
  have lo_pos : LE zero lo := (zero_le_sub_iff _ _).mpr step_le_mid
  have hi_pos : LE zero hi :=
    (le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add (by decide : LE zero mid) step_pos)
  have lo_le_mid : LE lo mid := (sub_le_iff_le_add _ _ _).mpr
    ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl mid) step_pos))
  have mid_le_hi : LE mid hi :=
    (le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl mid) step_pos)
  have hi_cap : LE hi one := (le_congr (equiv_refl _) (by decide : Equiv (add mid mid) one)).mp
    (add_le_add (le_refl mid) step_le_mid)
  have lo_cap := le_trans lo_le_mid (by decide : LE mid one)
  let low := massProbability lo
  let high := massProbability hi
  have nonnegative (x : SignedRatio) (h : LE zero x) : Nonnegative x := by
    change 0 ≤ x.num
    simpa [le_iff_cross, zero] using h
  have lowValue : Equiv low.toSignedRatio lo := massProbability_spec _ (nonnegative _ lo_pos)
  have highValue : Equiv high.toSignedRatio hi := massProbability_spec _ (nonnegative _ hi_pos)
  have lowOK : QProb.LE low QProb.one := (toSignedRatio_le_iff _ _).mp
    ((le_congr lowValue (equiv_refl _)).mpr lo_cap)
  have highOK : QProb.LE high QProb.one := (toSignedRatio_le_iff _ _).mp
    ((le_congr highValue (equiv_refl _)).mpr hi_cap)
  let lowLaw := biasedOriginal low lowOK
  let highLaw := biasedOriginal high highOK
  have lowLawValue : Equiv (rateOf lowLaw) lo := equiv_trans (QProb.toSignedRatio_congr (old_rate low lowOK)) lowValue
  have highLawValue : Equiv (rateOf highLaw) hi := equiv_trans (QProb.toSignedRatio_congr (old_rate high highOK)) highValue
  have loBand : TagBand mid radius (rateOf lowLaw) := by
    constructor
    · exact (le_congr lowLawValue (equiv_refl _)).mpr (le_trans lo_le_mid (le_trans mid_le_hi
        (add_le_add (le_refl _) step_le_radius)))
    · exact (le_congr (equiv_refl _) (add_congr lowLawValue (equiv_refl _))).mpr
        (le_trans ((le_congr (sub_add_cancel _ _) (equiv_refl _)).mp (le_refl _))
          (add_le_add (le_refl _) step_le_radius))
  have hiBand : TagBand mid radius (rateOf highLaw) := by
    constructor
    · exact (le_congr highLawValue (equiv_refl _)).mpr (add_le_add (le_refl _) step_le_radius)
    · exact (le_congr (equiv_refl _) (add_congr highLawValue (equiv_refl _))).mpr
        (le_trans mid_le_hi ((le_congr (add_zero _) (equiv_refl _)).mp
          (add_le_add (le_refl hi) (le_trans step_pos step_le_radius))))
  obtain ⟨target, accepted⟩ := supplies half (by decide)
  let new := (target.record.probVal newTag).toSignedRatio
  have served (old : Distro original.Cell) (band : TagBand mid radius (rateOf old)) :
      TagBand new tol (rateOf old) := by
    obtain ⟨_, ⟨joint, fitted, keeps⟩, safe⟩ := accepted old (everyOriginalFits old) band
    have within := safe joint fitted keeps tagOne (List.mem_singleton_self _)
    have difference := change_is_difference old target joint fitted keeps
    exact (tagBand_iff _ _ tolerance).mpr
      ⟨(le_congr (equiv_refl _) difference).mp within.1, (le_congr difference (equiv_refl _)).mp within.2⟩
  have new_le_lo := (le_congr (equiv_refl _) (add_congr lowLawValue (equiv_refl _))).mp (served lowLaw loBand).2
  have new_le_mid : LE new mid := le_trans new_le_lo
    ((le_congr (equiv_refl _) (sub_add_cancel _ _)).mp (add_le_add (le_refl lo) enough))
  have hi_le_new := (le_congr highLawValue (equiv_refl _)).mp (served highLaw hiBand).1
  have contradiction : LE (add mid step) (add mid tol) :=
    le_trans hi_le_new (add_le_add new_le_mid (le_refl tol))
  exact large ((add_le_add_right_iff _ _ mid).mp
    ((le_congr (add_comm _ _) (add_comm _ _)).mp contradiction))

theorem native_sharp (radius : SignedRatio) : NativePasses radius ↔ LE radius tolerance.toSignedRatio := by
  refine ⟨?_, native_passes radius⟩
  intro passed
  by_cases within : LE radius tolerance.toSignedRatio
  · exact within
  · exact False.elim (native_fails radius within passed)

theorem quarter_passes : NativePasses tolerance.toSignedRatio := native_passes _ (le_refl _)
theorem eighth_passes : NativePasses (⟨1, 8, by decide⟩ : SignedRatio) := native_passes _ (by decide)
theorem three_eighths_fails : ¬ NativePasses (⟨3, 8, by decide⟩ : SignedRatio) := native_fails _ (by decide)

def endpointOriginal (upper : Bool) : Distro original.Cell :=
  biasedOriginal (if upper then ⟨3, 4, by decide⟩ else tolerance) (by cases upper <;> decide)

/-- At the sharp radius the centered report still admits distinct old
joint laws. Both are served by the half-rate macro from the proof. -/
theorem endpoint_partialIdentification :
    (∀ upper, original.Fits (endpointOriginal upper) ∧
      TagBand half.toSignedRatio tolerance.toSignedRatio (rateOf (endpointOriginal upper))) ∧
    ¬ (endpointOriginal false).SameLaw (endpointOriginal true) := by
  constructor
  · intro upper
    exact ⟨everyOriginalFits _, by cases upper <;> unfold TagBand <;> decide +kernel⟩
  · intro equal
    exact (by decide +kernel : ¬ QProb.Equiv ((endpointOriginal false).record.probVal oldTag)
      ((endpointOriginal true).record.probVal oldTag)) (equal oldTag)

private def task := design.precision protocol tolerance [tagOne]

private theorem center_simplex (center : Fin 2 → SignedRatio) :
    Satisfies task.centerRows center ↔ Simplex center := by
  change Satisfies ((simplexRows 2).map (Inequality.leftBlock 0)) center ↔ Simplex center
  have suffix (row : Inequality 2) : (row.leftBlock 0).Holds center ↔ row.Holds center :=
    row.leftBlock_iff 0 center
  refine Iff.trans ?_ (satisfies_simplex_iff _ _)
  constructor
  · intro rows row listed
    exact (suffix row).mp (rows _ (List.mem_map_of_mem listed))
  · intro rows row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (suffix source).mpr (rows source member)

private theorem center_sum (center : Fin 2 → SignedRatio) (fits : Simplex center) :
    Equiv (add (center 1) (center 0)) one := by
  refine equiv_trans ?_ fits.2
  change Equiv (add (center 1) (center 0))
    (add (scaleInt 1 (center 1)) (add (scaleInt 1 (center 0)) zero))
  exact equiv_symm (add_congr (one_scaleInt _) (equiv_trans (add_congr (one_scaleInt _) (equiv_refl _)) (add_zero _)))

private theorem left_from_sum (a b : SignedRatio) (total : Equiv (add b a) one) : Equiv a (sub one b) :=
  equiv_trans (equiv_symm (add_sub_cancel_left _ _)) (ratio_sub_congr total (equiv_refl _))

private theorem complement_side (a b radius : SignedRatio) :
    LE (sub one a) (add (sub one b) radius) ↔ LE b (add a radius) :=
  (le_congr (add_comm _ _) (equiv_trans (add_assoc _ _ _) (add_comm _ _))).trans
    ((add_le_add_right_iff _ _ _).trans (neg_le_add_iff _ _ _))

private theorem rate_false (old : Distro original.Cell) :
    Equiv (design.exactReading old (0 : Fin 2)) (sub one (rateOf old)) := by
  have reading : design.readings.getD 0 (fun _ => false) = complement oldTag := by
    letI := trial.experiment.labels.decidableEq
    have reads := design.singleCategory_readout trial rfl (0 : Fin 2)
    have label : design.singleCategory trial rfl (0 : Fin 2) = false := by decide
    change design.readings.getD 0 (fun _ => false) = _ at reads
    rw [reads, label]
    funext cell
    have tested : trial.experiment.read original.verdict cell = oldTag cell := rfl
    simp only [Function.comp_apply, tested, complement]
    cases oldTag cell <;> decide
  have balance := old.probVal_complement_balance oldTag
  have total : QProb.Equiv
      (QProb.add (old.record.probVal oldTag) (old.record.probVal (complement oldTag))) QProb.one := by
    exact balance
  have signed := QProb.toSignedRatio_congr total
  rw [QProb.toSignedRatio_add, QProb.toSignedRatio_one] at signed
  change Equiv ((old.record.probVal (design.readings.getD 0 (fun _ => false))).toSignedRatio) _
  rw [reading]
  exact left_from_sum _ _ signed

private theorem rate_true (old : Distro original.Cell) :
    Equiv (design.exactReading old (1 : Fin 2)) (rateOf old) := by
  have reading : design.readings.getD 1 (fun _ => false) = oldTag := by
    letI := trial.experiment.labels.decidableEq
    have reads := design.singleCategory_readout trial rfl (1 : Fin 2)
    have label : design.singleCategory trial rfl (1 : Fin 2) = true := by decide
    change design.readings.getD 1 (fun _ => false) = _ at reads
    rw [reads, label]
    funext cell
    have tested : trial.experiment.read original.verdict cell = oldTag cell := rfl
    simp only [Function.comp_apply, tested]
    cases oldTag cell <;> decide
  change Equiv ((old.record.probVal (design.readings.getD 1 (fun _ => false))).toSignedRatio) _
  rw [reading]
  exact equiv_refl _

private theorem band_class (center : Fin 2 → SignedRatio) (fits : Simplex center)
    (radius : SignedRatio) (old : Distro original.Cell) :
    task.host.InBand center (fun _ => radius) (original.masses old) ↔ TagBand (center 1) radius (rateOf old) := by
  have truth := equiv_trans (equiv_symm (design.readingRows_exact old (1 : Fin 2))) (rate_true old)
  have falsehood := equiv_trans (equiv_symm (design.readingRows_exact old (0 : Fin 2))) (rate_false old)
  have falseCenter := left_from_sum _ _ (center_sum center fits)
  constructor
  · intro inside
    exact ⟨(le_congr truth (equiv_refl _)).mp (inside (1 : Fin 2)).1,
      (neg_le_add_iff _ _ _).mp ((le_congr (neg_congr truth) (equiv_refl _)).mp (inside (1 : Fin 2)).2)⟩
  · intro band i
    have index : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
      have h : i.val < 2 := i.isLt
      by_cases z : i.val = 0
      · exact Or.inl (Fin.ext z)
      · exact Or.inr (Fin.ext (by change i.val = 1; omega))
    rcases index with rfl | rfl
    · have lo := (complement_side _ _ _).mpr band.2
      have hi := (complement_side _ _ _).mpr band.1
      exact ⟨(le_congr falsehood (add_congr falseCenter (equiv_refl _))).mpr lo,
        (neg_le_add_iff _ _ _).mpr ((le_congr falseCenter (add_congr falsehood (equiv_refl _))).mpr hi)⟩
    · exact ⟨(le_congr truth (equiv_refl _)).mpr band.1,
        (le_congr (neg_congr truth) (equiv_refl _)).mpr ((neg_le_add_iff _ _ _).mpr band.2)⟩

private theorem band_congr (center : Fin 2 → SignedRatio) (radius : SignedRatio)
    (p p' : Fin original.problem.cells.length → SignedRatio) (equal : ∀ i, Equiv (p i) (p' i)) :
    task.host.InBand center (fun _ => radius) p → task.host.InBand center (fun _ => radius) p' := by
  intro reads i
  have same := dot_congr _ (task.host.readings i) _ _ equal
  exact ⟨(le_congr same (equiv_refl _)).mp (reads i).1, (le_congr (neg_congr same) (equiv_refl _)).mp (reads i).2⟩

private theorem compare_center {c d : SignedRatio} (same : Equiv c d) (radius rate : SignedRatio) :
    TagBand c radius rate ↔ TagBand d radius rate :=
  and_congr (le_congr (equiv_refl _) (add_congr same (equiv_refl _))) (le_congr same (equiv_refl _))

/-- The native proof characterizes the actual compiled design decision.
The false-category band is redundant because both two-cell laws sum to
one, while the possible macro and coupling vectors retain both cells. -/
theorem compiled_sharp (radius : SignedRatio) (nonnegative : LE zero radius) :
    task.Passes radius ↔ LE radius tolerance.toSignedRatio := by
  have transfers : task.Passes radius ↔ NativePasses radius := by
    constructor
    · intro passes center allowed
      let ref := biasedOriginal center allowed
      let recorded := design.exactReading ref
      have domain := design.exactReading_center protocol tolerance [tagOne] ref
      have simplex := (center_simplex _).mp domain
      have seen : task.host.Sees recorded (original.masses ref) := design.readingRows_exact ref
      have covered := HostDesignProblem.InBand.widen _
        ((task.host.inBand_zero _ _).mpr seen) (fun _ => nonnegative)
      have compatible : ∃ point, Satisfies task.host.original point ∧
          task.host.InBand recorded (fun _ => radius) point :=
        ⟨original.masses ref, original.masses_fit ref (everyOriginalFits ref), covered⟩
      obtain ⟨target, works⟩ := (design.exists_servesClass_iff protocol tolerance [tagOne] _ (band_congr recorded radius)).mp
        (passes recorded domain compatible)
      have centerValue := equiv_trans (rate_true ref) (QProb.toSignedRatio_congr (old_rate center allowed))
      exact ⟨target, fun old fits band => works old fits ((band_class _ simplex _ old).mpr
        ((compare_center centerValue _ _).mpr band))⟩
    · intro passes center domain _
      have simplex := (center_simplex center).mp domain
      let rate := massProbability (center (1 : Fin 2))
      have rateValue := massProbability_spec (center (1 : Fin 2)) (simplex.1 1)
      have other : LE zero (center (0 : Fin 2)) := (le_iff_cross _ _).mpr
        (by simpa [zero, Nonnegative] using simplex.1 0)
      have trueCap : LE (center (1 : Fin 2)) one :=
        (le_congr (add_zero _) (center_sum _ simplex)).mp (add_le_add (le_refl _) other)
      have allowed : QProb.LE rate QProb.one :=
        (toSignedRatio_le_iff _ _).mp ((le_congr rateValue (equiv_refl _)).mpr trueCap)
      obtain ⟨target, works⟩ := passes rate allowed
      exact (design.exists_servesClass_iff protocol tolerance [tagOne] _ (band_congr center radius)).mpr
        ⟨target, fun old fits inside => works old fits ((compare_center rateValue _ _).mpr
          ((band_class _ simplex _ old).mp inside))⟩
  exact transfers.trans (native_sharp radius)

theorem compiled_quarter_passes : task.Passes tolerance.toSignedRatio :=
  (compiled_sharp _ (by decide)).mpr (le_refl _)

theorem compiled_eighth_passes : task.Passes (⟨1, 8, by decide⟩ : SignedRatio) :=
  (compiled_sharp _ (by decide)).mpr (by decide)

theorem compiled_three_eighths_fails :
    ¬ task.Passes (⟨3, 8, by decide⟩ : SignedRatio) :=
  fun passes => (by decide : ¬ LE (⟨3, 8, by decide⟩ : SignedRatio) tolerance.toSignedRatio)
    ((compiled_sharp _ (by decide)).mp passes)

private theorem value_is_quarter (sharp : task.SharpThreshold) : Equiv sharp.value tolerance.toSignedRatio := by
  let q := tolerance.toSignedRatio
  let top := sharp.value
  let middle := divideNat (add top q) 2 (by decide)
  have twice (r : SignedRatio) : Equiv (scaleInt 2 r) (add r r) :=
    equiv_trans (scaleInt_add_factor 1 1 r) (add_congr (one_scaleInt _) (one_scaleInt _))
  have bound : LE q top := sharp.upperBound q ⟨by decide, by decide⟩ compiled_quarter_passes
  refine equiv_of_le_of_le ?_ bound
  by_cases capped : LE top q
  · exact capped
  · have below : ¬ LE top middle := fun order => capped ((add_le_add_right_iff _ _ top).mp
      ((le_congr (twice top) (add_comm _ _)).mp ((scaleInt_divide_le_iff 2 (by decide) _ _).mpr order)))
    have above : ¬ LE middle q := fun order => capped ((add_le_add_right_iff _ _ q).mp
      ((le_congr (equiv_refl _) (twice q)).mp ((le_scaleInt_iff_divide_le 2 (by decide) _ _).mpr order)))
    have within : HostPrecisionProblem.Radius middle := ⟨le_trans (by decide : LE zero q)
      ((le_total middle q).resolve_left above), le_trans ((le_total top middle).resolve_left below) sharp.within.2⟩
    exact False.elim (above ((compiled_sharp middle within.1).mp (sharp.passesBelow middle within below)))

set_option maxHeartbeats 600000 in
/-- Identify what the actual checker returns without executing the
potentially expensive symbolic elimination on this example. -/
theorem threshold_is_closed_quarter :
    match threshold with
    | .verified _ _ (.positive sharp _ (.passes _)) => Equiv sharp.value tolerance.toSignedRatio
    | _ => False := by
  unfold threshold
  cases design.checkPrecision protocol tolerance [tagOne] with
  | invalid excludes => exact excludes (by decide)
  | incompatiblePorts excludes => exact excludes (by decide)
  | verified _ _ result =>
    cases result with
    | inconsistent excludes =>
      let ref := biasedOriginal half (by decide)
      exact excludes (original.masses ref) (original.masses_fit ref (everyOriginalFits ref))
    | zeroFails center valid witness fits reads excludes =>
      have passes := (compiled_sharp zero (le_refl _)).mpr (by decide)
      obtain ⟨target, serves⟩ := passes center valid ⟨witness, fits, reads⟩
      exact excludes target serves
    | zeroOnly _ excludes =>
      exact excludes tolerance.toSignedRatio ⟨by decide, by decide⟩ (by decide) compiled_quarter_passes
    | positive sharp _ endpoint =>
      have value := value_is_quarter sharp
      cases endpoint with
      | passes _ => exact value
      | fails center valid witness fits reads excludes =>
        have passes := (compiled_sharp sharp.value sharp.within.1).mpr
          ((le_congr value (equiv_refl _)).mpr (le_refl _))
        obtain ⟨target, serves⟩ := passes center valid ⟨witness, fits, reads⟩
        exact excludes target serves

def cohort : IIDCount.Design := IIDCount.Design.atPrecision tolerance (by decide) 256 (by decide)

/-- For the binary trial, 1024 units and a count radius of 256 give a
failure bound of 1/32, below the declared one-in-twenty budget. -/
def quarterCohortGuarantee :=
  design.fixedCohortGuarantee trial rfl cohort protocol tolerance [tagOne]
    (by decide) (by decide) tolerance.toSignedRatio
    (by decide) compiled_quarter_passes (⟨1, 20, by decide⟩ : QProb) (by decide)

def repeatedPair : BeforeTrial (BeforeRun Bool Bool Bool Bool Bool Bool Unit 1 1) :=
  ⟨2, .paired tagOne tagOne⟩

def mixedDesign : ObservationDesign installed :=
  ⟨[trial, repeatedPair], by decide, 2⟩

/-- The two off-diagonal paired categories have positive report centers,
although a repeat read on the same unit can only join equal tags. -/
def offImageCenter : mixedDesign.Answer := fun i =>
  if i.val < 2 then ⟨1, 2, by decide⟩
  else if i.val = 2 ∨ i.val = 5 then ⟨3, 8, by decide⟩
  else ⟨1, 8, by decide⟩

theorem offImageCenter_unattainable (old : Distro original.Cell) :
    ¬ (∀ i, Equiv (mixedDesign.exactReading old i) (offImageCenter i)) := by
  intro agrees
  let offDiagonal : Fin mixedDesign.readings.length := ⟨3, by decide⟩
  have impossibleCell : mixedDesign.readings.getD offDiagonal.val (fun _ => false) = bottomEvent := by
    funext unit
    rcases unit with ⟨⟨⟩, ⟨table, tag⟩, ⟨⟩⟩
    cases tag <;> rfl
  have reported := agrees offDiagonal
  rw [ObservationDesign.exactReading, impossibleCell] at reported
  have impossible := equiv_trans (equiv_symm (QProb.toSignedRatio_congr old.record.probVal_false)) reported
  exact (by decide : ¬ Equiv zero (offImageCenter offDiagonal)) impossible

def mixedBand :=
  mixedDesign.synthesizeBand protocol tolerance [tagOne] offImageCenter ⟨1, 8, by decide⟩

def exactBand :=
  design.synthesizeBand protocol tolerance [tagOne] (design.exactReading (Distro.pointMass (oldCell false))) zero

#guard match mixedBand with
  | .checked domain width (.synthesized _) =>
      let ledger := mixedDesign.bandEvidence protocol tolerance [tagOne] offImageCenter
        ⟨1, 8, by decide⟩ domain width.1
      ledger.entries.length == 2 &&
        (ledger.entries.map fun entry => entry.experiment.labels.card) == [2, 4]
  | _ => false
#guard match exactBand with
  | .checked _ _ (.synthesized _) => true
  | _ => false
#guard match mixedDesign.synthesizeBand protocol tolerance [tagOne] offImageCenter zero with
  | .checked _ _ (.inconsistent _) => true
  | _ => false
#guard match design.synthesizeBand protocol tolerance [tagOne] (fun _ => zero) zero with
  | .invalidCenter _ => true
  | _ => false
#guard match design.synthesizeBand protocol tolerance [tagOne] (fun _ => zero) (neg one) with
  | .invalidRadius _ => true
  | _ => false

end Thesis.Examples.WholeHostPrecision
