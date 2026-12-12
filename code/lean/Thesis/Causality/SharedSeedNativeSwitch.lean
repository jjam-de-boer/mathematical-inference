import Thesis.Causality.Model
import Thesis.Probability.Distros.SharedSeedInterventions
import Thesis.Probability.FiniteProductExtensional

/-!
# Structural realization of a shared-seed switch protocol

There is one recorded switch at index zero. A directed arrow from the
switch is present precisely for a responsive child. Latent root `n`
is the common seed and each output has one additional private root,
containing a table of Boolean pairs indexed by the finite seed alphabet.
Only the chosen entry in each private table is read. Such tables realize
all the rational rows while using one fixed product prior for both
hard settings. A choice of the private tables' across-setting coupling
is part of this realization, with no counterfactual identification claim.
-/

namespace Thesis.Causality.SharedSeedSwitch

open Probability Probability.Distros FiniteProduct FiniteProbRecord
open SharedSeedAcceptance SharedSeedAcceptance.Interventions

variable {m n : Nat}

def nativeSignature (model : Model (Fin m) n) : ObservedSignature where
  count := n + 1
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ x => by cases x <;> decide
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun parent child => decide (parent = 0) && Fin.cases false model.canRead child
  directed_earlier := by
    intro parent child edge
    have origin := of_decide_eq_true (Bool.and_eq_true_iff.mp edge).1
    subst parent
    refine Fin.cases ?_ (fun _ _ => Nat.zero_lt_succ _) child edge
    intro impossible
    cases impossible

private abbrev Table (m : Nat) := Fin m → Bool × Bool

private def tableValues (m : Nat) : List (Table m) :=
  enumeration m (fun _ => Bool × Bool)
    (fun _ => [(false, false), (false, true), (true, false), (true, true)])

private theorem table_complete (t : Table m) : t ∈ tableValues m :=
  enumeration_complete _ _ _
    (fun _ value => by
      rcases value with ⟨x, y⟩
      cases x <;> cases y <;> simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, and_false, and_true, or_true, true_or, false_or]) t

private def tableFactors (model : Model (Fin m) n) (i : Fin n) (seed : Fin m) :
    FiniteProbRecord (Bool × Bool) :=
  (bitLaw (model.chance seed i false) ((model.atSetting false).bounded seed i)).record.product
    (bitLaw (model.chance seed i true) ((model.atSetting true).bounded seed i)).record

private def privateTable (model : Model (Fin m) n) (i : Fin n) : FiniteProbRecord (Table m) :=
  record m (fun _ => Bool × Bool) (tableFactors model i)

-- Use the constructive split already used by the finite product prior.
-- The computation rules hold in `Sort`, including for type-valued rows.
private theorem snocCases_last {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (initial : (i : Fin n) → motive i.castSucc) :
    snocCases last initial (Fin.last n) = last := by
  unfold snocCases
  have notEarlier : ¬ (Fin.last n).val < n := Nat.lt_irrefl n
  rw [dif_neg notEarlier]

private theorem snocCases_castSucc {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (initial : (i : Fin n) → motive i.castSucc) (i : Fin n) :
    snocCases last initial i.castSucc = initial i := by
  unfold snocCases
  have beforeLast : i.castSucc.val < n := i.isLt
  rw [dif_pos beforeLast]
  let earlier : Fin n := ⟨i.castSucc.val, beforeLast⟩
  have equal : earlier = i := Fin.ext rfl
  cases equal
  rfl

private def nativeValue (m n : Nat) : Fin (n + 1) → Type :=
  snocCases (Fin m) (fun _ => Table m)

private theorem nativeSeedType (m n : Nat) : nativeValue m n (Fin.last n) = Fin m :=
  snocCases_last ..

private theorem nativeTableType (m n : Nat) (i : Fin n) : nativeValue m n i.castSucc = Table m :=
  snocCases_castSucc ..

private def typedValues {V W : Type} (same : V = W) (values : List W) : List V :=
  cast (congrArg List same.symm) values

private theorem typedValues_complete {V W : Type} (same : V = W) (values : List W)
    (complete : ∀ w, w ∈ values) (v : V) : v ∈ typedValues same values := by
  cases same
  exact complete v

private def nativeValues (m n : Nat) : (i : Fin (n + 1)) → List (nativeValue m n i) :=
  snocCases (motive := fun i => List (nativeValue m n i))
    (typedValues (nativeSeedType m n) (List.finRange m))
    (fun i => typedValues (nativeTableType m n i) (tableValues m))

private def nativeLatent (model : Model (Fin m) n) : LatentExtension (nativeSignature model) where
  count := n + 1
  Value := nativeValue m n
  valueEnumeration := nativeValues m n
  value_complete := by
    intro index
    refine snocCases (motive := fun i => ∀ value, value ∈ nativeValues m n i) ?_ (fun i => ?_) index
    · intro value
      change value ∈ nativeValues m n (Fin.last n)
      rw [nativeValues, snocCases_last]
      exact typedValues_complete _ _ List.mem_finRange value
    · intro value
      change value ∈ nativeValues m n i.castSucc
      rw [nativeValues, snocCases_castSucc]
      exact typedValues_complete _ _ table_complete value
  valueDecidableEq := snocCases (motive := fun i => DecidableEq (nativeValue m n i))
    (cast (congrArg DecidableEq (nativeSeedType m n).symm) (inferInstance : DecidableEq (Fin m)))
    (fun i => cast (congrArg DecidableEq (nativeTableType m n i).symm)
      (assignmentDecidableEq m (fun _ => Bool × Bool) (fun _ => inferInstance)))
  incident := fun latent child => Fin.cases false
    (fun i => decide (latent = Fin.last n ∨ latent = i.castSucc)) child

private def latentFactor (model : Model (Fin m) n) (index : Fin (n + 1)) :
    FiniteProbRecord ((nativeLatent model).Value index) :=
  snocCases (motive := fun i => FiniteProbRecord ((nativeLatent model).Value i))
    (cast (congrArg FiniteProbRecord (nativeSeedType m n).symm) model.seed.record)
    (fun i => cast (congrArg FiniteProbRecord (nativeTableType m n i).symm) (privateTable model i))
    index

private def chosenTable (model : Model (Fin m) n) (i : Fin n)
    (inputs : (nativeLatent model).Inputs i.succ) : Table m := by
  have connects : (nativeLatent model).incident i.castSucc i.succ = true := by
    change decide (i.castSucc = Fin.last n ∨ i.castSucc = i.castSucc) = true
    exact decide_eq_true (Or.inr rfl)
  simpa only [nativeLatent, nativeValue, snocCases_castSucc] using inputs i.castSucc connects

private def chosenSeed (model : Model (Fin m) n) (i : Fin n)
    (inputs : (nativeLatent model).Inputs i.succ) : Fin m := by
  have connects : (nativeLatent model).incident (Fin.last n) i.succ = true := by
    change decide (Fin.last n = Fin.last n ∨ Fin.last n = i.castSucc) = true
    exact decide_eq_true (Or.inl rfl)
  simpa only [nativeLatent, nativeValue, snocCases_last] using inputs (Fin.last n) connects

private def nativeOutput (model : Model (Fin m) n) (i : Fin n)
    (parents : (nativeSignature model).ParentValues i.succ)
    (sources : (nativeLatent model).Inputs i.succ) : Bool :=
  let pair := chosenTable model i sources (chosenSeed model i sources)
  if responsive : model.canRead i = true then
    let actual : Bool := parents (0 : Fin (n + 1)) (by
      change (decide ((0 : Fin (n + 1)) = 0) && model.canRead i) = true
      simp only [decide_true, Bool.true_and, responsive])
    if actual then pair.2 else pair.1
  else pair.1

/-- The structural SCM evaluates each output under the actual forced value
of its parent switch. The generative prior is independent across latent
roots and is the same prior used under observation as under hard setting. -/
def native (model : Model (Fin m) n) : FiniteLatentSCM (nativeSignature model) where
  latent := nativeLatent model
  factor := latentFactor model
  prior := record (n + 1) _ (latentFactor model)
  product_law := record_rectangular_probVal (n + 1) _ (latentFactor model)
  mechanism := Fin.cases (motive := fun i => (nativeSignature model).ParentValues i →
    (nativeLatent model).Inputs i → Bool) (fun _ _ => false) (nativeOutput model)

/-- Hard-set only the switch. No output equation is overridden. -/
def setting (model : Model (Fin m) n) (value : Bool) :
    (i : Fin (nativeSignature model).count) → Option ((nativeSignature model).Value i) :=
  Fin.cases (some value) (fun _ => none)

def nativeProposal (model : Model (Fin m) n) (value : Bool) : FiniteProbRecord (Word n) :=
  ((native model).interventionalDist (setting model value)).map (fun observed i => observed i.succ)

/-- Native edge presence agrees exactly with the given ability to read the
switch. In the fixed regime the typed parent access cannot read it. -/
theorem native_reads_switch (model : Model (Fin m) n) (i : Fin n) :
    (nativeSignature model).directed (0 : Fin (n + 1)) i.succ = model.canRead i := by
  simp only [nativeSignature, decide_true, Bool.true_and, Fin.cases_succ]

local instance nativeWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def unitSeed (model : Model (Fin m) n) (unit : (native model).latent.Assignment) : Fin m :=
  cast (nativeSeedType m n) (unit (Fin.last n))

private def unitTable (model : Model (Fin m) n) (unit : (native model).latent.Assignment) (i : Fin n) : Table m :=
  cast (nativeTableType m n i) (unit i.castSucc)

private def readPair (setting : Bool) (pair : Bool × Bool) : Bool := if setting then pair.2 else pair.1

private theorem output_under_setting (model : Model (Fin m) n) (value : Bool)
    (unit : (native model).latent.Assignment) (i : Fin n) :
    (native model).evalUnder (setting model value) unit i.succ =
      readPair (value && model.canRead i) (unitTable model unit i (unitSeed model unit)) := by
  have actual : (native model).evalUnder (setting model value) unit (0 : Fin (n + 1)) = value :=
    (native model).evalUnder_effectiveness (setting model value) unit (0 : Fin (n + 1)) value rfl
  change (native model).evalNodeUnder (setting model value) unit i.succ = _
  rw [FiniteLatentSCM.evalNodeUnder_unforced _ _ _ _ (Fin.cases_succ ..)]
  simp only [native, Fin.cases_succ]
  change (if responsive : model.canRead i = true then
    readPair ((native model).evalUnder (setting model value) unit (0 : Fin (n + 1)))
      (unitTable model unit i (unitSeed model unit))
    else (unitTable model unit i (unitSeed model unit)).1) = _
  rw [actual]
  cases model.canRead i <;> simp only [Bool.false_eq_true, dite_false, dif_pos,
    readPair, Bool.and_false, Bool.and_true, if_false]

private theorem probability_cast {V W : Type} (same : V = W) (law : FiniteProbRecord W) (event : Event W) :
    QProb.Equiv ((cast (congrArg FiniteProbRecord same.symm) law).probVal
      (fun x => event (cast same x))) (law.probVal event) := by
  cases same
  exact QProb.equiv_refl _

private theorem table_read_pmf (model : Model (Fin m) n) (s : Bool) (i : Fin n) (z : Fin m) (b : Bool) :
    QProb.Equiv ((privateTable model i).probVal
      (fun t => singletonEvent b (readPair (s && model.canRead i) (t z))))
      ((bitLaw ((model.atSetting s).chance z i) ((model.atSetting s).bounded z i)).pmf b) := by
  have coord := record_coordinate_probVal m (Bool × Bool) (tableFactors model i) z
    (fun p => singletonEvent b (readPair (s && model.canRead i) p))
  let first := (bitLaw (model.chance z i false) ((model.atSetting false).bounded z i)).record
  let second := (bitLaw (model.chance z i true) ((model.atSetting true).bounded z i)).record
  have useFirst : QProb.Equiv ((first.product second).probVal (fun p => singletonEvent b p.1))
      (first.probVal (singletonEvent b)) :=
    QProb.equiv_trans (by simpa only [topEvent, Bool.and_true] using
        first.product_probVal second (singletonEvent b) topEvent)
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) second.normalization) (QProb.mul_one _))
  have useSecond : QProb.Equiv ((first.product second).probVal (fun p => singletonEvent b p.2))
      (second.probVal (singletonEvent b)) :=
    QProb.equiv_trans (by simpa only [topEvent, Bool.true_and] using
        first.product_probVal second topEvent (singletonEvent b))
      (QProb.equiv_trans (QProb.mul_congr first.normalization (QProb.equiv_refl _)) (QProb.one_mul _))
  apply QProb.equiv_trans coord
  by_cases allowed : model.canRead i = true
  · cases s
    · exact useFirst
    · simpa only [allowed, Bool.and_true, readPair, if_true, tableFactors] using useSecond
  · have fixed := Bool.eq_false_iff.mpr allowed
    have same := model.chance_of_fixed i fixed s z
    have zero := model.chance_of_fixed i fixed false z
    have sameChance : (model.atSetting s).chance z i = model.chance z i false := same.trans zero.symm
    have equalLaw : (bitLaw ((model.atSetting s).chance z i) ((model.atSetting s).bounded z i)).record = first := by
      let p := model.chance z i false
      change (bitLaw ((model.atSetting s).chance z i) _).record = (bitLaw p _).record
      have probabilities : (⟨(model.atSetting s).chance z i, (model.atSetting s).bounded z i⟩ :
          { q : QProb // QProb.LE q QProb.one }) = ⟨p, (model.atSetting false).bounded z i⟩ :=
        Subtype.ext sameChance
      exact congrArg (fun q : { q : QProb // QProb.LE q QProb.one } => (bitLaw q.val q.property).record)
        probabilities
    change QProb.Equiv ((tableFactors model i z).probVal _) ((bitLaw _ _).record.probVal _)
    rw [equalLaw]
    simpa only [fixed, Bool.and_false, readPair, Bool.false_eq_true, if_false, tableFactors] using useFirst

private def nativeTagged (model : Model (Fin m) n) (s : Bool) : FiniteProbRecord (Fin m × Word n) :=
  (native model).prior.map (fun unit => (unitSeed model unit, fun i => (native model).evalUnder (setting model s) unit i.succ))

private def bitsAndSeedEvents (model : Model (Fin m) n) (s : Bool) (z : Fin m) (word : Word n) :
    (j : Fin (n + 1)) → Event ((nativeLatent model).Value j) :=
  snocCases (motive := fun j => Event ((nativeLatent model).Value j))
    (fun seed => singletonEvent z (cast (nativeSeedType m n) seed))
    (fun i table => singletonEvent (word i)
      (readPair (s && model.canRead i) (cast (nativeTableType m n i) table z)))

private theorem rectangular_tag (model : Model (Fin m) n) (s : Bool) (z : Fin m) (w : Word n)
    (unit : (native model).latent.Assignment) :
    ((native model).latent.rectangularEvent (bitsAndSeedEvents model s z w) unit) =
      singletonEvent (z, w) (unitSeed model unit, fun i => (native model).evalUnder (setting model s) unit i.succ) := by
  apply Bool.eq_iff_iff.mpr
  rw [LatentExtension.rectangularEvent, rectangularEvent_eq_true_iff]
  simp only [singletonEvent, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · intro test
    have seedTest := test (Fin.last n)
    rw [bitsAndSeedEvents, snocCases_last] at seedTest
    have seed : unitSeed model unit = z := of_decide_eq_true seedTest
    refine ⟨seed, funext (fun i => ?_)⟩
    rw [output_under_setting, seed]
    have bitTest := test i.castSucc
    rw [bitsAndSeedEvents, snocCases_castSucc] at bitTest
    simpa only [singletonEvent, decide_eq_true_eq, unitTable] using bitTest
  · rintro ⟨seed, word⟩ j
    refine snocCases (motive := fun j => bitsAndSeedEvents model s z w j (unit j) = true)
      ?_ (fun i => ?_) j
    · change bitsAndSeedEvents model s z w (Fin.last n) (unit (Fin.last n)) = true
      rw [bitsAndSeedEvents, snocCases_last]
      exact decide_eq_true seed
    · change bitsAndSeedEvents model s z w i.castSucc (unit i.castSucc) = true
      rw [bitsAndSeedEvents, snocCases_castSucc]
      apply decide_eq_true
      change readPair (s && model.canRead i) (unitTable model unit i z) = w i
      rw [← seed, ← output_under_setting model s unit i]
      exact congrFun word i

private theorem nativeTagged_pmf (model : Model (Fin m) n) (s : Bool) (z : Fin m) (w : Word n) :
    QProb.Equiv ((⟨nativeTagged model s⟩ : Distro (Fin m × Word n)).pmf (z, w))
      (QProb.mul (model.seed.pmf z) (((model.atSetting s).component z).probVal (singletonEvent w))) := by
  let events := bitsAndSeedEvents model s z w
  let factors := (native model).factor
  let prior := (native model).prior
  have seedLaw : QProb.Equiv ((factors (Fin.last n)).probVal (events (Fin.last n))) (model.seed.pmf z) := by
    change QProb.Equiv ((latentFactor model (Fin.last n)).probVal (bitsAndSeedEvents model s z w (Fin.last n))) _
    rw [latentFactor, snocCases_last, bitsAndSeedEvents, snocCases_last]
    exact probability_cast (nativeSeedType m n) model.seed.record (singletonEvent z)
  have tablesLaw (i : Fin n) :
      QProb.Equiv ((factors i.castSucc).probVal (events i.castSucc))
        ((bitLaw ((model.atSetting s).chance z i) ((model.atSetting s).bounded z i)).pmf (w i)) := by
    change QProb.Equiv ((latentFactor model i.castSucc).probVal (bitsAndSeedEvents model s z w i.castSucc)) _
    rw [latentFactor, snocCases_castSucc, bitsAndSeedEvents, snocCases_castSucc]
    exact QProb.equiv_trans (probability_cast (nativeTableType m n i) (privateTable model i)
      (fun table => singletonEvent (w i) (readPair (s && model.canRead i) (table z))))
      (table_read_pmf model s i z (w i))
  refine QProb.equiv_trans (prior.map_probVal _ _) ?_
  refine QProb.equiv_trans (prior.probVal_congr _ _ (fun unit => (rectangular_tag model s z w unit).symm)) ?_
  refine QProb.equiv_trans ((native model).product_law events) ?_
  change QProb.Equiv (QProb.mul ((factors (Fin.last n)).probVal (events (Fin.last n)))
    (qProduct n (fun i => (factors i.castSucc).probVal (events i.castSucc)))) _
  exact QProb.mul_congr seedLaw (QProb.equiv_trans (qProduct_congr n tablesLaw)
    (QProb.equiv_symm ((model.atSetting s).component_word z w)))

private theorem tagged_pmf (model : Model (Fin m) n) (s : Bool) (z : Fin m) (w : Word n) :
    QProb.Equiv ((⟨(model.atSetting s).tagged⟩ : Distro (Fin m × Word n)).pmf (z, w))
      (QProb.mul (model.seed.pmf z) (((model.atSetting s).component z).probVal (singletonEvent w))) := by
  let experiment := model.atSetting s
  let pairEvent : Event (Fin m × Word n) := fun pair => singletonEvent z pair.1 && singletonEvent w pair.2
  have split : singletonEvent (z,w) = pairEvent := by
    funext pair
    rcases pair with ⟨left, right⟩
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, pairEvent, Bool.and_eq_true_iff, decide_eq_true_eq, Prod.mk.injEq]
  change QProb.Equiv (experiment.tagged.probVal (singletonEvent (z,w))) _
  rw [split]
  by_cases listed : z ∈ model.grid.cells
  · exact experiment.tagged_seed_event z listed (singletonEvent w)
  · have zero := model.seed.pmf_zero_of_almostSure_ne z (fun atom mem live eq => listed (eq ▸ model.support atom mem live))
    have taggedZero := QProb.equiv_trans (experiment.tagged_seed_marginal (singletonEvent z)) zero
    have approach : QProb.LE (experiment.tagged.probVal pairEvent) QProb.zero :=
      QProb.le_congr (QProb.equiv_refl _) taggedZero
        (experiment.tagged.probVal_mono _ _ (fun _ included => (Bool.and_eq_true_iff.mp included).1))
    exact QProb.equiv_trans (Nat.le_antisymm approach (QProb.zero_le _))
      (QProb.equiv_symm (QProb.equiv_trans (QProb.mul_congr zero (QProb.equiv_refl _)) (by simp only [QProb.Equiv, QProb.zero, QProb.mul, Nat.zero_mul])))

/-- The probability record under the native hard setting agrees on every
output event with the shared-seed product-mixture protocol. The proof
compares the joint seed and output singletons first, preserving null
seed labels as well as deterministic and noisy branches. -/
theorem nativeProposal_sameLaw (model : Model (Fin m) n) (s : Bool) :
    (⟨nativeProposal model s⟩ : Distro (Word n)).SameLaw ⟨(model.atSetting s).proposal⟩ := by
  have sameTagged : (⟨nativeTagged model s⟩ : Distro (Fin m × Word n)).SameLaw
      ⟨(model.atSetting s).tagged⟩ := by
    apply Distro.sameLaw_of_pmf
    rintro ⟨z, w⟩
    exact QProb.equiv_trans (nativeTagged_pmf model s z w) (QProb.equiv_symm (tagged_pmf model s z w))
  intro event
  refine QProb.equiv_trans (((native model).interventionalDist (setting model s)).map_probVal _ event) ?_
  refine QProb.equiv_trans ((native model).prior.map_probVal _ _) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (((native model).prior).map_probVal
    (fun unit => (unitSeed model unit, fun i => (native model).evalUnder (setting model s) unit i.succ))
    (fun pair => event pair.2))) ?_
  exact QProb.equiv_trans (sameTagged (fun pair => event pair.2)) ((model.atSetting s).tagged_output event)

private theorem sameLaw_conditioned {A : Type u} (left right : FiniteProbRecord A)
    (same : (⟨left⟩ : Distro A).SameLaw ⟨right⟩) (evidence : Event A)
    (first : left.EventPositive evidence) (second : right.EventPositive evidence) :
    (⟨left.conditionOn evidence first⟩ : Distro A).SameLaw ⟨right.conditionOn evidence second⟩ := by
  intro event
  exact QProb.equiv_trans (left.conditionOn_probVal evidence event first)
    (QProb.equiv_trans (QProb.div_congr (same (fun x => evidence x && event x)) (same evidence) first second)
      (QProb.equiv_symm (right.conditionOn_probVal evidence event second)))

namespace Parity

open Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.Parity

/-- The benchmark stated on actual SCM hard-intervention records. Evidence
is checked separately in each setting. Its absence cannot supply a row. -/
structure NativeFits (model : Model (Fin m) 3) (epsilon : QProb) : Prop where
  supported : ∀ s, (nativeProposal model s).EventPositive accept
  row : ∀ s, (⟨(nativeProposal model s).conditionOn accept (supported s)⟩ : Distro (Word 3)).SameLaw
    (targetRows s)
  reject : ∀ s, QProb.LE ((nativeProposal model s).probVal (complement accept)) epsilon

/-- Native execution and the product-mixture method specify the same
feasible laws, with checked transport of both conditioning supports. -/
theorem nativeFits_iff (model : Model (Fin m) 3) (epsilon : QProb) :
    NativeFits model epsilon ↔ Fits model epsilon := by
  constructor
  · intro nativeFit
    have supported (s : Bool) : (model.atSetting s).proposal.EventPositive accept :=
      (QProb.equiv_num_pos_iff (nativeProposal_sameLaw model s accept)).mp (nativeFit.supported s)
    refine ⟨supported, ?_, fun s => QProb.le_congr (nativeProposal_sameLaw model s (complement accept))
      (QProb.equiv_refl _) (nativeFit.reject s)⟩
    intro s event
    exact QProb.equiv_trans (QProb.equiv_symm (sameLaw_conditioned _ _ (nativeProposal_sameLaw model s)
      accept (nativeFit.supported s) (supported s) event)) (nativeFit.row s event)
  · intro fit
    have supported (s : Bool) : (nativeProposal model s).EventPositive accept :=
      (QProb.equiv_num_pos_iff (nativeProposal_sameLaw model s accept)).mpr (fit.supported s)
    refine ⟨supported, ?_, fun s => QProb.le_congr (QProb.equiv_symm (nativeProposal_sameLaw model s (complement accept)))
      (QProb.equiv_refl _) (fit.reject s)⟩
    intro s event
    exact QProb.equiv_trans (sameLaw_conditioned _ _ (nativeProposal_sameLaw model s)
      accept (supported s) (fit.supported s) event) (fit.row s event)

/-- At certain acceptance all rational native protocols in this model
class pay at least `3/2` bits. The fully responsive rational witness
attains the bound. -/
theorem native_responsive_certain :
    (∀ m (model : Model (Fin m) 3), NativeFits model QProb.zero →
      ExactLog.LE (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) model.cost) ∧
      NativeFits (responsiveWitness false) QProb.zero ∧
      ExactLog.Equiv (responsiveWitness false).cost (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) := by
  exact ⟨fun _ model fit => responsive_certain_lower model ((nativeFits_iff _ _).mp fit),
    (nativeFits_iff _ _).mpr (responsiveWitness_fits false), responsiveWitness_cost false⟩

/-- Removing the arrow from the switch to the first bit changes the sharp
certain cost to two bits. The conclusion uses the exact parent-access
restriction of the structural signature. -/
theorem native_restricted_certain :
    (∀ m (model : Model (Fin m) 3), (nativeSignature model).directed (0 : Fin 4) (0 : Fin 3).succ = false →
      NativeFits model QProb.zero → ExactLog.LE (ExactLog.ofSignedRatio ⟨2, 1, by decide⟩) model.cost) ∧
    ((nativeSignature restrictedWitness).directed (0 : Fin 4) (0 : Fin 3).succ = false) ∧
    NativeFits restrictedWitness QProb.zero ∧
    ExactLog.Equiv restrictedWitness.cost (ExactLog.ofSignedRatio ⟨2, 1, by decide⟩) := by
  exact ⟨fun _ model missing fit =>
    restricted_certain model ((native_reads_switch model 0).symm.trans missing) ((nativeFits_iff _ _).mp fit),
    (native_reads_switch restrictedWitness 0).trans restrictedWitness_fixed,
    (nativeFits_iff _ _).mpr restrictedWitness_fits, restrictedWitness_cost⟩

/-- The first-bit restriction retains a quantitative entropy cost
throughout the permitted rejection interval in the native SCM. -/
theorem native_restricted_near_certain (model : Model (Fin m) 3)
    (missing : (nativeSignature model).directed (0 : Fin 4) (0 : Fin 3).succ = false)
    (epsilon : QProb) (small : QProb.LE epsilon (referenceRejection true)) (fit : NativeFits model epsilon) :
    ExactLog.LE (ExactLog.ofSignedRatio ⟨7, 4, by decide⟩) model.cost :=
  restricted_near_certain model ((native_reads_switch model 0).symm.trans missing) epsilon small
    ((nativeFits_iff _ _).mp fit)

/-- The strict separation persists throughout the explicit interval of
allowed rejection. Both targets still have the same first-bit marginal. -/
theorem native_separation (model : Model (Fin m) 3)
    (missing : (nativeSignature model).directed (0 : Fin 4) (0 : Fin 3).succ = false)
    (epsilon : QProb) (small : QProb.LE epsilon (referenceRejection true)) (fit : NativeFits model epsilon) :
    ¬ ExactLog.LE model.cost (responsiveWitness false).cost :=
  separation model ((native_reads_switch model 0).symm.trans missing) epsilon small ((nativeFits_iff _ _).mp fit)

/-- The rate `1/160` is actually reached by the private-jitter witness in
both settings. Conditioning remains supported and the same three shared
seed labels cost `3/2` bits. -/
theorem native_positive_rejection :
    NativeFits (responsiveWitness true) (referenceRejection true) ∧
      (∀ s, QProb.Equiv ((nativeProposal (responsiveWitness true) s).probVal (complement accept))
        (referenceRejection true) ∧ 0 < ((nativeProposal (responsiveWitness true) s).probVal (complement accept)).num) ∧
      ExactLog.Equiv (responsiveWitness true).cost (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) := by
  refine ⟨(nativeFits_iff _ _).mpr (responsiveWitness_fits true), fun s => ?_, responsiveWitness_cost true⟩
  have exactRate := QProb.equiv_trans (nativeProposal_sameLaw (responsiveWitness true) s (complement accept))
    (responsiveWitness_rejection true s)
  exact ⟨exactRate, (QProb.equiv_num_pos_iff exactRate).mpr (by decide)⟩

end Parity

end Thesis.Causality.SharedSeedSwitch
