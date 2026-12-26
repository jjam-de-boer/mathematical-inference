import Thesis.CausalTransport.CatalogueDesign
import Thesis.Causality.HardIntervention
import Thesis.Probability.Distros.MomentCatalogueMixtures

/-!
# Bounded adaptive measurements on native causal units

A menu declares hard settings and a common finite readout alphabet.
A fresh action draws a new latent assignment from the model. A reused
action reads the currently held assignment, using the same response
table and only a permitted setting. Later actions may branch on the
recorded readout. A policy ends when it stops or reaches its bound.
-/

namespace Thesis.Causality.NativeProtocols

open Probability Probability.Distros FiniteProbRecord

/-- All permitted hard settings may be read on a fresh unit. A separate
mask declares which settings may read the held unit. -/
structure Menu (S : ObservedSignature) (actions outcomes : Nat) where
  setting : Fin actions → HardIntervention S
  readout : (action : Fin actions) → S.Assignment → Fin outcomes
  reuse : Fin actions → Bool

abbrev Responses (actions outcomes : Nat) := Fin actions → Fin outcomes

abbrev Transcript (actions outcomes : Nat) := List (Bool × Fin actions × Fin outcomes)

inductive Policy {actions : Nat} (reuse : Fin actions → Bool) (outcomes : Nat) : Nat → Type where
  | stop {steps} : Policy reuse outcomes steps
  | fresh {steps} (action : Fin actions) (next : Fin outcomes → Policy reuse outcomes steps) :
      Policy reuse outcomes (steps + 1)
  | held {steps} (action : Fin actions) (permitted : reuse action = true)
      (next : Fin outcomes → Policy reuse outcomes steps) : Policy reuse outcomes (steps + 1)

variable {actions outcomes steps modelCount : Nat} {reuse : Fin actions → Bool}
variable {S : ObservedSignature}

/-- Draw from a source and then run the selected finite continuation law. -/
def sampleRow (source : Distro A) (rows : A → Distro B) : Distro B :=
  ⟨(RecordMixture.ofSelector source.record (fun unit => (rows unit).record)).law⟩

private theorem sampleRow_congr {left right : Distro A} (source : left.SameLaw right)
    {leftRows rightRows : A → Distro B} (rows : ∀ a, (leftRows a).SameLaw (rightRows a)) :
    (sampleRow left leftRows).SameLaw (sampleRow right rightRows) := by
  intro event
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  have leftLaw := RecordMixture.ofSelector_event left.record (fun a => (leftRows a).record) event
  have rightLaw := RecordMixture.ofSelector_event right.record (fun a => (rightRows a).record) event
  refine SignedRatio.equiv_trans leftLaw ?_
  refine SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm rightLaw)
  refine SignedRatio.equiv_trans (left.rationalExpectation_congr_on_support
    (fun a => ((leftRows a).record.probVal event).toSignedRatio)
    (fun a => ((rightRows a).record.probVal event).toSignedRatio)
    (fun atom _ => QProb.toSignedRatio_congr (rows atom.1 event))) ?_
  exact source.rationalExpectation _

/-- Run a policy on an already held unit. The Boolean recorded beside an
action indicates whether it used a fresh draw. -/
def Policy.run (source : Distro (Responses actions outcomes)) :
    {steps : Nat} → Policy reuse outcomes steps → Responses actions outcomes → Distro (Transcript actions outcomes)
  | _, .stop, _ => Distro.pointMass []
  | _, .fresh action next, _ =>
      sampleRow source fun loaded =>
        let y := loaded action
        ((next y).run source loaded).map (fun tail => (true, action, y) :: tail)
  | _, .held action _ next, loaded =>
      let y := loaded action
      ((next y).run source loaded).map (fun tail => (false, action, y) :: tail)

/-- Supply the first unit from the declared population. Each later fresh
operation independently samples another unit from that same law. -/
def Policy.transcriptLaw (policy : Policy reuse outcomes steps) (source : Distro (Responses actions outcomes)) :
    Distro (Transcript actions outcomes) :=
  sampleRow source (policy.run source)

theorem Policy.run_congr {left right : Distro (Responses actions outcomes)} (source : left.SameLaw right)
    (policy : Policy reuse outcomes steps) (loaded : Responses actions outcomes) :
    (policy.run left loaded).SameLaw (policy.run right loaded) := by
  induction policy generalizing loaded with
  | stop => exact Distro.SameLaw.refl _
  | fresh action next ih =>
      apply sampleRow_congr source
      intro unit
      exact (ih (unit action) unit).map _
  | held action permitted next ih =>
      exact (ih (loaded action) loaded).map _

theorem Policy.transcriptLaw_congr (policy : Policy reuse outcomes steps)
    {left right : Distro (Responses actions outcomes)} (same : left.SameLaw right) :
    (policy.transcriptLaw left).SameLaw (policy.transcriptLaw right) :=
  sampleRow_congr same (policy.run_congr same)

private theorem sampleRow_map (source : Distro A) (read : A → B) (rows : B → Distro C) :
    (sampleRow (source.map read) rows).SameLaw (sampleRow source (rows ∘ read)) := by
  intro event
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  have mapped := RecordMixture.ofSelector_event (source.map read).record (fun b => (rows b).record) event
  have direct := RecordMixture.ofSelector_event source.record (fun a => (rows (read a)).record) event
  refine SignedRatio.equiv_trans mapped (SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm direct))
  change SignedRatio.Equiv ((source.map read).rationalExpectation (fun b => ((rows b).record.probVal event).toSignedRatio)) _
  rw [source.rationalExpectation_map read]
  exact SignedRatio.equiv_refl _

/-- Fresh adaptive measurements can depend on previous readouts, but
only see the individual readout laws. This equality holds at every depth. -/
theorem Policy.transcriptLaw_congr_fresh (policy : Policy reuse outcomes steps)
    (freshOnly : ∀ a, reuse a = false) {left right : Distro (Responses actions outcomes)}
    (same : ∀ a : Fin actions, (left.map (fun unit => unit a)).SameLaw (right.map (fun unit => unit a))) :
    (policy.transcriptLaw left).SameLaw (policy.transcriptLaw right) := by
  have ignores {depth : Nat} (branch : Policy reuse outcomes depth)
      (source : Distro (Responses actions outcomes)) (first second : Responses actions outcomes) :
      branch.run source first = branch.run source second := by
    cases branch with
    | stop => rfl
    | fresh => rfl
    | held a permission _ => exact False.elim (Bool.noConfusion (permission.symm.trans (freshOnly a)))
  have run (loadedLeft loadedRight : Responses actions outcomes) :
      (policy.run left loadedLeft).SameLaw (policy.run right loadedRight) := by
    induction policy generalizing loadedLeft loadedRight with
    | stop => exact Distro.SameLaw.refl _
    | held action permitted _ _ => exact False.elim (Bool.noConfusion (permitted.symm.trans (freshOnly action)))
    | fresh action next ih =>
        let read := fun unit : Responses actions outcomes => unit action
        let lrow := fun value => ((next value).run left loadedLeft).map (fun tail => (true, action, value) :: tail)
        let rrow := fun value => ((next value).run right loadedRight).map (fun tail => (true, action, value) :: tail)
        have leftRows (unit : Responses actions outcomes) :
            (((next (read unit)).run left unit).map (fun tail => (true, action, read unit) :: tail)).SameLaw
              (lrow (read unit)) := by
          change Distro.SameLaw _ (((next (read unit)).run left loadedLeft).map _)
          rw [ignores (next (read unit)) left unit loadedLeft]
          exact Distro.SameLaw.refl _
        have rightRows (unit : Responses actions outcomes) :
            (rrow (read unit)).SameLaw
              (((next (read unit)).run right unit).map (fun tail => (true, action, read unit) :: tail)) := by
          change Distro.SameLaw (((next (read unit)).run right loadedRight).map _) _
          rw [ignores (next (read unit)) right unit loadedRight]
          exact Distro.SameLaw.refl _
        exact (sampleRow_congr (Distro.SameLaw.refl left) leftRows).trans <|
          (sampleRow_map left read lrow).symm.trans <|
          (sampleRow_congr (same action) (fun value => (ih value loadedLeft loadedRight).map _)).trans <|
          (sampleRow_map right read rrow).trans (sampleRow_congr (Distro.SameLaw.refl right) rightRows)
  let first := left.record.atoms.head (by
    intro empty
    have mass := left.record.total_mass
    simp [totalMass, empty] at mass
    exact (Nat.ne_of_gt left.record.den_pos) mass.symm)
  have collapse (source : Distro (Responses actions outcomes)) :
      (policy.transcriptLaw source).SameLaw (policy.run source first.1) := by
    intro event
    apply (QProb.toSignedRatio_equiv_iff _ _).mp
    have law := RecordMixture.ofSelector_event source.record (fun unit => (policy.run source unit).record) event
    refine SignedRatio.equiv_trans law ?_
    have rows (unit : Responses actions outcomes) := ignores policy source unit first.1
    simp only [rows]
    exact source.rationalExpectation_constant _
  exact (collapse left).trans ((run first.1 first.1).trans (collapse right).symm)

/-- Read each setting at one native latent assignment. This is the model's
joint same-unit response law. Calling it from a policy does not infer a
coupling from separate observations. -/
def Menu.responseLaw (menu : Menu S actions outcomes) (model : ExactModel S) : Distro (Responses actions outcomes) :=
  ⟨model.prior.map (fun unit action =>
    menu.readout action (model.evalUnder (menu.setting action).value unit))⟩

def Menu.protocol (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (policy : Policy menu.reuse outcomes steps) : CatalogueDesign.Protocol modelCount := by
  let laws := fun i => policy.transcriptLaw (menu.responseLaw (models i))
  let cells := (List.finRange modelCount).flatMap (fun i => (laws i).record.atoms.map Prod.fst)
  exact ⟨Transcript actions outcomes, inferInstance, ⟨deduplicate cells, deduplicate_nodup cells⟩, laws,
    fun i atom listed _ => (mem_deduplicate _ _).mpr
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem listed⟩)⟩

/-- Exhaustive finite policy search. The depth counts all measurements,
including same-unit ones. Each outcome is allowed its own continuation. -/
def Policy.enumerate (reuse : Fin actions → Bool) (outcomes : Nat) :
    (depth : Nat) → List (Policy reuse outcomes depth)
  | 0 => [.stop]
  | depth + 1 =>
      let tails := FiniteProduct.enumeration outcomes (fun _ => Policy reuse outcomes depth)
        (fun _ => enumerate reuse outcomes depth)
      .stop :: (List.finRange actions).flatMap (fun action =>
        tails.map (Policy.fresh action) ++
          if permitted : reuse action = true then tails.map (Policy.held action permitted) else [])

theorem Policy.mem_enumerate (policy : Policy reuse outcomes steps) :
    policy ∈ enumerate reuse outcomes steps := by
  induction steps with
  | zero =>
      cases policy
      exact List.mem_cons_self
  | succ depth ih =>
      let tails := FiniteProduct.enumeration outcomes (fun _ => Policy reuse outcomes depth)
        (fun _ => enumerate reuse outcomes depth)
      have complete (next : Fin outcomes → Policy reuse outcomes depth) : next ∈ tails :=
        FiniteProduct.enumeration_complete outcomes
          (fun _ => Policy reuse outcomes depth) (fun _ => enumerate reuse outcomes depth) (fun _ => ih) next
      cases policy with
      | stop => exact List.mem_cons_self
      | fresh action next =>
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.mpr ⟨action, List.mem_finRange _,
            List.mem_append_left _ (List.mem_map_of_mem (complete next))⟩
      | held action permitted next =>
          apply List.mem_cons_of_mem
          refine List.mem_flatMap.mpr ⟨action, List.mem_finRange _, List.mem_append_right _ ?_⟩
          rw [dif_pos permitted]
          exact List.mem_map_of_mem (complete next)

/-- All native adaptive policies within the declared depth bound. -/
def Menu.protocols (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (depth : Nat) : List (CatalogueDesign.Protocol modelCount) :=
  (Policy.enumerate menu.reuse outcomes depth).map (menu.protocol models)

theorem Menu.protocol_mem_protocols (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (policy : Policy menu.reuse outcomes steps) :
    menu.protocol models policy ∈ menu.protocols models steps :=
  List.mem_map_of_mem policy.mem_enumerate

end Thesis.Causality.NativeProtocols
