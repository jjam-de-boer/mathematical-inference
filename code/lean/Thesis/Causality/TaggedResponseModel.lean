import Thesis.Causality.SharedResponseModel

/-!
# Response tables with an exposed signal

A deterministic table records the local equations and an additional finite
tag records what a host can read from the unit. An arbitrary joint law of
tables and tags is realized by one shared root. Keeping the tag allows two
units with identical equations to expose different signals.
-/

namespace Thesis.Causality.SharedResponse

open Probability

variable (S : ObservedSignature.{0}) {V : Type}

abbrev TaggedUnit (S : ObservedSignature.{0}) (V : Type) := Table S × V

def taggedWitness (tags : FiniteWitness V) : FiniteWitness (TaggedUnit S V) :=
  (FiniteWitness.ofList (enumeration S) (enumeration_complete S) (enumeration_nodup S)).product tags

def tagOf (source : ExactModel S) (signal : source.latent.Assignment → V)
    (unit : source.latent.Assignment) : TaggedUnit S V :=
  (responseOf S source unit, signal unit)

def taggedLatent (tags : FiniteWitness V) : LatentExtension S where
  count := 1
  Value := fun _ => TaggedUnit S V
  valueEnumeration := fun _ => (taggedWitness S tags).enumeration
  value_complete := fun _ => (taggedWitness S tags).enumeration_complete
  valueDecidableEq := fun _ => (taggedWitness S tags).decidableEq
  incident := fun _ _ => true

def taggedRoot (tags : FiniteWitness V) : Fin (taggedLatent S tags).count := ⟨0, Nat.zero_lt_one⟩

def packTagged (tags : FiniteWitness V) (unit : TaggedUnit S V) : (taggedLatent S tags).Assignment :=
  fun _ => unit

def unpackTagged (tags : FiniteWitness V) (unit : (taggedLatent S tags).Assignment) : TaggedUnit S V :=
  unit (taggedRoot S tags)

theorem unpack_packTagged (tags : FiniteWitness V) (unit : TaggedUnit S V) :
    unpackTagged S tags (packTagged S tags unit) = unit := rfl

theorem pack_unpackTagged (tags : FiniteWitness V) (unit : (taggedLatent S tags).Assignment) :
    packTagged S tags (unpackTagged S tags unit) = unit := by
  funext i
  have only : i = taggedRoot S tags := Fin.ext (by
    change i.val = 0
    have bound : i.val < 1 := i.isLt
    omega)
  subst i
  rfl

/-- An arbitrary tagged response law is the actual prior of a native
one-root SCM, with the same declared directed mechanisms. -/
def taggedModel (tags : FiniteWitness V) (law : FiniteProbRecord (TaggedUnit S V)) : ExactModel S where
  latent := taggedLatent S tags
  factor := fun _ => law
  prior := law.map (packTagged S tags)
  product_law := by
    intro events
    simpa [taggedLatent, packTagged, LatentExtension.rectangularEvent, FiniteProduct.rectangularEvent,
      FiniteProduct.qProduct, QProb.mul, QProb.one, QProb.Equiv] using
      (law.map_probVal (packTagged S tags) ((taggedLatent S tags).rectangularEvent events))
  mechanism := fun child parents inputs => lookup S (inputs (taggedRoot S tags) rfl).1 child parents

theorem taggedModel_responseOf (tags : FiniteWitness V) (law : FiniteProbRecord (TaggedUnit S V))
    (unit : (taggedLatent S tags).Assignment) :
    responseOf S (taggedModel S tags law) unit = (unpackTagged S tags unit).1 := by
  funext child
  exact FiniteFunctionTable.tabulate_lookup (parentWitness S child) ((unpackTagged S tags unit).1 child)

theorem taggedModel_eval (tags : FiniteWitness V) (law : FiniteProbRecord (TaggedUnit S V))
    (target : (child : Fin S.count) → Option (S.Value child)) (unit : TaggedUnit S V) :
    (taggedModel S tags law).evalUnder target (packTagged S tags unit) = eval S target unit.1 := by
  rw [← eval_responseOf S (taggedModel S tags law) (packTagged S tags unit) target,
    taggedModel_responseOf, unpack_packTagged]

theorem taggedModel_interventionalValue (tags : FiniteWitness V) (law : FiniteProbRecord (TaggedUnit S V))
    (target : (child : Fin S.count) → Option (S.Value child)) (event : Event S.Assignment) :
    QProb.Equiv ((taggedModel S tags law).interventionalValue target event)
      (law.probVal (fun unit => event (eval S target unit.1))) := by
  refine QProb.equiv_trans ((taggedModel S tags law).interventionalValue_eq target event) ?_
  refine QProb.equiv_trans (law.map_probVal (packTagged S tags) _) ?_
  apply law.probVal_congr
  intro unit
  exact congrArg event (taggedModel_eval S tags law target unit)

end Thesis.Causality.SharedResponse
