import Thesis.Causality.Model
import Thesis.Causality.ParitySourceFactorization
import Thesis.Probability.FiniteProductSupportLaw

namespace Thesis.Causality

open Probability
open ParitySourceFactorization (xorOn)

variable {S : ObservedSignature}

/-!
# Apply parity factorization on the positive source supports

A zero-probability parity mismatch rules out every mismatching draw in
the product of the positive factor supports. The pointwise result applies
there even if the original record includes zero-weight or repeated
labels. A response at an excluded label is set to the constant zero
vector so the response functions still accept every declared value.
-/

def parityMismatch (readout : (vertex : Fin S.count) → S.Value vertex → Bool)
    (parity : Bool) (sample : S.Assignment) : Bool :=
  Bool.xor (xorOn (List.finRange S.count) (fun vertex => readout vertex (sample vertex))) parity

namespace FiniteLatentSCM

variable (model : FiniteLatentSCM S)

def factorSupport (source : Fin model.latent.count) : Event (model.latent.Value source) :=
  @FiniteProbRecord.support _ (model.latent.valueDecidableEq source) (model.factor source)

/-- The factor supports describe the exact joint support because the
model's rectangular product law applies to singleton rectangles. -/
theorem prior_support_iff_factorSupport (draw : model.latent.Assignment) :
    model.prior.support draw = true ↔ ∀ source, model.factorSupport source (draw source) = true := by
  let decEq := model.latent.valueDecidableEq
  have law := model.product_law (fun source value => @decide (value = draw source) (decEq source _ _))
  unfold LatentExtension.rectangularEvent at law
  rw [FiniteProduct.rectangularEvent_assignment_singleton decEq draw] at law
  simp only [factorSupport, FiniteProbRecord.support, decide_eq_true_eq]
  exact (QProb.equiv_num_pos_iff law).trans (FiniteProduct.qProduct_num_pos_iff _ _)

structure ParityResponses (readout : (vertex : Fin S.count) → S.Value vertex → Bool) where
  offset : Fin S.count → Bool
  delta : (source : Fin model.latent.count) → model.latent.Value source → Fin S.count → Bool
  unread : ∀ source value vertex, model.latent.incident source vertex = false → delta source value vertex = false
  even : ∀ source value, xorOn (List.finRange S.count) (delta source value) = false
  agrees : ∀ draw, model.prior.support draw = true → ∀ vertex,
    readout vertex (model.eval draw vertex) = Bool.xor (offset vertex)
      (xorOn (List.finRange model.latent.count) (fun source => delta source (draw source) vertex))

/-- A supplied supported draw provides the reference output. Every
response is computed by changing a single source label in this draw. -/
def parityResponses (readout : (vertex : Fin S.count) → S.Value vertex → Bool)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (overlap : ParitySourceFactorization.SingleOverlap model.latent.incident)
    (parity : Bool) (zero : (model.observationalValue (parityMismatch readout parity)).num = 0)
    (reference : model.latent.Assignment) (supported : model.prior.support reference = true) :
    model.ParityResponses readout := by
  let OnSupport (source : Fin model.latent.count) :=
    {value : model.latent.Value source // model.factorSupport source value = true}
  let evaluate (draw : (source : Fin model.latent.count) → OnSupport source) (vertex : Fin S.count) :=
    readout vertex (model.eval (fun source => (draw source).1) vertex)
  let base (source : Fin model.latent.count) : OnSupport source :=
    ⟨reference source, (model.prior_support_iff_factorSupport reference).mp supported source⟩
  have localRead : ParitySourceFactorization.Local model.latent.incident evaluate := by
    intro vertex first second same
    apply congrArg (readout vertex)
    apply model.evalNodeUnder_unforced_congr_incident (noIntervention S) _ _ vertex rfl
    · intro parent edge
      rw [noDirected] at edge
      cases edge
    · intro source incident
      exact congrArg Subtype.val (same source incident)
  have fixed (draw : (source : Fin model.latent.count) → OnSupport source) :
      xorOn (List.finRange S.count) (evaluate draw) = parity := by
    let values (source : Fin model.latent.count) := (draw source).1
    have joint : model.prior.support values = true :=
      (model.prior_support_iff_factorSupport values).mpr (fun source => (draw source).2)
    have noMismatch := (QProb.equiv_num_zero_iff (model.observationalValue_eq (parityMismatch readout parity))).mp zero
    cases checked : xorOn (List.finRange S.count) (evaluate draw) <;> cases parity
    · rfl
    · exfalso
      have positive := (model.prior.eventPositive_iff_exists_supported
        (fun sample => parityMismatch readout true (model.eval sample))).mpr
        ⟨values, joint, by exact congrArg (fun bit => Bool.xor bit true) checked⟩
      exact (Nat.ne_of_gt positive) noMismatch
    · exfalso
      have positive := (model.prior.eventPositive_iff_exists_supported
        (fun sample => parityMismatch readout false (model.eval sample))).mpr
        ⟨values, joint, by exact congrArg (fun bit => Bool.xor bit false) checked⟩
      exact (Nat.ne_of_gt positive) noMismatch
    · rfl
  let delta (source : Fin model.latent.count) (value : model.latent.Value source) (vertex : Fin S.count) :=
    if present : model.factorSupport source value = true then
      ParitySourceFactorization.response evaluate base source ⟨value, present⟩ vertex
    else false
  refine ⟨evaluate base, delta, ?_, ?_, ?_⟩
  · intro source value vertex unread
    by_cases present : model.factorSupport source value = true
    · simpa only [delta, dif_pos present] using
        ParitySourceFactorization.response_unread model.latent.incident evaluate localRead base
          source ⟨value, present⟩ vertex unread
    · simp only [delta, dif_neg present]
  · intro source value
    by_cases present : model.factorSupport source value = true
    · have eqDelta : delta source value = ParitySourceFactorization.response evaluate base source ⟨value, present⟩ := by
        funext vertex
        simp only [delta, dif_pos present]
      rw [eqDelta]
      exact ParitySourceFactorization.response_even evaluate parity fixed base source ⟨value, present⟩
    · have eqDelta : delta source value = fun _ => false := by
        funext vertex
        simp only [delta, dif_neg present]
      rw [eqDelta]
      induction (List.finRange S.count) with
      | nil => rfl
      | cons vertex rest ih => simpa [xorOn] using ih
  · intro draw joint vertex
    have present := (model.prior_support_iff_factorSupport draw).mp joint
    let restricted (source : Fin model.latent.count) : OnSupport source := ⟨draw source, present source⟩
    have agree :
        (fun source => delta source (draw source) vertex) =
          fun source => ParitySourceFactorization.response evaluate base source (restricted source) vertex := by
      funext source
      simp only [delta, restricted, dif_pos (present source)]
    rw [agree]
    exact ParitySourceFactorization.factor model.latent.incident evaluate localRead overlap parity fixed base
      restricted vertex

/-- A normalized joint source record has a supported reference draw.
The result gives the representation without requiring one in the input. -/
theorem exists_parityResponses (readout : (vertex : Fin S.count) → S.Value vertex → Bool)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (overlap : ParitySourceFactorization.SingleOverlap model.latent.incident)
    (parity : Bool) (zero : (model.observationalValue (parityMismatch readout parity)).num = 0) :
    Nonempty (model.ParityResponses readout) := by
  have positive : model.prior.EventPositive topEvent := by
    change 0 < FiniteProbRecord.eventMass model.prior.atoms topEvent
    rw [FiniteProbRecord.eventMass_top, model.prior.total_mass]
    exact model.prior.den_pos
  obtain ⟨reference, supported, _⟩ := (model.prior.eventPositive_iff_exists_supported topEvent).mp positive
  exact ⟨model.parityResponses readout noDirected overlap parity zero reference supported⟩

end FiniteLatentSCM
end Thesis.Causality
