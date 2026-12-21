import Thesis.Causality.ArticulationParity
import Thesis.Causality.ParitySourceSupport
import Thesis.CausalTransport.CliqueRootNative
import Thesis.CausalTransport.ProjectedHiddenDAGModels

namespace Thesis.Causality.ArticulationSplit

open Probability
open ParitySourceFactorization (xorOn)

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S} (split : ArticulationSplit graph)

/-- A binary presentation of the original observed alphabets. The
back-and-forth maps let recovered bits be realized in the same signature. -/
structure BinaryEncoding (S : ObservedSignature.{0}) where
  read : (vertex : Fin S.count) → S.Value vertex → Bool
  write : (vertex : Fin S.count) → Bool → S.Value vertex
  read_write : ∀ vertex bit, read vertex (write vertex bit) = bit
  write_read : ∀ vertex value, write vertex (read vertex value) = value

def BinaryEncoding.encode (binary : BinaryEncoding S) (sample : S.Assignment) : NodeSet S :=
  fun vertex => binary.read vertex (sample vertex)

/-- Every fitting law has one side for each root, regardless of latent
alphabet or the original hidden topology. Pivot-only roots use the
false side. -/
def rootSide (model : FiniteLatentSCM S) (root : Fin model.latent.count) : Bool :=
  finAny S.count (fun vertex => split.privateSide true vertex && model.latent.incident root vertex)

theorem rootSide_covers (model : FiniteLatentSCM S)
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (root : Fin model.latent.count) (vertex : Fin S.count) (present : model.latent.incident root vertex = true) :
    split.contains (split.rootSide model root) vertex = true := by
  by_cases boundary : vertex = split.pivot
  · exact decide_eq_true (Or.inl boundary)
  · apply decide_eq_true
    right
    cases side : split.side vertex with
    | true =>
      exact ((finAny_eq_true_iff _).mpr ⟨vertex, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ⟨boundary, side⟩, present⟩⟩).symm.trans rfl
    | false =>
      cases chosen : split.rootSide model root with
      | false => rfl
      | true =>
        obtain ⟨other, both⟩ := (finAny_eq_true_iff _).mp chosen
        obtain ⟨privateOther, reads⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨otherPrivate, otherSide⟩ := (of_decide_eq_true privateOther :
          other ≠ split.pivot ∧ split.side other = true)
        have distinct : vertex ≠ other := by
          intro same
          rw [same, otherSide] at side
          cases side
        have edge := model.rootChildMask_isClique graph projected root vertex other present reads distinct
        have same := split.separates vertex other boundary otherPrivate edge
        rw [side, otherSide] at same
        cases same

/-- Hold all roots of the other region at one actual reference draw. -/
def freeze (model : FiniteLatentSCM S) (side : Bool)
    (reference draw : model.latent.Assignment) : model.latent.Assignment :=
  fun root => if split.rootSide model root = side then draw root else reference root

theorem freeze_supported (model : FiniteLatentSCM S) (side : Bool)
    (reference draw : model.latent.Assignment) (refSupport : model.prior.support reference = true)
    (drawSupport : model.prior.support draw = true) :
    model.prior.support (split.freeze model side reference draw) = true := by
  apply (model.prior_support_iff_factorSupport _).mpr
  intro root
  unfold freeze
  by_cases owned : split.rootSide model root = side
  · rw [if_pos owned]
    exact (model.prior_support_iff_factorSupport _).mp drawSupport root
  · rw [if_neg owned]
    exact (model.prior_support_iff_factorSupport _).mp refSupport root

private def regionalLatent (model : FiniteLatentSCM S) (side : Bool) : LatentExtension S where
  count := model.latent.count
  Value := model.latent.Value
  valueEnumeration := model.latent.valueEnumeration
  value_complete := model.latent.value_complete
  valueDecidableEq := model.latent.valueDecidableEq
  incident := fun root vertex => decide (split.rootSide model root = side) && model.latent.incident root vertex

private def regionalInputs (model : FiniteLatentSCM S) (side : Bool)
    (reference : model.latent.Assignment) (vertex : Fin S.count)
    (inputs : (split.regionalLatent model side).Inputs vertex) : model.latent.Inputs vertex :=
  fun root incident =>
    if owned : split.rootSide model root = side then
      inputs root (Bool.and_eq_true_iff.mpr ⟨decide_eq_true owned, incident⟩)
    else reference root

/-- The regional model retains the original independent factors. Only
the owned roots can be read, and off-region outputs are constant. On
the region it emits the change relative to the reference readout. -/
def regionalModel (model : FiniteLatentSCM S) (binary : BinaryEncoding S)
    (side : Bool) (reference : model.latent.Assignment) : FiniteLatentSCM S where
  latent := split.regionalLatent model side
  factor := model.factor
  prior := model.prior
  product_law := model.product_law
  mechanism := fun vertex parents inputs => binary.write vertex
    (split.contains side vertex && Bool.xor (binary.read vertex (model.eval reference vertex))
      (binary.read vertex (model.mechanism vertex parents
        (split.regionalInputs model side reference vertex inputs))))

/-- Both directions of the regional projection are exact. Restricting
sources does not drop a regional edge even when a retained response is
deterministic. -/
theorem regionalModel_projected (model : FiniteLatentSCM S)
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (binary : BinaryEncoding S) (side : Bool) (reference : model.latent.Assignment) (first second : Fin S.count) :
    (split.regionalModel model binary side reference).latent.projectedBidirected first second =
      (split.region side).bidirected first second := by
  apply Bool.eq_iff_iff.mpr
  rw [split.region_edge]
  change ((!(Nat.beq first.val second.val) && finAny model.latent.count (fun root =>
    ((decide (split.rootSide model root = side) && model.latent.incident root first) &&
      (decide (split.rootSide model root = side) && model.latent.incident root second)))) = true) ↔ _
  rw [Bool.and_eq_true_iff, finAny_eq_true_iff]
  constructor
  · rintro ⟨different, root, both⟩
    obtain ⟨hf, hs⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨owned, readsFirst⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨_, readsSecond⟩ := Bool.and_eq_true_iff.mp hs
    have owns : split.rootSide model root = side := of_decide_eq_true owned
    have edge : model.latent.projectedBidirected first second = true :=
      Bool.and_eq_true_iff.mpr ⟨different, (finAny_eq_true_iff _).mpr
        ⟨root, Bool.and_eq_true_iff.mpr ⟨readsFirst, readsSecond⟩⟩⟩
    rw [← owns]
    exact ⟨(projected first second).symm ▸ edge,
      split.rootSide_covers model projected root first readsFirst,
      split.rootSide_covers model projected root second readsSecond⟩
  · rintro ⟨edge, firstHere, secondHere⟩
    rw [← projected first second] at edge
    obtain ⟨different, existsRoot⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨root, present⟩ := (finAny_eq_true_iff _).mp existsRoot
    obtain ⟨hf, hs⟩ := Bool.and_eq_true_iff.mp present
    have firstCovered := split.rootSide_covers model projected root first hf
    have secondCovered := split.rootSide_covers model projected root second hs
    have owned : split.rootSide model root = side := by
      by_cases boundary : first = split.pivot
      · have secondPrivate : second ≠ split.pivot := by
          intro equal
          rw [boundary, equal, natBeq_refl] at different
          cases different
        exact ((of_decide_eq_true secondCovered).resolve_left secondPrivate).symm.trans
          ((of_decide_eq_true secondHere).resolve_left secondPrivate)
      · exact ((of_decide_eq_true firstCovered).resolve_left boundary).symm.trans
          ((of_decide_eq_true firstHere).resolve_left boundary)
    exact ⟨different, root, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true owned, hf⟩,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true owned, hs⟩⟩⟩

theorem regionalModel_eval (model : FiniteLatentSCM S)
    (noDirected : ∀ first second, S.directed first second = false) (binary : BinaryEncoding S)
    (side : Bool) (reference draw : model.latent.Assignment) (vertex : Fin S.count) :
    (split.regionalModel model binary side reference).eval draw vertex =
      binary.write vertex
        (split.contains side vertex && changes (binary.encode (model.eval reference))
          (binary.encode (model.eval (split.freeze model side reference draw))) vertex) := by
  let regional := split.regionalModel model binary side reference
  let frozen := split.freeze model side reference draw
  change regional.evalNodeUnder (FiniteLatentSCM.noIntervention S) draw vertex =
    binary.write vertex (split.contains side vertex &&
      Bool.xor (binary.read vertex (model.eval reference vertex))
        (binary.read vertex (model.evalNodeUnder (FiniteLatentSCM.noIntervention S) frozen vertex)))
  rw [regional.evalNodeUnder_unforced _ _ _ rfl, model.evalNodeUnder_unforced _ _ _ rfl]
  have parents :
      (fun parent (_ : S.directed parent vertex = true) =>
        regional.evalNodeUnder (FiniteLatentSCM.noIntervention S) draw parent) =
      fun parent (_ : S.directed parent vertex = true) =>
        model.evalNodeUnder (FiniteLatentSCM.noIntervention S) frozen parent := by
    funext parent edge
    rw [noDirected] at edge
    cases edge
  change binary.write vertex (split.contains side vertex && Bool.xor (binary.read vertex (model.eval reference vertex))
    (binary.read vertex (model.mechanism vertex _ (split.regionalInputs model side reference vertex _)))) = _
  rw [parents]
  rfl

private theorem eval_freeze_of_sources (model : FiniteLatentSCM S)
    (noDirected : ∀ first second, S.directed first second = false)
    (side : Bool) (reference draw : model.latent.Assignment) (vertex : Fin S.count) (keep : Bool)
    (sourceSide : ∀ root, model.latent.incident root vertex = true →
      decide (split.rootSide model root = side) = keep) :
    model.eval (split.freeze model side reference draw) vertex =
      model.eval (if keep then draw else reference) vertex := by
  apply model.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
  · intro parent edge
    rw [noDirected] at edge
    cases edge
  · intro root incident
    unfold freeze
    cases keep
    · rw [if_neg (of_decide_eq_false (sourceSide root incident)), if_neg Bool.false_ne_true]
    · rw [if_pos (of_decide_eq_true (sourceSide root incident)), if_pos rfl]

theorem supported_parity (readout : (vertex : Fin S.count) → S.Value vertex → Bool)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0)
    (sample : S.Assignment) (present : observed.support sample = true) :
    xorOn (List.finRange S.count) (fun vertex => readout vertex (sample vertex)) = parity := by
  have absent : parityMismatch readout parity sample = false := by
    cases checked : parityMismatch readout parity sample with
    | false => rfl
    | true =>
      have positive := (observed.eventPositive_iff_exists_supported _).mpr ⟨sample, present, checked⟩
      exact False.elim (Nat.ne_of_gt positive zero)
  generalize equal : xorOn (List.finRange S.count) (fun vertex => readout vertex (sample vertex)) = bit
  unfold parityMismatch at absent
  rw [equal] at absent
  cases bit <;> cases parity <;> first | rfl | cases absent

/-- On the supported draws, freezing the other side gives exactly the
regional assignment recovered from the original observed sample. -/
theorem regionalModel_recovers (model : FiniteLatentSCM S)
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (noDirected : ∀ first second, S.directed first second = false) (binary : BinaryEncoding S)
    (parity : Bool) (zero : (model.observationalValue (parityMismatch binary.read parity)).num = 0)
    (side : Bool) (reference draw : model.latent.Assignment)
    (refSupport : model.prior.support reference = true) (drawSupport : model.prior.support draw = true) :
    (split.regionalModel model binary side reference).eval draw =
      fun vertex => binary.write vertex
        (split.recover side (binary.encode (model.eval reference)) (binary.encode (model.eval draw)) vertex) := by
  let frozen := split.freeze model side reference draw
  have parityAt (unit : model.latent.Assignment) (support : model.prior.support unit = true) :
      xorOn (List.finRange S.count) (binary.encode (model.eval unit)) = parity := by
    apply supported_parity binary.read model.observationalDist parity zero
    apply decide_eq_true
    have test : model.prior.EventPositive
        (fun unit' => FiniteProbRecord.singletonEvent (model.eval unit) (model.eval unit')) :=
      (model.prior.eventPositive_iff_exists_supported _).mpr ⟨unit, support, decide_eq_true rfl⟩
    exact (QProb.equiv_num_pos_iff (model.prior.map_probVal model.eval _)).mpr test
  have outside (vertex : Fin S.count) (absent : split.contains side vertex = false) :
      model.eval frozen vertex = model.eval reference vertex := by
    apply split.eval_freeze_of_sources model noDirected side reference draw vertex false
    intro root incident
    cases owned : split.rootSide model root with
    | false =>
      cases side
      · have cover := split.rootSide_covers model projected root vertex incident
        rw [owned, absent] at cover
        cases cover
      · rfl
    | true =>
      cases side
      · rfl
      · have cover := split.rootSide_covers model projected root vertex incident
        rw [owned, absent] at cover
        cases cover
  have inside (vertex : Fin S.count) (present : split.privateSide side vertex = true) :
      binary.encode (model.eval frozen) vertex = binary.encode (model.eval draw) vertex := by
    apply congrArg (binary.read vertex)
    apply split.eval_freeze_of_sources model noDirected side reference draw vertex true
    intro root incident
    obtain ⟨different, selected⟩ := (of_decide_eq_true present : vertex ≠ split.pivot ∧ split.side vertex = side)
    have cover := split.rootSide_covers model projected root vertex incident
    exact decide_eq_true (selected.symm.trans ((of_decide_eq_true cover).resolve_left different)).symm
  have same := (parityAt frozen (split.freeze_supported model side reference draw refSupport drawSupport)).trans
    (parityAt reference refSupport).symm
  have recovered := split.recover_of_confined side (binary.encode (model.eval reference))
    (binary.encode (model.eval frozen)) same
    (fun vertex absent => congrArg (binary.read vertex) (outside vertex absent))
  have actual := split.recover_congr side (binary.encode (model.eval reference)) _ _ inside
  funext vertex
  rw [split.regionalModel_eval model noDirected binary side reference draw vertex,
    ← congrFun recovered vertex, congrFun actual vertex]

end Thesis.Causality.ArticulationSplit
