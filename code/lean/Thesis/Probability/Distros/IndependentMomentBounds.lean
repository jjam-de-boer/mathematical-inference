import Thesis.Probability.Distros.ProductMomentResponse

namespace Thesis.Probability.Distros

open FiniteProduct

/-!
# Sharp rational readouts on independent exact moment problems

Each source has its own exact moment problem on a declared grid. The
readout may inspect the entire joint assignment at once. Hold the other
sources fixed when applying the single-factor support theorem, then
replace every source in turn. This proves that products of the finite
catalogues contain both extrema, even though arbitrary rational weights
are allowed in the original problems.

The algorithm enumerates these products and returns the actual attaining
laws. An empty catalogue excludes every fitted product. The search can
be exponential in the local grid sizes. Its mathematical stopping
argument does not require favorable computational complexity.
-/

structure IndependentMomentProblem {n : Nat} (Value : Fin n → Type u) where
  localProblem : (index : Fin n) → PartialMomentProblem (Value index)
  exactMoments : ∀ index, (localProblem index).HasExactMoments
  alphabet : (index : Fin n) → List (Value index)
  complete : ∀ index value, value ∈ alphabet index
  decEq : (index : Fin n) → DecidableEq (Value index)

namespace IndependentMomentProblem

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

abbrev Factors (Value : Fin n → Type u) := (index : Fin n) → FiniteProbRecord (Value index)

def Fits (laws : Factors Value) : Prop :=
  ∀ index,
    (⟨laws index⟩ : Distro (Value index)).AlmostSurely (fun cell => cell ∈ (problem.localProblem index).cells) ∧
    ∀ c ∈ (problem.localProblem index).intervals, c.LawHolds ⟨laws index⟩

private def independent (laws : Factors Value) : IndependentLaw Value :=
  ⟨laws, record n Value laws, record_rectangular_probVal n Value laws⟩

def mean (laws : Factors Value) (readout : Assignment n Value → SignedRatio) : SignedRatio :=
  (record n Value laws).rationalMean readout

/-- Actual rational records chosen for the feasible support faces of one
factor. Their product catalogue keeps the factors independent. -/
def factorCatalogue (index : Fin n) : List (FiniteProbRecord (Value index)) :=
  let localProblem := problem.localProblem index
  localProblem.supportPoints.map (fun entry => (localProblem.lawOfSupportPoint entry).distro.record)

def catalogue : List (Factors Value) :=
  enumeration n (fun index => FiniteProbRecord (Value index)) problem.factorCatalogue

theorem catalogue_fits (laws : Factors Value) (listed : laws ∈ problem.catalogue) : problem.Fits laws := by
  intro index
  have membership := enumeration_coordinate_mem n _ _ laws listed index
  obtain ⟨point, _, equal⟩ := List.mem_map.mp membership
  rw [← equal]
  let witness := (problem.localProblem index).lawOfSupportPoint point
  exact ⟨witness.support, witness.moments⟩

private theorem update_upper (laws : Factors Value) (fit : problem.Fits laws)
    (readout : Assignment n Value → SignedRatio) (index : Fin n) :
    ∃ updated : Factors Value, problem.Fits updated ∧ updated index ∈ problem.factorCatalogue index ∧
      (∀ j, j ≠ index → updated j = laws j) ∧
      SignedRatio.LE (mean laws readout) (mean updated readout) := by
  let localProblem := problem.localProblem index
  obtain ⟨point, listed, upper⟩ :=
    localProblem.replaceWithSupportPoint_upper (independent laws) problem.alphabet problem.complete problem.decEq
      index readout (problem.exactMoments index) (fit index).1 (fit index).2
  let chosen := localProblem.lawOfSupportPoint point
  let updated := replaceFactor laws index chosen.distro.record
  refine ⟨updated, ?_, ?_, fun j different => replaceFactor_other _ _ _ j different, upper⟩
  · intro j
    by_cases same : j = index
    · subst j
      change ((⟨updated index⟩ : Distro (Value index)).AlmostSurely _) ∧ _
      have replaced : updated index = chosen.distro.record := replaceFactor_chosen _ _ _
      rw [replaced]
      exact ⟨chosen.support, chosen.moments⟩
    · have kept : updated j = laws j := replaceFactor_other _ _ _ j same
      change ((⟨updated j⟩ : Distro (Value j)).AlmostSurely _) ∧ _
      rw [kept]
      exact fit j
  · change updated index ∈ problem.factorCatalogue index
    have replaced : updated index = chosen.distro.record := replaceFactor_chosen _ _ _
    rw [replaced]
    exact List.mem_map_of_mem listed

private theorem update_indices (indices : List (Fin n)) (readout : Assignment n Value → SignedRatio) :
    ∀ laws : Factors Value, problem.Fits laws →
      ∃ updated : Factors Value, problem.Fits updated ∧
        (∀ index ∈ indices, updated index ∈ problem.factorCatalogue index) ∧
        SignedRatio.LE (mean laws readout) (mean updated readout) := by
  induction indices with
  | nil =>
    intro laws fit
    exact ⟨laws, fit, fun _ impossible => False.elim (List.not_mem_nil impossible), SignedRatio.le_refl _⟩
  | cons index rest ih =>
    intro laws fit
    obtain ⟨before, beforeFits, beforeListed, beforeBound⟩ := ih laws fit
    obtain ⟨after, afterFits, afterListed, same, afterBound⟩ := problem.update_upper before beforeFits readout index
    refine ⟨after, afterFits, ?_, SignedRatio.le_trans beforeBound afterBound⟩
    intro j listed
    by_cases atIndex : j = index
    · subst j
      exact afterListed
    · rw [same j atIndex]
      exact beforeListed j ((List.mem_cons.mp listed).resolve_left atIndex)

/-- Every fitted vector of independent factors has a catalogue product
with at least its mean for the supplied rational readout. -/
theorem catalogue_upper (laws : Factors Value) (fit : problem.Fits laws)
    (readout : Assignment n Value → SignedRatio) :
    ∃ candidate ∈ problem.catalogue, SignedRatio.LE (mean laws readout) (mean candidate readout) := by
  obtain ⟨candidate, _, chosen, upper⟩ := problem.update_indices (List.finRange n) readout laws fit
  exact ⟨candidate, enumeration_mem_of_coordinate_mem _ _ _ _
    (fun index => chosen index (List.mem_finRange index)), upper⟩

private theorem mean_neg (laws : Factors Value) (readout : Assignment n Value → SignedRatio) :
    SignedRatio.Equiv (mean laws (fun unit => SignedRatio.neg (readout unit)))
      (SignedRatio.neg (mean laws readout)) :=
  (⟨record n Value laws⟩ : Distro (Assignment n Value)).rationalExpectation_neg readout

theorem catalogue_lower (laws : Factors Value) (fit : problem.Fits laws)
    (readout : Assignment n Value → SignedRatio) :
    ∃ candidate ∈ problem.catalogue, SignedRatio.LE (mean candidate readout) (mean laws readout) := by
  obtain ⟨candidate, listed, greater⟩ := problem.catalogue_upper laws fit (fun unit => SignedRatio.neg (readout unit))
  exact ⟨candidate, listed, (SignedRatio.neg_le_neg_iff _ _).mp
    ((SignedRatio.le_congr (mean_neg laws readout) (mean_neg candidate readout)).mp greater)⟩

/-- Scan the nonempty list while retaining the candidate that witnesses
the selected rational value. -/
def maximizing (score : A → SignedRatio) (first : A) (rest : List A) :
    {selected : A // selected ∈ first :: rest ∧ ∀ candidate ∈ first :: rest,
      SignedRatio.LE (score candidate) (score selected)} :=
  match rest with
  | [] => ⟨first, List.mem_cons_self, fun candidate member => by
      have same := List.mem_singleton.mp member
      subst candidate
      exact SignedRatio.le_refl _⟩
  | next :: later =>
    if preferNext : SignedRatio.LE (score first) (score next) then
      let best := maximizing score next later
      ⟨best.val, List.mem_cons_of_mem _ best.property.1, fun candidate listed => by
        rcases List.mem_cons.mp listed with same | kept
        · subst candidate
          exact SignedRatio.le_trans preferNext (best.property.2 next List.mem_cons_self)
        · exact best.property.2 candidate kept⟩
    else
      let best := maximizing score first later
      ⟨best.val, (by
        rcases List.mem_cons.mp best.property.1 with same | kept
        · exact List.mem_cons.mpr (Or.inl same)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ kept)), fun candidate listed => by
        rcases List.mem_cons.mp listed with firstMatch | laterMatch
        · exact best.property.2 candidate (List.mem_cons.mpr (Or.inl firstMatch))
        · rcases List.mem_cons.mp laterMatch with nextMatch | kept
          · subst candidate
            have other := (SignedRatio.le_total (score first) (score next)).resolve_left preferNext
            exact SignedRatio.le_trans other (best.property.2 first List.mem_cons_self)
          · exact best.property.2 candidate (List.mem_cons_of_mem _ kept)⟩

structure SharpBounds (readout : Assignment n Value → SignedRatio) where
  lowerFactors : Factors Value
  upperFactors : Factors Value
  lowerFits : problem.Fits lowerFactors
  upperFits : problem.Fits upperFactors
  bounds : ∀ laws, problem.Fits laws →
    SignedRatio.LE (mean lowerFactors readout) (mean laws readout) ∧
    SignedRatio.LE (mean laws readout) (mean upperFactors readout)

inductive BoundResult (readout : Assignment n Value → SignedRatio) where
  | incompatible (excluded : ∀ laws, ¬ problem.Fits laws)
  | bounded (sharp : problem.SharpBounds readout)

def solveBounds (readout : Assignment n Value → SignedRatio) : problem.BoundResult readout :=
  match listed : problem.catalogue with
  | [] => .incompatible (fun laws fit => by
      obtain ⟨candidate, member, _⟩ := problem.catalogue_upper laws fit readout
      rw [listed] at member
      exact List.not_mem_nil member)
  | first :: rest =>
    let high := maximizing (fun laws => mean laws readout) first rest
    let low := maximizing (fun laws => SignedRatio.neg (mean laws readout)) first rest
    .bounded ⟨low.val, high.val,
      problem.catalogue_fits low.val (by rw [listed]; exact low.property.1),
      problem.catalogue_fits high.val (by rw [listed]; exact high.property.1),
      fun laws fit => by
        obtain ⟨upper, upperListed, above⟩ := problem.catalogue_upper laws fit readout
        obtain ⟨lower, lowerListed, below⟩ := problem.catalogue_lower laws fit readout
        rw [listed] at upperListed lowerListed
        exact ⟨SignedRatio.le_trans ((SignedRatio.neg_le_neg_iff _ _).mp (low.property.2 lower lowerListed)) below,
          SignedRatio.le_trans above (high.property.2 upper upperListed)⟩⟩

end IndependentMomentProblem
end Thesis.Probability.Distros
