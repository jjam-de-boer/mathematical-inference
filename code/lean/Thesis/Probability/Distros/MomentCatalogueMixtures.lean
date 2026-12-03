import Thesis.Probability.Distros.ConditionalEntropyMixture
import Thesis.Probability.Distros.EntropyMomentConvex
import Thesis.Probability.Distros.PartialMomentConvexCatalogue
import Thesis.Probability.Distros.PartialMomentConditionalBounds
import Thesis.Probability.Distros.ProductMomentResponse
import Thesis.Probability.FiniteProbabilityPolynomial

/-!
# Realize a catalogue decomposition as a finite mixture of laws

The exact convex decomposition acts on all grid coordinates at once.
To apply it to a probability record, sample a catalogue entry with
those coefficients, then sample from that entry's actual law. Grid
expectations verify all events of the reconstructed law simultaneously,
even if it retains null cells or uses other denominators.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord RationalLinear

namespace RecordMixture

def sampledTickets (source : FiniteProbRecord B) (install : B → FiniteProbRecord A) :
    List (FiniteProbRecord A × Nat) :=
  source.atoms.map (fun entry => (install entry.1, entry.2))

private theorem total_eq_sum (atoms : List (B × Nat)) : (atoms.map Prod.snd).sum = totalMass atoms := by
  induction atoms with
  | nil => rfl
  | cons first rest ih => simp only [List.map_cons, List.sum_cons, totalMass, ih]

theorem sampledTickets_total (source : FiniteProbRecord B) (install : B → FiniteProbRecord A) :
    totalTickets (sampledTickets source install) = source.den := by
  simp only [totalTickets, sampledTickets, List.map_map, Function.comp_def]
  exact (total_eq_sum source.atoms).trans source.total_mass

/-- Sample a finite selector record, then sample from the chosen component.
The selector record carries the exact integer ticket weights. -/
def ofSelector (source : FiniteProbRecord B) (install : B → FiniteProbRecord A) : RecordMixture A :=
  ofTickets (sampledTickets source install) ((sampledTickets_total source install).symm ▸ source.den_pos)

theorem ofSelector_leaf (source : FiniteProbRecord B) (install : B → FiniteProbRecord A) (record : FiniteProbRecord A)
    (listed : record ∈ (ofSelector source install).leaves) :
    ∃ choice ∈ source.atoms, install choice.1 = record := by
  obtain ⟨_, included⟩ := ofTickets_leaf_mem _ _ record listed
  obtain ⟨choice, member, equal⟩ := List.mem_map.mp included
  exact ⟨choice, member, congrArg Prod.fst equal⟩

theorem ofSelector_event (source : FiniteProbRecord B) (install : B → FiniteProbRecord A) (event : Event A) :
    SignedRatio.Equiv ((ofSelector source install).law.probVal event).toSignedRatio
      (source.rationalMean (fun choice => ((install choice).probVal event).toSignedRatio)) := by
  have eventLaw := QProb.toSignedRatio_congr (ofTickets_event_normalized (sampledTickets source install)
    ((sampledTickets_total source install).symm ▸ source.den_pos) event)
  refine SignedRatio.equiv_trans eventLaw ?_
  rw [QProb.toSignedRatio_listSum]
  simp only [sampledTickets, List.map_map, Function.comp_def, QProb.toSignedRatio_mul]
  let scale : SignedRatio := ⟨1, source.den, source.den_pos⟩
  let sum := rationalAtomSum source.atoms (fun choice => ((install choice).probVal event).toSignedRatio)
  have distributed := SignedRatio.mul_listSum scale
    (source.atoms.map (fun entry => SignedRatio.scaleNat entry.2 ((install entry.1).probVal event).toSignedRatio))
  rw [List.map_map] at distributed
  refine SignedRatio.equiv_trans ?_ (SignedRatio.equiv_trans (SignedRatio.equiv_symm distributed) ?_)
  · apply SignedRatio.listSum_map_congr
    intro entry
    have totals : totalTickets (source.atoms.map (fun entry => (install entry.1, entry.2))) = source.den :=
      sampledTickets_total source install
    simp only [Function.comp_def, scale, QProb.toSignedRatio, SignedRatio.Equiv, SignedRatio.mul,
      SignedRatio.scaleNat, FiniteProbRecord.probVal, totals, Int.natCast_mul, Int.one_mul]
  · change SignedRatio.Equiv (SignedRatio.mul scale sum) (SignedRatio.divideNat sum source.den source.den_pos)
    simp only [scale, SignedRatio.Equiv, SignedRatio.mul, SignedRatio.divideNat, Int.natCast_mul,
      Int.one_mul, Nat.mul_comm]

/-- Feasibility of a finite mixture follows from feasibility of its
leaves. The weights can be any exact rational selector law; feasibility
uses only the local moment equalities and the declared support. -/
theorem admissible_of_leaves [DecidableEq A] (problem : PartialMomentProblem A) (tree : RecordMixture A)
    (leavesFit : ∀ record ∈ tree.leaves, problem.Admissible ⟨record⟩) :
    problem.Admissible ⟨tree.law⟩ := by
  induction tree with
  | leaf record => exact leavesFit record (by simp [leaves])
  | mix first second left right positive ihFirst ihSecond =>
    exact problem.admissible_mixture ⟨first.law⟩ ⟨second.law⟩
      (ihFirst (fun record listed => leavesFit record (List.mem_append_left _ listed)))
      (ihSecond (fun record listed => leavesFit record (List.mem_append_right _ listed)))
      left right positive

end RecordMixture

namespace PartialMomentProblem

private theorem dot_catalogue_mixture (coefficients : Fin n → Int) (values : Fin k → Fin n → SignedRatio)
    (weights : Fin k → SignedRatio) :
    SignedRatio.Equiv (dot n coefficients
      (fun i => rationalObjective (fun j => values j i) weights))
      (SignedRatio.listSum ((List.finRange k).map (fun j => SignedRatio.mul (weights j)
        (dot n coefficients (values j))))) := by
  let row : Fin n → Fin k → SignedRatio := fun i j =>
    SignedRatio.mul (weights j) (SignedRatio.scaleInt (coefficients i) (values j i))
  refine SignedRatio.equiv_trans (dot_sum n coefficients _) ?_
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr (List.finRange n) _
    (fun i => SignedRatio.listSum ((List.finRange k).map (row i))) ?_) ?_
  · intro i
    have distributed := SignedRatio.mul_listSum ⟨coefficients i, 1, Nat.zero_lt_one⟩
      ((List.finRange k).map fun j => SignedRatio.mul (values j i) (weights j))
    rw [List.map_map] at distributed
    refine SignedRatio.equiv_trans distributed (SignedRatio.listSum_map_congr _ _ _ (fun j => ?_))
    change SignedRatio.Equiv
      (SignedRatio.mul ⟨coefficients i, 1, Nat.zero_lt_one⟩ (SignedRatio.mul (values j i) (weights j)))
      (SignedRatio.mul (weights j) (SignedRatio.mul ⟨coefficients i, 1, Nat.zero_lt_one⟩ (values j i)))
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_assoc _ _ _)) (SignedRatio.mul_comm _ _)
  · refine SignedRatio.equiv_trans (SignedRatio.listSum_swap (List.finRange n) (List.finRange k) row) ?_
    apply SignedRatio.listSum_map_congr
    intro j
    have distributed := SignedRatio.mul_listSum (weights j)
      ((List.finRange n).map fun i => SignedRatio.scaleInt (coefficients i) (values j i))
    rw [List.map_map] at distributed
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm distributed)
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm (dot_sum n coefficients (values j))))

private theorem catalogue_weighted_event [DecidableEq A] (problem : PartialMomentProblem A)
    (law : Distro A) (supported : law.AlmostSurely (fun value => value ∈ problem.cells))
    (weights : Fin problem.supportPoints.length → SignedRatio)
    (decomposes : ∀ i, SignedRatio.Equiv (gridMasses law problem.cells problem.default i)
      (rationalObjective (fun j => (problem.supportPoints.get j).2.values i) weights))
    (event : Event A) :
    SignedRatio.Equiv (SignedRatio.listSum ((List.finRange problem.supportPoints.length).map (fun j =>
      SignedRatio.mul (weights j)
        ((problem.lawOfSupportPoint (problem.supportPoints.get j)).distro.record.probVal event).toSignedRatio)))
      (law.record.probVal event).toSignedRatio := by
  let cells := problem.supportPoints
  let install := fun j : Fin cells.length => (problem.lawOfSupportPoint (cells.get j)).distro.record
  let response := problem.eventCoefficients event
  let sample := fun j : Fin cells.length => (cells.get j).2.values
  have terms : SignedRatio.Equiv
      (SignedRatio.listSum ((List.finRange cells.length).map (fun j =>
        SignedRatio.mul (weights j) ((install j).probVal event).toSignedRatio)))
      (SignedRatio.listSum ((List.finRange cells.length).map (fun j =>
        SignedRatio.mul (weights j) (dot problem.cells.length response (sample j))))) := by
    apply SignedRatio.listSum_map_congr
    intro j
    exact SignedRatio.mul_congr (SignedRatio.equiv_refl _)
      (SignedRatio.equiv_symm (problem.lawOfVector_event (sample j) (cells.get j).2.feasible event))
  have same := dot_congr problem.cells.length response _ _ decomposes
  exact SignedRatio.equiv_trans terms
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (dot_catalogue_mixture response sample weights))
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm same) (problem.gridMasses_event law supported event)))

/-- Sample an index into the exact catalogue. With indices as labels,
different catalogue entries retain separate weights even when their
laws happen to coincide. This is the selector used by independent
products to compute the evidence mass of each catalogue tuple. -/
def catalogueSelector [DecidableEq A] (problem : PartialMomentProblem A) (exactMoments : problem.HasExactMoments)
    (law : Distro A) (fit : problem.Admissible law) :
    {selector : FiniteProbRecord (Fin problem.supportPoints.length) //
      (⟨(RecordMixture.ofSelector selector (fun j =>
        (problem.lawOfSupportPoint (problem.supportPoints.get j)).distro.record)).law⟩ : Distro A).SameLaw law} := by
  let cells := problem.supportPoints
  let point := gridMasses law problem.cells problem.default
  have valid := problem.vectorOfLaw law fit.1 fit.2
  have nonempty : 0 < cells.length := by
    obtain ⟨entry, listed⟩ := problem.supportPoints_at_values point valid
    exact List.length_pos_of_mem listed
  let decomposition := problem.convexDecompose exactMoments point valid
  let selector := simplexIndexGrid cells.length nonempty decomposition.val decomposition.property.1
  let install := fun j : Fin cells.length => (problem.lawOfSupportPoint (cells.get j)).distro.record
  refine ⟨selector.record, fun event => ?_⟩
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event selector.record install event) ?_
  refine SignedRatio.equiv_trans (simplexIndexGrid_expectation cells.length nonempty
    decomposition.val decomposition.property.1 (fun j => ((install j).probVal event).toSignedRatio)) ?_
  exact problem.catalogue_weighted_event law fit.1 decomposition.val decomposition.property.2 event

/-- A feasible rational law shares its whole law with a finite mixture
of the problem's catalogue records. All leaves are feasible laws on
the original moment grid. -/
def catalogueMixture [DecidableEq A] (problem : PartialMomentProblem A) (exactMoments : problem.HasExactMoments)
    (law : Distro A) (fit : problem.Admissible law) :
    {tree : RecordMixture A // (⟨tree.law⟩ : Distro A).SameLaw law ∧
      ∀ record ∈ tree.leaves, ∃ entry ∈ problem.supportPoints,
        (problem.lawOfSupportPoint entry).distro.record = record} := by
  let cells := problem.supportPoints
  let point := gridMasses law problem.cells problem.default
  have valid := problem.vectorOfLaw law fit.1 fit.2
  have nonempty : 0 < cells.length := by
    obtain ⟨entry, listed⟩ := problem.supportPoints_at_values point valid
    exact List.length_pos_of_mem listed
  let default := cells.head (List.ne_nil_of_length_pos nonempty)
  let decomposition := problem.convexDecompose exactMoments point valid
  let selector := simplexGrid cells default decomposition.val decomposition.property.1 nonempty
  let install := fun entry => (problem.lawOfSupportPoint entry).distro.record
  let tree := RecordMixture.ofSelector selector.record install
  refine ⟨tree, ?_, ?_⟩
  · intro event
    apply (QProb.toSignedRatio_equiv_iff _ _).mp
    refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event selector.record install event) ?_
    have expected := simplexGrid_expectation cells default decomposition.val decomposition.property.1 nonempty
      (fun entry => ((install entry).probVal event).toSignedRatio)
    refine SignedRatio.equiv_trans expected ?_
    have entries (j : Fin cells.length) : cells.getD j.val default = cells.get j :=
      (List.getElem_eq_getD (h := j.isLt) default).symm
    refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr _ _ _ (fun j => ?_))
      (problem.catalogue_weighted_event law fit.1 decomposition.val decomposition.property.2 event)
    rw [entries]
    exact SignedRatio.equiv_refl _
  · intro record listed
    obtain ⟨choice, member, same⟩ := RecordMixture.ofSelector_leaf selector.record install record listed
    -- Either indexing the catalogue or using its first element keeps
    -- the label in the catalogue. This applies to zero tickets too.
    have inCells : choice.1 ∈ cells := by
      rcases List.mem_map.mp member with ⟨atom, _, equal⟩
      cases equal
      change cells.getD atom.1 default ∈ cells
      by_cases within : atom.1 < cells.length
      · rw [← List.getElem_eq_getD (h := within) default]
        exact List.getElem_mem within
      · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt within), Option.getD_none]
        exact List.head_mem _
    exact ⟨choice.1, inCells, same⟩

end PartialMomentProblem
end Thesis.Probability.Distros
