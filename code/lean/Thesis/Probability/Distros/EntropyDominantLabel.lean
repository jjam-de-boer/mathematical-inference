import Thesis.Probability.Distros.EntropyDominantMass
import Thesis.Probability.FiniteRecordSlicing

/-!
# Choosing one label per fibre

A tie among largest masses can be resolved by list order. Choosing a
label uses exact comparison of nonnegative rational masses. The
complement event is defined on seed labels themselves, so repeated
occurrences of one label contribute their combined mass. A null fibre
can contribute no mass to this event.
-/

namespace Thesis.Probability

open Distros FiniteProbRecord

private def heaviest (mass : A → QProb) : List A → Option A
  | [] => none
  | head :: rest =>
    match heaviest mass rest with
    | none => some head
    | some pick => if QProb.LE (mass pick) (mass head) then some head else some pick

private theorem heaviest_spec (mass : A → QProb) (cells : List A) :
    match heaviest mass cells with
    | none => cells = []
    | some pick => pick ∈ cells ∧ ∀ x ∈ cells, QProb.LE (mass x) (mass pick) := by
  induction cells with
  | nil => rfl
  | cons head rest ih =>
    cases found : heaviest mass rest with
    | none =>
      rw [found] at ih
      subst rest
      simp only [heaviest, List.mem_singleton, true_and]
      intro x same
      exact same ▸ QProb.le_refl _
    | some pick =>
      rw [found] at ih
      obtain ⟨selected, largest⟩ := ih
      simp only [heaviest, found]
      by_cases smaller : QProb.LE (mass pick) (mass head)
      · rw [if_pos smaller]
        refine ⟨.head _, fun x listed => ?_⟩
        rcases List.mem_cons.mp listed with rfl | other
        · exact QProb.le_refl _
        · exact QProb.le_trans (largest x other) smaller
      · rw [if_neg smaller]
        refine ⟨.tail _ selected, fun x listed => ?_⟩
        rcases List.mem_cons.mp listed with same | other
        · subst x
          rcases Nat.le_total ((mass head).num * (mass pick).den) ((mass pick).num * (mass head).den) with order | bad
          · exact order
          · exact False.elim (smaller bad)
        · exact largest x other

namespace Distros.Distro

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

/-- One largest-weight seed label at a readout, if its declared fibre
is nonempty. This uses singleton masses of the normalized seed record. -/
def dominantLabel (seed : Distro A) (f : A → B) (source : EntropyGrid A) (value : B) : Option A :=
  heaviest seed.pmf (source.fiber f value)

theorem dominantLabel_spec (seed : Distro A) (f : A → B) (source : EntropyGrid A) (value : B) :
    match seed.dominantLabel f source value with
    | none => source.fiber f value = []
    | some pick => pick ∈ source.fiber f value ∧
        ∀ x ∈ source.fiber f value, QProb.LE (seed.pmf x) (seed.pmf pick) :=
  heaviest_spec seed.pmf (source.fiber f value)

/-- The event that a label is discarded when only the selected label
of each fibre is retained. -/
def nondominant (seed : Distro A) (f : A → B) (source : EntropyGrid A) : Event A :=
  fun x => decide (seed.dominantLabel f source (f x) ≠ some x)

omit [DecidableEq A] in
private theorem embed_sum (values : List QProb) :
    ConstructiveReal.Equiv (ConstructiveReal.listSum (values.map fun p => ConstructiveReal.ofSignedRatio p.toSignedRatio))
      (ConstructiveReal.ofSignedRatio (QProb.listSum values).toSignedRatio) := by
  induction values with
  | nil => exact ConstructiveReal.equiv_refl _
  | cons head rest ih =>
    change ConstructiveReal.Equiv (ConstructiveReal.add (ConstructiveReal.ofSignedRatio head.toSignedRatio)
      (ConstructiveReal.listSum _)) (ConstructiveReal.ofSignedRatio (QProb.add head (QProb.listSum rest)).toSignedRatio)
    rw [QProb.toSignedRatio_add]
    exact ConstructiveReal.equiv_trans (ConstructiveReal.add_congr (ConstructiveReal.equiv_refl _) ih)
      (ConstructiveReal.ofSignedRatio_add _ _)

/-- In a declared fibre the selected label and discarded event account
for the whole readout mass, including when there was no label to select. -/
theorem dominantLabel_mass_split (seed : Distro A) (f : A → B) (source : EntropyGrid A) (value : B) :
    QProb.Equiv
      (QProb.add ((seed.dominantLabel f source value).elim QProb.zero seed.pmf)
        (seed.record.probVal (fibreEvent f (seed.nondominant f source) value)))
      ((seed.map f).pmf value) := by
  let chosen := seed.dominantLabel f source
  let discarded := seed.nondominant f source
  let event : Event A := fun x => decide (f x = value)
  let selected := fibreEvent f (complement discarded) value
  let rest := fibreEvent f discarded value
  have excludes : disjoint selected rest := by
    intro x first second
    have yes := (Bool.and_eq_true_iff.mp second).2
    have no := (Bool.and_eq_true_iff.mp first).2
    change (!(discarded x)) = true at no
    rw [yes] at no
    cases no
  have part : union selected rest = event := by
    funext x
    cases read : decide (f x = value) <;> cases drop : discarded x <;>
      simp [selected, rest, fibreEvent, complement, union, event, read, drop]
  have retained : QProb.Equiv (seed.record.probVal selected)
      ((chosen value).elim QProb.zero seed.pmf) := by
    have rules := seed.dominantLabel_spec f source value
    change (match chosen value with | none => _ | some _ => _) at rules
    cases decision : chosen value with
    | none =>
      change seed.dominantLabel f source value = none at decision
      have empty : selected = fun _ => false := by
        funext x
        by_cases belongs : f x = value
        · simp [selected, fibreEvent, complement, discarded, nondominant, belongs, decision]
        · simp [selected, fibreEvent, belongs]
      rw [empty]
      simpa only [chosen, decision, Option.elim] using seed.record.probVal_false
    | some pick =>
      rw [decision] at rules
      change seed.dominantLabel f source value = some pick at decision
      have matchRead := of_decide_eq_true (List.mem_filter.mp rules.1).2
      have one : selected = singletonEvent pick := by
        funext x
        by_cases same : x = pick
        · subst x
          simp [selected, fibreEvent, complement, discarded, nondominant, matchRead, decision, singletonEvent]
        · by_cases belongs : f x = value
          · simp [selected, fibreEvent, complement, discarded, nondominant, belongs, decision, same, Ne.symm same,
              singletonEvent]
          · simp [selected, fibreEvent, belongs, singletonEvent, same]
      rw [one]
      exact QProb.equiv_refl _
  have pieces := seed.record.probVal_union_disjoint selected rest excludes
  rw [part] at pieces
  have mapped := seed.record.map_probVal f (singletonEvent value)
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm retained) (QProb.equiv_refl _))
    (QProb.equiv_trans (QProb.equiv_symm pieces) (QProb.equiv_symm mapped))

/-- The seed probability lost by keeping one dominant label per fibre
is at most the conditional entropy of the seed given its readout, in bits.
This controls the combined mass of arbitrarily many rare labels. -/
theorem nondominant_le_conditionalEntropyMap (seed : Distro A) (f : A → B)
    (source : EntropyGrid A) (target : EntropyGrid B)
    (support : seed.AlmostSurely (fun x => x ∈ source.cells))
    (covers : ∀ x, f x ∈ target.cells) :
    ConstructiveReal.LE (ConstructiveReal.ofSignedRatio
      (seed.record.probVal (seed.nondominant f source)).toSignedRatio)
      (seed.conditionalEntropyMap f source target).interpret := by
  let chosen := seed.dominantLabel f source
  let cap : B → QProb := fun value => (chosen value).elim QProb.zero seed.pmf
  let total : B → QProb := fun value => QProb.listSum ((source.fiber f value).map seed.pmf)
  let discarded := seed.nondominant f source
  let lost := fun value => seed.record.probVal (fibreEvent f discarded value)
  have interval (value : B) :
      (∀ x ∈ source.fiber f value, QProb.LE (seed.pmf x) (cap value)) ∧ QProb.LE (cap value) (total value) := by
    have rules := seed.dominantLabel_spec f source value
    change (match chosen value with | none => _ | some _ => _) at rules
    cases decision : chosen value with
    | none =>
      rw [decision] at rules
      change source.fiber f value = [] at rules
      exact ⟨fun x listed => False.elim (List.not_mem_nil (a := x) (rules ▸ listed)),
        by simpa only [cap, decision, Option.elim] using QProb.zero_le (total value)⟩
    | some pick =>
      rw [decision] at rules
      obtain ⟨listed, largest⟩ := rules
      exact ⟨by simpa only [cap, decision, Option.elim] using largest, by
        simpa only [cap, decision, Option.elim] using
          QProb.le_listSum_of_mem ((source.fiber f value).map seed.pmf) (List.mem_map_of_mem listed)⟩
  have splitMass (value : B) : QProb.Equiv (QProb.add (cap value) (lost value)) (total value) :=
    QProb.equiv_trans (seed.dominantLabel_mass_split f source value)
      (seed.map_pmf_fiber_supported f source support value)
  have values := seed.conditionalEntropyMap_ge_outside f source target cap
    (fun value _ => (interval value).1) (fun value _ => (interval value).2)
  have mappedCell (value : B) : ConstructiveReal.Equiv (ConstructiveReal.ofSignedRatio (lost value).toSignedRatio)
      (ConstructiveReal.ofSignedRatio (SignedRatio.sub (total value).toSignedRatio (cap value).toSignedRatio)) := by
    apply (ConstructiveReal.ofSignedRatio_equiv_iff _ _).mpr
    have equality := QProb.toSignedRatio_congr (splitMass value)
    rw [QProb.toSignedRatio_add] at equality
    exact SignedRatio.equiv_symm (SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_symm equality)
      (SignedRatio.equiv_refl _)) (SignedRatio.equiv_trans
      (SignedRatio.add_congr (SignedRatio.add_comm _ _) (SignedRatio.equiv_refl _))
      (SignedRatio.equiv_trans (SignedRatio.add_assoc _ _ _) (SignedRatio.equiv_trans
        (SignedRatio.add_congr (SignedRatio.equiv_refl _) (by
          simp [SignedRatio.Equiv, SignedRatio.add, SignedRatio.neg, SignedRatio.zero, Int.neg_mul, Int.add_right_neg]))
        (SignedRatio.add_zero _)))))
  have sums := seed.record.probVal_equiv_listSum_covered_fibres f discarded target.cells target.distinct covers
  have distributed := embed_sum (target.cells.map lost)
  rw [List.map_map] at distributed
  have interpreted := (ConstructiveReal.ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr sums)
  have rearranged := ConstructiveReal.equiv_trans interpreted (ConstructiveReal.equiv_trans
    (ConstructiveReal.equiv_symm distributed) (ConstructiveReal.listSum_map_congr target.cells _ _ (fun value _ => mappedCell value)))
  exact (ConstructiveReal.le_congr (ConstructiveReal.equiv_symm rearranged) (ConstructiveReal.equiv_refl _)).mp values

end Distros.Distro
end Thesis.Probability
