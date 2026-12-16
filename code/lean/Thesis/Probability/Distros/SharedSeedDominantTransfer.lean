import Thesis.Probability.Distros.EntropyDominantLabel
import Thesis.Probability.Distros.SharedSeedTransferLedger

/-!
# Entropy control of modal transfers

For each accepted word, retain one largest seed label whose readout is
that word. If the readout masses are bounded below and the total mass
of the other labels is small, every retained label has substantial
weight. Its conditional rejection is then small, and a rejected
raw modal word is impossible. The union bound for two simultaneous
bit errors controls transfers from the retained labels. All remaining
labels are charged to the conditional entropy of the readout map.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance dominantWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

def modalMass (word : Word n) : QProb := (model.seed.map (code.modal model)).pmf word

def outsideMass : QProb := model.seed.record.probVal (model.seed.nondominant (code.modal model) model.grid)

def modalEntropy : ExactLog :=
  (model.seed.map (code.modal model)).entropy code.grid (code.modalSupport model)

def modalLoss : ExactLog :=
  model.seed.conditionalEntropyMap (code.modal model) model.grid code.grid

/-- Define the conditional entropy using the same readout as the
transfer ledger. The two parts add up to the exact seed cost. -/
theorem modal_entropy_chain :
    ExactLog.Equiv model.cost (ExactLog.add (code.modalEntropy model) (code.modalLoss model)) :=
  model.seed.entropy_map_chain_supported (code.modal model) model.grid code.grid
    model.support (code.modalSupport model) (fun z _ => code.modal_in model z)

theorem outsideMass_le_modalLoss :
    ConstructiveReal.LE (ConstructiveReal.ofSignedRatio (code.outsideMass model).toSignedRatio)
      (code.modalLoss model).interpret :=
  model.seed.nondominant_le_conditionalEntropyMap (code.modal model) model.grid code.grid
    model.support (code.modal_in model)

/-- The basic linear enclosure is unconditional on the seed. It compares
the readout with the target uniform cell after accounting for rejection
and the possible disagreement between readout and proposal. -/
theorem modal_pmf_error {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) :
    let reference : QProb := ⟨1, code.grid.cells.length, code.positive⟩
    let error := QProb.scale (n + 2) (code.rejection model)
    QProb.LE (code.modalMass model word) (QProb.add reference error) ∧
      QProb.LE reference (QProb.add (code.modalMass model word) error) := by
  let uniform := code.grid.uniform code.positive
  have eq := QProb.equiv_trans (fit.uniform (singletonEvent word))
    (show QProb.Equiv (uniform.pmf word) ⟨1, code.grid.cells.length, code.positive⟩ from
      (code.grid.uniform_pmf code.positive word listed) ▸ QProb.equiv_refl _)
  have both := model.conditioned_acceptedMode_event_bounds code.accept (fun _ => code.defaultWord)
    code.flip_rejected fit.supported (singletonEvent word)
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr eq (QProb.equiv_refl _)) both.2,
    QProb.le_congr eq (QProb.equiv_refl _) both.1⟩

-- Exact rational order reflects a common additive translation.
theorem le_cancel_common {a b c : QProb} (h : QProb.LE (QProb.add a c) (QProb.add b c)) :
    QProb.LE a b := by
  have signed := (SignedRatio.toSignedRatio_le_iff _ _).mpr h
  rw [QProb.toSignedRatio_add, QProb.toSignedRatio_add] at signed
  exact (SignedRatio.toSignedRatio_le_iff _ _).mp ((SignedRatio.add_le_add_right_iff _ _ _).mp signed)

/-- The selected dominant seed of any covered modal cell weighs at
least the declared floor. Consequently its actual product component
has an accepted raw mode and a conditional rejection bound. -/
theorem dominant_component_control (floor : QProb) (positive : 0 < floor.num)
    (room : ∀ word ∈ code.grid.cells,
      QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model word))
    (small : QProb.LT (QProb.scale (n + 1) (QProb.div (code.rejection model) floor positive)) QProb.one)
    (z : Z) (listed : z ∈ model.grid.cells)
    (retained : complement (model.seed.nondominant (code.modal model) model.grid) z = true) :
    code.accept (model.modalWord z) = true ∧
      QProb.LE ((model.component z).probVal (complement code.accept))
        (QProb.div (code.rejection model) floor positive) := by
  let value := code.modal model z
  let lost := model.seed.record.probVal (fibreEvent (code.modal model)
    (model.seed.nondominant (code.modal model) model.grid) value)
  have picked : model.seed.dominantLabel (code.modal model) model.grid value = some z := by
    change (!decide (model.seed.dominantLabel (code.modal model) model.grid value ≠ some z)) = true at retained
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] using retained
  have split := model.seed.dominantLabel_mass_split (code.modal model) model.grid value
  rw [picked] at split
  have lost_le : QProb.LE lost (code.outsideMass model) :=
    model.seed.record.probVal_mono _ _ (fun x found => (Bool.and_eq_true_iff.mp found).2)
  have enough : QProb.LE floor (model.seed.pmf z) :=
    le_cancel_common (QProb.le_trans (QProb.add_le_add (QProb.le_refl floor) lost_le)
      (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm split) (room value (code.modal_in model z))))
  have reject := code.component_rejection_le model z listed floor positive enough
  refine ⟨?_, reject⟩
  cases decision : code.accept (model.modalWord z)
  · have impossible := QProb.le_trans (model.one_le_reject_of_mode_reject z code.accept code.flip_rejected decision)
      (QProb.scale_le_scale (n + 1) reject)
    exact False.elim (Nat.not_lt_of_ge impossible small)
  · rfl

/-- If every modal cell can pay the mass outside the dominant labels
and still leave `floor`, then accepted transfers have the indicated
quadratic bound plus that outside mass. The smallness check prevents
a rejected raw mode from being counted among the controlled labels. -/
theorem transfer_le_of_dominant (floor : QProb) (positive : 0 < floor.num)
    (room : ∀ word ∈ code.grid.cells,
      QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model word))
    (small : QProb.LT (QProb.scale (n + 1) (QProb.div (code.rejection model) floor positive)) QProb.one) :
    QProb.LE (code.transfer model) (QProb.add (code.outsideMass model)
      (QProb.mul (QProb.scale (n*n) (QProb.div (code.rejection model) floor positive)) (code.rejection model))) := by
  let controlled : Event Z := complement (model.seed.nondominant (code.modal model) model.grid)
  have checks := code.dominant_component_control model floor positive room small
  have doubleComplement : (fun z => !controlled z) = model.seed.nondominant (code.modal model) model.grid := by
    funext z
    exact Bool.not_not _
  have estimate := code.transfer_le_of_controlled model controlled _ checks
  rw [doubleComplement] at estimate
  exact estimate

/-- If a modal cell's mass exceeds the entire nondominant mass by a
positive floor, it has a chosen label of at least that weight.
The proof also returns the exact readout and grid membership needed
to use the original product law at that label. -/
theorem exists_dominant_of_room (word : Word n) (floor : QProb) (positive : 0 < floor.num)
    (room : QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model word)) :
    ∃ z ∈ model.grid.cells, code.modal model z = word ∧
      model.seed.dominantLabel (code.modal model) model.grid word = some z ∧ QProb.LE floor (model.seed.pmf z) := by
  let f := code.modal model
  let selection := model.seed.dominantLabel f model.grid
  let loss := model.seed.record.probVal (fibreEvent f (model.seed.nondominant f model.grid) word)
  have reduced : QProb.LE loss (code.outsideMass model) :=
    model.seed.record.probVal_mono _ _ (fun _ found => (Bool.and_eq_true_iff.mp found).2)
  have accounting := model.seed.dominantLabel_mass_split f model.grid word
  have enough : QProb.LE floor ((selection word).elim QProb.zero model.seed.pmf) :=
    le_cancel_common (QProb.le_trans (QProb.add_le_add (QProb.le_refl floor) reduced)
      (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm accounting) room))
  have spec := model.seed.dominantLabel_spec f model.grid word
  change (match selection word with | none => _ | some _ => _) at spec
  cases decide : selection word with
  | none =>
    rw [decide] at enough
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le positive (by simpa [QProb.LE,QProb.zero] using enough)))
  | some z =>
    rw [decide] at spec enough
    have parts := List.mem_filter.mp spec.1
    exact ⟨z, parts.1, of_decide_eq_true parts.2, decide, enough⟩

/-- At that selected label the uniform-cell comparison charges only the
mass outside the selected label and the linear modal-readout error. -/
theorem dominant_mass_linear_lower {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) (z : Z)
    (selected : model.seed.dominantLabel (code.modal model) model.grid word = some z) :
    let reference : QProb := ⟨1,code.grid.cells.length,code.positive⟩
    QProb.LE reference (QProb.add (model.seed.pmf z)
      (QProb.add (QProb.scale (n+2) (code.rejection model)) (code.outsideMass model))) := by
  let f := code.modal model
  let lost := model.seed.record.probVal (fibreEvent f (model.seed.nondominant f model.grid) word)
  let e := QProb.scale (n+2) (code.rejection model)
  have split := model.seed.dominantLabel_mass_split f model.grid word
  change (model.seed.dominantLabel f model.grid word) = some z at selected
  rw [selected] at split
  have estimated : QProb.LE lost (code.outsideMass model) :=
    model.seed.record.probVal_mono _ _ (fun _ present => (Bool.and_eq_true_iff.mp present).2)
  have lower := (code.modal_pmf_error model fit word listed).2
  have both := QProb.add_le_add (QProb.add_le_add (QProb.le_refl (model.seed.pmf z)) estimated) (QProb.le_refl e)
  exact QProb.le_trans lower (QProb.le_congr (QProb.add_congr split (QProb.equiv_refl _))
    (QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))) both)


end Thesis.Probability.Distros.SharedSeedAcceptance.Code
