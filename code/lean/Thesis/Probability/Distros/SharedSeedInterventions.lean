import Thesis.Probability.Distros.SharedSeedModal
import Thesis.Probability.Distros.SharedSeedCostBounds
import Thesis.Probability.Distros.EntropyDataProcessing

/-!
# One shared seed and a binary intervention

The seed law is a field shared by all settings. A mechanism chooses a
row from that seed and, when permitted, the current switch value. Each
proposal is the product of the selected Bernoulli factors conditional
on the seed. The two settings therefore have the same seed entropy even
when their supported conditioned output laws differ.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions

open FiniteProbRecord FiniteProduct

universe u

local instance wordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

structure Model (Z : Type u) (n : Nat) [DecidableEq Z] where
  seed : Distro Z
  grid : EntropyGrid Z
  support : seed.AlmostSurely (fun z => z ∈ grid.cells)
  canRead : Fin n → Bool
  row : Z → Fin n → Bool → QProb
  bounded : ∀ z i s, QProb.LE (row z i s) QProb.one

variable {Z : Type u} [DecidableEq Z] {n : Nat}

def Model.chance (model : Model Z n) (z : Z) (i : Fin n) (setting : Bool) : QProb :=
  model.row z i (setting && model.canRead i)

def Model.atSetting (model : Model Z n) (setting : Bool) : Protocol Z n where
  seed := model.seed
  grid := model.grid
  support := model.support
  chance := fun z i => model.chance z i setting
  bounded := fun z i => model.bounded z i _

def Model.cost (model : Model Z n) : ExactLog := model.seed.entropy model.grid model.support

theorem Model.chance_of_fixed (model : Model Z n) (i : Fin n) (fixed : model.canRead i = false)
    (setting : Bool) (z : Z) : model.chance z i setting = model.row z i false := by
  simp only [Model.chance, fixed, Bool.and_false]

namespace Parity

def word (a b c : Bool) : Word 3 := Fin.cases a (Fin.cases b (fun _ => c))

@[simp] theorem word_first (a b c : Bool) : word a b c 0 = a := rfl
@[simp] theorem word_second (a b c : Bool) : word a b c 1 = b := rfl
@[simp] theorem word_third (a b c : Bool) : word a b c 2 = c := rfl

theorem word_ext (w : Word 3) : w = word (w 0) (w 1) (w 2) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  refine Fin.cases rfl (fun l => Fin.elim0 l) k

def accept (w : Word 3) : Bool := !(Bool.xor (Bool.xor (w 0) (w 1)) (w 2))

theorem separated (i : Fin 3) (w : Word 3) (approved : accept w = true) :
    accept (flipAt i w) = false := by
  have indices : i = 0 ∨ i = 1 ∨ i = 2 := by
    change i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩
    have bound := i.isLt
    have casesI : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    exact casesI.imp Fin.ext (fun last => last.imp Fin.ext Fin.ext)
  have flips (a b c : Bool) : accept (word a b c) = true → accept (flipAt i (word a b c)) = false := by
    rcases indices with equal | equal | equal <;> subst i <;>
      cases a <;> cases b <;> cases c <;> decide +kernel
  have equal := word_ext w
  have retained : accept (word (w 0) (w 1) (w 2)) = true := congrArg accept equal ▸ approved
  calc
    accept (flipAt i w) = accept (flipAt i (word (w 0) (w 1) (w 2))) := congrArg (fun x => accept (flipAt i x)) equal
    _ = false := flips _ _ _ retained

/-- The probability vectors in order `000,011,101,110` are `(2,0,1,1)/4`
and `(1,1,2,0)/4`. Entries with zero weight remain in the record. -/
def targetRows (setting : Bool) : Distro (Word 3) :=
  ⟨{
    atoms := if setting then
        [(word false false false, 1), (word false true true, 1),
          (word true false true, 2), (word true true false, 0)]
      else
        [(word false false false, 2), (word false true true, 0),
          (word true false true, 1), (word true true false, 1)]
    den := 4
    den_pos := by decide
    total_mass := by cases setting <;> decide
  }⟩

private def quarter : QProb := ⟨1, 4, by decide⟩

/-- The unique cell with mass above one quarter in each row has the switch
value in the first coordinate. In each row the opposite first bit can
therefore be used to bound any individual seed contributing to that bit. -/
theorem low_cell (setting : Bool) (w : Word 3) (first : w 0 = !setting) :
    QProb.LE ((targetRows setting).pmf w) quarter := by
  have byBits (s a b c : Bool) : a = !s → QProb.LE ((targetRows s).pmf (word a b c)) quarter := by
    cases s <;> cases a <;> cases b <;> cases c <;> decide +kernel
  rw [word_ext w]
  exact byBits setting (w 0) (w 1) (w 2) first

/-- Projection on the first bit gives exactly the same marginal in both
experimental rows. This marginal equality coexists with the gap in the
minimum entropy of shared seeds. -/
theorem same_first_marginal :
    ((targetRows false).map (fun w => w 0)).SameLaw ((targetRows true).map (fun w => w 0)) := by
  intro event
  cases f : event false <;> cases t : event true <;>
    simp only [Distro.map, map, targetRows, QProb.Equiv, probVal, eventMass, List.map_cons,
      List.map_nil, word_first, f, t, Bool.false_eq_true, if_false, if_true] <;> decide

/-- The supplied accepted output law is conditional on a supported test.
The two rejection bounds use the actual probability mass discarded by
the proposal separately in each setting. -/
structure Fits (model : Model Z 3) (epsilon : QProb) : Prop where
  supported : ∀ setting, (model.atSetting setting).proposal.EventPositive accept
  row : ∀ setting, (⟨(model.atSetting setting).proposal.conditionOn accept (supported setting)⟩ :
    Distro (Word 3)).SameLaw (targetRows setting)
  reject : ∀ setting, QProb.LE ((model.atSetting setting).proposal.probVal (complement accept)) epsilon

private def fallback (bit : Bool) : Word 3 := word bit false bit

private theorem fallback_accept (bit : Bool) : accept (fallback bit) = true := by cases bit <;> decide

private def readout (model : Model Z 3) (setting : Bool) : Z → Word 3 :=
  let protocol := model.atSetting setting
  protocol.acceptedMode accept (fun z => fallback (protocol.modalWord z 0))

/-- Repairing a rejected modal word with a parity word never changes its
first bit. Thus a fixed first mechanism makes the modal first bit agree
under both settings, even when acceptance is below one. -/
private theorem readout_first (model : Model Z 3) (setting : Bool) (z : Z) :
    readout model setting z 0 = (model.atSetting setting).modalWord z 0 := by
  cases h : accept ((model.atSetting setting).modalWord z) <;>
    simp only [readout, Protocol.acceptedMode, h, Bool.false_eq_true, if_false, if_true,
      fallback, word_first]

private theorem fixed_bit (model : Model Z 3) (fixed : model.canRead 0 = false) (z : Z) :
    ∀ setting, readout model setting z 0 = modalBit (model.row z 0 false) := by
  intro setting
  rw [readout_first]
  exact congrArg modalBit (model.chance_of_fixed 0 fixed setting z)

private theorem atom_le_modal (model : Model Z 3) (setting : Bool) (z : Z) :
    QProb.LE (model.seed.pmf z) ((model.seed.map (readout model setting)).pmf
      (readout model setting z)) := by
  have mapped :=  model.seed.record.map_probVal (readout model setting)
    (singletonEvent (readout model setting z))
  refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm mapped) ?_
  apply model.seed.record.probVal_mono
  intro label appears
  change decide (label = z) = true at appears
  rw [of_decide_eq_true appears]
  exact decide_eq_true rfl

/-- In a restricted protocol every seed label has mass at most
`1/4 + 5ε`. To see this, choose the setting opposite the seed's fixed
first modal bit. In that setting its modal word has target mass at most
one quarter. The modal comparison adds at most five times the actual
rejection. This argument uses the aggregated label PMF, so ticket
repetitions do not weaken the bound. -/
theorem restricted_mass (model : Model Z 3) (fixed : model.canRead 0 = false)
    (epsilon : QProb) (fit : Fits model epsilon) (z : Z) :
    QProb.LE (model.seed.pmf z) (QProb.add quarter (QProb.scale 5 epsilon)) := by
  let bit := modalBit (model.row z 0 false)
  let setting := !bit
  let output := readout model setting z
  have opposite : output 0 = !setting := (fixed_bit model fixed z setting).trans (Bool.not_not bit).symm
  let protocol := model.atSetting setting
  let event := singletonEvent output
  have bound := protocol.conditioned_acceptedMode_event_bounds accept
    (fun z => fallback (protocol.modalWord z 0)) separated (fit.supported setting) event
  have exactTarget := fit.row setting event
  have modalBound : QProb.LE (((model.seed.map (readout model setting)).pmf output))
      (QProb.add ((targetRows setting).pmf output)
        (QProb.scale 5 (protocol.proposal.probVal (complement accept)))) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr exactTarget (QProb.equiv_refl _)) bound.2
  have errorBound : QProb.LE (QProb.scale 5 (protocol.proposal.probVal (complement accept)))
      (QProb.scale 5 epsilon) := by
    change 5 * (protocol.proposal.probVal (complement accept)).num * epsilon.den ≤
      5 * epsilon.num * (protocol.proposal.probVal (complement accept)).den
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 5 (fit.reject setting)
  exact QProb.le_trans (atom_le_modal model setting z) (QProb.le_trans modalBound
    (QProb.add_le_add (low_cell setting output opposite) errorBound))

/-- The shared seed in the restricted model costs at least two bits at
certain acceptance. The independent coordinates and no-single-flip
geometry are needed to turn a seed atom into a modal word; the identical
first-bit marginals alone would not give this lower bound. -/
theorem restricted_certain (model : Model Z 3) (fixed : model.canRead 0 = false)
    (fit : Fits model QProb.zero) : ExactLog.LE (ExactLog.ofSignedRatio ⟨2, 1, by decide⟩) model.cost := by
  have cap (z : Z) (_ : z ∈ model.grid.cells) : QProb.LE (model.seed.pmf z) quarter :=
    QProb.le_congr (QProb.equiv_refl _) (by decide :
      QProb.Equiv (QProb.add quarter (QProb.scale 5 QProb.zero)) quarter)
      (restricted_mass model fixed QProb.zero fit z)
  have cost := (model.atSetting false).log_inv_cap_le_cost quarter (by decide) cap
  exact (ExactLog.le_congr (by decide) (ExactLog.equiv_refl _)).mp cost

/-- As long as each rejection rate is at most `1/160`, the per-label
cap is at most `9/32`. Its exact logarithmic cost bound exceeds `7/4`
bits, a convenient rational separator for the responsive witness. -/
theorem restricted_near_certain (model : Model Z 3) (fixed : model.canRead 0 = false)
    (epsilon : QProb) (small : QProb.LE epsilon ⟨1, 160, by decide⟩) (fit : Fits model epsilon) :
    ExactLog.LE (ExactLog.ofSignedRatio ⟨7, 4, by decide⟩) model.cost := by
  let cap : QProb := ⟨9, 32, by decide⟩
  have scaled : QProb.LE (QProb.scale 5 epsilon) (QProb.scale 5 ⟨1, 160, by decide⟩) := by
    change 5 * epsilon.num * 160 ≤ 5 * 1 * epsilon.den
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 5 small
  have bounded (z : Z) (_ : z ∈ model.grid.cells) : QProb.LE (model.seed.pmf z) cap := by
    have upper := QProb.add_le_add (QProb.le_refl quarter) scaled
    exact QProb.le_trans (restricted_mass model fixed epsilon fit z) (QProb.le_congr
      (QProb.equiv_refl _) (by decide : QProb.Equiv (QProb.add quarter (QProb.scale 5 ⟨1, 160, by decide⟩)) cap) upper)
  have cost := (model.atSetting false).log_inv_cap_le_cost cap (by decide) bounded
  exact ExactLog.le_trans (by decide +kernel) cost

private def grid : EntropyGrid (Word 3) := ⟨
  [word false false false, word false true true, word true false true, word true true false], by decide⟩

private theorem mem_of_accept (w : Word 3) (good : accept w = true) : w ∈ grid.cells := by
  have forBits (a b c : Bool) : accept (word a b c) = true → word a b c ∈ grid.cells := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  have equal := word_ext w
  have chosen : accept (word (w 0) (w 1) (w 2)) = true := congrArg accept equal ▸ good
  exact equal.symm ▸ forBits _ _ _ chosen

private theorem rowSupport (setting : Bool) : (targetRows setting).AlmostSurely (fun w => w ∈ grid.cells) := by
  intro atom listed _
  cases setting <;>
    simp only [targetRows, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, if_false, if_true] at listed <;>
    rcases listed with rfl | rfl | rfl | rfl <;> decide

private theorem readout_mem (model : Model Z 3) (setting : Bool) (z : Z) : readout model setting z ∈ grid.cells :=
  mem_of_accept _ ((model.atSetting setting).acceptedMode_accepted accept _ (fun _ => fallback_accept _) z)

private theorem readout_support (model : Model Z 3) (setting : Bool) :
    (model.seed.map (readout model setting)).AlmostSurely (fun w => w ∈ grid.cells) := by
  intro atom listed _
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp listed
  exact readout_mem model setting source.1

private theorem readout_certain_sameLaw (model : Model Z 3) (fit : Fits model QProb.zero) (setting : Bool) :
    (model.seed.map (readout model setting)).SameLaw (targetRows setting) := by
  let protocol := model.atSetting setting
  let rejection := protocol.proposal.probVal (complement accept)
  have null : QProb.Equiv rejection QProb.zero := Nat.le_antisymm (fit.reject setting) (QProb.zero_le _)
  have cancel (t : QProb) : QProb.Equiv (QProb.add t (QProb.scale 5 rejection)) t := by
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ?_) (QProb.add_zero _)
    exact QProb.equiv_trans (QProb.scale_congr 5 null) (by decide)
  intro event
  let ν := (model.seed.map (readout model setting)).record.probVal event
  let accepted := (protocol.proposal.conditionOn accept (fit.supported setting)).probVal event
  have bounds := protocol.conditioned_acceptedMode_event_bounds accept
    (fun z => fallback (protocol.modalWord z 0)) separated (fit.supported setting) event
  have first : QProb.LE accepted ν := QProb.le_congr (QProb.equiv_refl _) (cancel ν) bounds.1
  have other : QProb.LE ν accepted := QProb.le_congr (QProb.equiv_refl _) (cancel accepted) bounds.2
  exact QProb.equiv_trans (Nat.le_antisymm other first) (fit.row setting event)

/-- Even with every mechanism responsive, certain acceptance costs at
least the entropy of the first attained row, exactly `3/2` bits. -/
theorem responsive_certain_lower (model : Model Z 3) (fit : Fits model QProb.zero) :
    ExactLog.LE (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) model.cost := by
  have law := readout_certain_sameLaw model fit false
  have equal := Distro.entropy_sameLaw law grid (readout_support model false) (rowSupport false)
  have bits : ExactLog.Equiv ((targetRows false).entropy grid (rowSupport false))
      (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) := by decide +kernel
  have bound := model.seed.entropy_map_le_supported (readout model false) model.grid grid model.support
    (readout_support model false) (fun z _ => readout_mem model false z)
  exact (ExactLog.le_congr (ExactLog.equiv_trans equal bits) (ExactLog.equiv_refl _)).mp bound

private def A : Word 3 := word false false false
private def B : Word 3 := word false true true
private def C : Word 3 := word true false true
private def D : Word 3 := word true true false

private def responsiveRead (z : Fin 3) (setting : Bool) : Word 3 :=
  match z.val with
  | 0 => if setting then C else A
  | 1 => if setting then A else C
  | _ => if setting then B else D

private def restrictedRead (z : Fin 4) (setting : Bool) : Word 3 :=
  match z.val with
  | 0 => A
  | 1 => if setting then B else A
  | 2 => C
  | _ => if setting then C else D

private def finiteGrid (m : Nat) : EntropyGrid (Fin m) := ⟨List.finRange m, finRange_nodup m⟩

private def responsiveSeed : Distro (Fin 3) :=
  ⟨{ atoms := [(0, 2), (1, 1), (2, 1)], den := 4, den_pos := by decide, total_mass := by decide }⟩

private def restrictedSeed : Distro (Fin 4) := (finiteGrid 4).uniform (by decide)

/-- The responsive witness reuses a seed of weights `(2,1,1)/4`. In each
setting it assigns a different word to each live seed. With jitter enabled,
only the last bit can flip, with probability `1/160` at every seed and
setting. Such a flip always fails parity, so acceptance rescales every
accepted cell equally. The private jitter adds no shared seed entropy. -/
def responsiveWitness (jitter : Bool) : Model (Fin 3) 3 where
  seed := responsiveSeed
  grid := finiteGrid 3
  support := fun atom _ _ => List.mem_finRange atom.1
  canRead := fun _ => true
  row := fun z i setting =>
    if jitter && decide (i = 2) then
      if responsiveRead z setting i then ⟨159, 160, by decide⟩ else ⟨1, 160, by decide⟩
    else if responsiveRead z setting i then QProb.one else QProb.zero
  bounded := by
    intro z i setting
    cases h : jitter && decide (i = 2) <;> cases b : responsiveRead z setting i <;>
      decide

/-- With a fixed first mechanism, the four equiprobable seeds take
output pairs `(A,A)`, `(A,B)`, `(C,C)`, `(D,C)`. These are the four
possible positive pairs at certainty: the target zeros eliminate the
other words and the common first bit precludes crossing its partition. -/
def restrictedWitness : Model (Fin 4) 3 where
  seed := restrictedSeed
  grid := finiteGrid 4
  support := fun atom _ _ => List.mem_finRange atom.1
  canRead := fun i => decide (i ≠ 0)
  row := fun z i setting => if restrictedRead z setting i then QProb.one else QProb.zero
  bounded := by
    intro z i setting
    cases restrictedRead z setting i <;> decide

/-- `responsiveWitness` uses the same three seed labels with or without
jitter, so both versions have exactly the sharp certain cost. -/
theorem responsiveWitness_cost (jitter : Bool) : ExactLog.Equiv (responsiveWitness jitter).cost
    (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) := by cases jitter <;> decide +kernel

theorem restrictedWitness_cost : ExactLog.Equiv restrictedWitness.cost
    (ExactLog.ofSignedRatio ⟨2, 1, by decide⟩) := by decide +kernel

theorem restrictedWitness_fixed : restrictedWitness.canRead 0 = false := by decide

def referenceRejection (jitter : Bool) : QProb := if jitter then ⟨1, 160, by decide⟩ else QProb.zero

theorem responsiveWitness_rejection (jitter setting : Bool) : QProb.Equiv
    (((responsiveWitness jitter).atSetting setting).proposal.probVal (complement accept)) (referenceRejection jitter) := by
  cases jitter <;> cases setting <;> decide +kernel

private theorem responsiveEvidence (jitter setting : Bool) :
    ((responsiveWitness jitter).atSetting setting).proposal.EventPositive accept := by
  cases jitter <;> cases setting <;> decide +kernel

set_option maxHeartbeats 1500000 in
private theorem responsiveRows (jitter setting a b c : Bool) : QProb.Equiv
    ((⟨((responsiveWitness jitter).atSetting setting).proposal.conditionOn accept
      (responsiveEvidence jitter setting)⟩ : Distro (Word 3)).pmf (word a b c))
    ((targetRows setting).pmf (word a b c)) := by
  cases jitter <;> cases setting <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem responsiveWitness_fits (jitter : Bool) : Fits (responsiveWitness jitter) (referenceRejection jitter) := by
  have rate (setting : Bool) :
      QProb.LE (((responsiveWitness jitter).atSetting setting).proposal.probVal (complement accept))
        (referenceRejection jitter) := QProb.le_congr
          (QProb.equiv_symm (responsiveWitness_rejection jitter setting))
          (QProb.equiv_refl (referenceRejection jitter)) (QProb.le_refl (referenceRejection jitter))
  refine ⟨responsiveEvidence jitter, ?_, rate⟩
  intro setting
  apply Distro.sameLaw_of_pmf
  intro output
  rw [word_ext output]
  exact responsiveRows jitter setting (output 0) (output 1) (output 2)

private theorem restrictedEvidence (setting : Bool) :
    (restrictedWitness.atSetting setting).proposal.EventPositive accept := by cases setting <;> decide +kernel

set_option maxHeartbeats 1000000 in
private theorem restrictedRows (setting a b c : Bool) : QProb.Equiv
    ((⟨(restrictedWitness.atSetting setting).proposal.conditionOn accept
      (restrictedEvidence setting)⟩ : Distro (Word 3)).pmf (word a b c))
    ((targetRows setting).pmf (word a b c)) := by
  cases setting <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem restrictedWitness_fits : Fits restrictedWitness QProb.zero := by
  refine ⟨restrictedEvidence, ?_, ?_⟩
  · intro setting
    apply Distro.sameLaw_of_pmf
    intro output
    rw [word_ext output]
    exact restrictedRows setting (output 0) (output 1) (output 2)
  · intro setting
    cases setting <;> decide +kernel

/-- The full interval of permitted rejection has a strict cost separation.
The certain responsive witness is valid at every threshold in it. The
positive-jitter witness attains the upper endpoint of the allowed
rejection range under both surgeries, also at cost `3/2` bits. -/
theorem separation (model : Model Z 3) (fixed : model.canRead 0 = false) (epsilon : QProb)
    (small : QProb.LE epsilon (referenceRejection true)) (fit : Fits model epsilon) :
    ¬ ExactLog.LE model.cost (responsiveWitness false).cost := by
  intro reversed
  have lower := restricted_near_certain model fixed epsilon small fit
  have compared := ExactLog.le_trans lower reversed
  have impossible := (ExactLog.le_congr (ExactLog.equiv_refl _) (responsiveWitness_cost false)).mp compared
  exact (by decide +kernel : ¬ ExactLog.LE (ExactLog.ofSignedRatio ⟨7, 4, by decide⟩)
    (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩)) impossible

end Parity
end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions
