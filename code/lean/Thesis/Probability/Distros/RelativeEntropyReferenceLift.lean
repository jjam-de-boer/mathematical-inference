import Thesis.Probability.Distros.EntropyFibreJoin
import Thesis.Probability.Distros.RelativeEntropyFibreConditioning

/-!
# Relative-entropy projection through a finite quotient

Fix a reference on descriptions and take its pushforward as the reference
on meanings. A supported coarse law lifts by changing the class masses
while keeping the reference's conditional law at every live class. This
attains exactly the coarse divergence. It follows that constraints on
class laws alone can be optimized at the coarse resolution and lifted.

The results compare the repo's finite rational laws and their exact-log
objectives. A supplied minimizer is transported when one exists. Arbitrary
constraints need not attain a rational minimizer.
-/

namespace Thesis.Probability.Distros

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

structure ReferenceRefinement (A : Type u) (B : Type v) where
  source : EntropyGrid A
  target : EntropyGrid B
  meaning : A → B
  covers : ∀ cell ∈ source.cells, meaning cell ∈ target.cells
  reference : Distro A
  supported : reference.AlmostSurely (fun cell => cell ∈ source.cells)

namespace ReferenceRefinement

variable (R : ReferenceRefinement A B)

def coarseReference : Distro B := R.reference.map R.meaning

/-- Zero reference masses stay zero. These subtypes contain exactly the
laws for which the objective is finite on the stated grid. -/
def Fine :=
  {p : Distro A // p.AlmostSurely (fun cell => cell ∈ R.source.cells) ∧
    p.GridAbsolutelyContinuous R.reference R.source}

def Coarse :=
  {p : Distro B // p.AlmostSurely (fun cell => cell ∈ R.target.cells) ∧
    p.GridAbsolutelyContinuous R.coarseReference R.target}

omit [DecidableEq A] [DecidableEq B] in
private theorem mapSupported (law : Distro A) (supported : law.AlmostSurely (fun cell => cell ∈ R.source.cells)) :
    (law.map R.meaning).AlmostSurely (fun cell => cell ∈ R.target.cells) := by
  intro atom member live
  have mapped : atom ∈ law.record.atoms.map (fun entry => (R.meaning entry.1, entry.2)) := member
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp mapped
  exact R.covers original.1 (supported original listed live)

def project (law : R.Fine) : R.Coarse :=
  ⟨law.val.map R.meaning, R.mapSupported law.val law.property.1,
    law.val.map_gridAbsolutelyContinuous R.reference R.meaning R.source R.target
      law.property.1 R.supported law.property.2⟩

def fineKL (law : R.Fine) : ExactLog :=
  law.val.relativeEntropyOnSupport R.reference R.source law.property.1 R.supported law.property.2

def coarseKL (law : R.Coarse) : ExactLog :=
  law.val.relativeEntropyOnSupport R.coarseReference R.target law.property.1
    (R.mapSupported R.reference R.supported) law.property.2

private theorem pmf_off_grid {X : Type w} [DecidableEq X] (law : Distro X) (grid : EntropyGrid X)
    (supported : law.AlmostSurely (fun cell => cell ∈ grid.cells)) (cell : X) (outside : cell ∉ grid.cells) :
    QProb.Equiv (law.pmf cell) QProb.zero :=
  law.pmf_zero_of_almostSure_ne cell (fun atom listed live same => outside (same ▸ supported atom listed live))

omit [DecidableEq A] in
private theorem referenceLive (law : R.Coarse) (b : B) (live : 0 < (law.val.pmf b).num) :
    R.reference.record.EventPositive (fibreEvidence R.meaning b) := by
  have listed : b ∈ R.target.cells := by
    by_cases inside : b ∈ R.target.cells
    · exact inside
    · exact False.elim (Nat.lt_irrefl 0 ((QProb.equiv_num_pos_iff
        (pmf_off_grid law.val R.target law.property.1 b inside)).mp live))
  exact (QProb.equiv_num_pos_iff (R.reference.map_pmf R.meaning b)).mp (law.property.2 b listed live)

private def referenceRow (law : R.Coarse) (b : B) (live : 0 < (law.val.pmf b).num) : Distro A :=
  fibreConditional R.reference R.meaning b (R.referenceLive law b live)

omit [DecidableEq A] in
private theorem referenceRow_fits (law : R.Coarse) (b : B) (live : 0 < (law.val.pmf b).num) :
    (R.referenceRow law b live).AlmostSurely (fun cell => R.meaning cell = b) :=
  fibreConditional_readout R.reference R.meaning b (R.referenceLive law b live)

private def joined (law : R.Coarse) : Distro A :=
  joinFibres law.val R.target law.property.1 (R.referenceRow law) R.reference

/-- Lift each live class using the reference conditional. A null reference
class cannot acquire positive weight by this construction. -/
def lift (law : R.Coarse) : R.Fine := by
  have positiveSupport : (R.joined law).AlmostSurely (fun cell => cell ∈ (R.reference.positiveGrid R.source).cells) := by
    apply joinFibres_support
    intro b live atom listed positive
    have fibreSupport := fibreConditional_support R.reference R.meaning (R.reference.positiveGrid R.source)
      (R.reference.positiveGrid_support R.source R.supported) b (R.referenceLive law b live)
    exact (List.mem_filter.mp (fibreSupport atom listed positive)).1
  refine ⟨R.joined law, fun atom listed positive =>
    ((R.reference.mem_positiveGrid R.source atom.1).mp (positiveSupport atom listed positive)).1, ?_⟩
  intro cell member live
  by_cases qLive : 0 < (R.reference.pmf cell).num
  · exact qLive
  · have outside : cell ∉ (R.reference.positiveGrid R.source).cells :=
      fun occurs => qLive ((R.reference.mem_positiveGrid R.source cell).mp occurs).2
    exact False.elim (Nat.lt_irrefl 0 ((QProb.equiv_num_pos_iff
      (pmf_off_grid (R.joined law) (R.reference.positiveGrid R.source) positiveSupport cell outside)).mp live))

theorem project_lift (law : R.Coarse) : (R.project (R.lift law)).val.SameLaw law.val := by
  apply Distro.sameLaw_of_pmf
  intro b
  by_cases listed : b ∈ R.target.cells
  · exact QProb.equiv_trans ((R.joined law).map_pmf R.meaning b)
      (joinFibres_mass law.val R.target law.property.1 R.meaning (R.referenceRow law)
        R.reference (R.referenceRow_fits law) b listed)
  · exact QProb.equiv_trans (pmf_off_grid _ _ (R.project (R.lift law)).property.1 b listed)
      (QProb.equiv_symm (pmf_off_grid law.val R.target law.property.1 b listed))

/-- The nonnegative difference between fine divergence and divergence
seen by the quotient. A high loss means the fine law disagrees with the
reference inside its live classes, regardless of agreement on class mass. -/
def loss (law : R.Fine) : ExactLog :=
  ExactLog.listSum (R.target.cells.map fun b => weightedConditionalKL
    (law.val.fiberMassPairs R.reference R.source R.meaning b))

theorem chain (law : R.Fine) :
    ExactLog.Equiv (R.fineKL law) (ExactLog.add (R.coarseKL (R.project law)) (R.loss law)) :=
  law.val.relativeEntropy_map_chain R.reference R.meaning R.source R.target
    law.property.1 R.supported (R.project law).property.1 (R.mapSupported R.reference R.supported)
    R.covers law.property.2

theorem coarse_le_fine (law : R.Fine) : ExactLog.LE (R.coarseKL (R.project law)) (R.fineKL law) := by
  apply (ExactLog.le_congr (ExactLog.equiv_refl _) (R.chain law)).mpr
  apply ExactLog.le_add_of_nonneg_right
  exact ExactLog.listSum_map_nonnegative _ _ (fun b _ => law.val.weightedConditionalKL_nonnegative
    R.reference R.source R.meaning b law.property.2 law.property.1 R.supported)

theorem loss_lift (law : R.Coarse) : ExactLog.Equiv (R.loss (R.lift law)) ExactLog.zero := by
  have terms := ExactLog.listSum_map_congr R.target.cells
    (fun b => weightedConditionalKL ((R.lift law).val.fiberMassPairs R.reference R.source R.meaning b))
    (fun _ => ExactLog.zero) (fun b listed => by
      by_cases live : 0 < (law.val.pmf b).num
      · obtain ⟨measured, matchReference⟩ := joinFibres_condition law.val R.target law.property.1
          R.meaning (R.referenceRow law) R.reference (R.referenceRow_fits law) b listed live
        exact ((R.lift law).val.weightedConditionalKL_zero_iff R.reference R.source R.meaning b
          (R.lift law).property.2 (R.lift law).property.1 R.supported measured (R.referenceLive law b live)).mpr
          matchReference
      · have mass := joinFibres_mass law.val R.target law.property.1 R.meaning (R.referenceRow law)
          R.reference (R.referenceRow_fits law) b listed
        have null := fun liveHere => live ((QProb.equiv_num_pos_iff mass).mp liveHere)
        change ExactLog.Equiv (weightedConditionalKL ((R.lift law).val.fiberMassPairs R.reference R.source R.meaning b)) _
        rw [(R.lift law).val.weightedConditionalKL_null R.reference R.source R.meaning b (R.lift law).property.1 null]
        exact ExactLog.equiv_refl _)
  rw [ExactLog.listSum_map_zero] at terms
  exact terms

omit [DecidableEq A] in
theorem coarseKL_congr {p q : R.Coarse} (same : p.val.SameLaw q.val) :
    ExactLog.Equiv (R.coarseKL p) (R.coarseKL q) :=
  Distro.relativeEntropy_sameLaw same (fun _ => QProb.equiv_refl _)
    (R.coarseReference.positiveGrid R.target) (p.property.2.support p.property.1) (q.property.2.support q.property.1)
    (R.coarseReference.positiveGrid_support R.target (R.mapSupported R.reference R.supported))
    (R.coarseReference.positiveGrid_support R.target (R.mapSupported R.reference R.supported))
    (R.coarseReference.positiveGrid_positive R.target) (R.coarseReference.positiveGrid_positive R.target)

/-- The lift attains the coarse objective exactly, including supported
faces with zero-mass classes. -/
theorem lift_KL (law : R.Coarse) : ExactLog.Equiv (R.fineKL (R.lift law)) (R.coarseKL law) := by
  have split := ExactLog.add_congr (R.coarseKL_congr (R.project_lift law)) (R.loss_lift law)
  rw [ExactLog.add_zero] at split
  exact ExactLog.equiv_trans (R.chain (R.lift law)) split

/-- If a proposed coarse reference agrees with the fine reference's
unconstrained projection, its law is forced. Any requirement of agreement
for all coarse constraints includes this unconstrained case. -/
theorem coarseReference_forced (proposed : R.Coarse)
    (optimal : ∀ competitor : R.Coarse, ExactLog.LE (R.coarseKL proposed) (R.coarseKL competitor)) :
    proposed.val.SameLaw R.coarseReference := by
  let base : R.Coarse := R.project ⟨R.reference, R.supported, Distro.GridAbsolutelyContinuous.refl R.reference R.source⟩
  have refSupport := R.mapSupported R.reference R.supported
  have ownZero : ExactLog.Equiv (R.coarseKL base) ExactLog.zero :=
    (base.val.relativeEntropyOnSupport_zero_iff R.coarseReference R.target base.property.1 refSupport
      base.property.2).mpr (fun _ => QProb.equiv_refl _)
  have nonnegative := proposed.val.relativeEntropyOnSupport_nonnegative R.coarseReference R.target
    proposed.property.1 refSupport proposed.property.2
  exact (proposed.val.relativeEntropyOnSupport_zero_iff R.coarseReference R.target
    proposed.property.1 refSupport proposed.property.2).mp ((ExactLog.equiv_iff_le _ _).mpr
      ⟨(ExactLog.le_congr (ExactLog.equiv_refl _) ownZero).mp (optimal base), nonnegative⟩)

variable (admissible : Distro B → Prop)

/-- Any attained coarse optimizer solves the fine problem with constraints
on meanings, provided the constraint respects equality of the coarse law. -/
theorem lift_minimizer (respects : ∀ {p q : Distro B}, p.SameLaw q → admissible p → admissible q)
    (best : R.Coarse) (fits : admissible best.val)
    (optimal : ∀ competitor : R.Coarse, admissible competitor.val → ExactLog.LE (R.coarseKL best) (R.coarseKL competitor)) :
    admissible (R.project (R.lift best)).val ∧
      ∀ competitor : R.Fine, admissible (R.project competitor).val →
        ExactLog.LE (R.fineKL (R.lift best)) (R.fineKL competitor) :=
  ⟨respects (fun event => QProb.equiv_symm (R.project_lift best event)) fits,
    fun competitor permitted => (ExactLog.le_congr (R.lift_KL best) (ExactLog.equiv_refl _)).mpr
      (ExactLog.le_trans (optimal (R.project competitor) permitted) (R.coarse_le_fine competitor))⟩

/-- Conversely the projection of an attained fine optimizer solves the
coarse problem, since every supported coarse competitor admits a lift. -/
theorem project_minimizer (respects : ∀ {p q : Distro B}, p.SameLaw q → admissible p → admissible q)
    (best : R.Fine)
    (optimal : ∀ competitor : R.Fine, admissible (R.project competitor).val →
      ExactLog.LE (R.fineKL best) (R.fineKL competitor))
    (competitor : R.Coarse) (fits : admissible competitor.val) :
    ExactLog.LE (R.coarseKL (R.project best)) (R.coarseKL competitor) := by
  have permitted := respects (fun event => QProb.equiv_symm (R.project_lift competitor event)) fits
  exact ExactLog.le_trans (R.coarse_le_fine best)
    ((ExactLog.le_congr (ExactLog.equiv_refl _) (R.lift_KL competitor)).mp (optimal (R.lift competitor) permitted))

open FiniteProbRecord in
/-- Locality in its conditional form. A piece of evidence that merely
changes class masses leaves the reference proportions inside each
remaining live class intact. -/
def RetainsReferenceRows (law : R.Fine) : Prop :=
  ∀ b ∈ R.target.cells, ∀ live : law.val.record.EventPositive (fibreEvidence R.meaning b),
    ∃ baseline : R.reference.record.EventPositive (fibreEvidence R.meaning b),
      (fibreConditional law.val R.meaning b live).SameLaw (fibreConditional R.reference R.meaning b baseline)

theorem lift_retainsReferenceRows (coarse : R.Coarse) :
    R.RetainsReferenceRows (R.lift coarse) := by
  intro b listed live
  have mass := joinFibres_mass coarse.val R.target coarse.property.1 R.meaning
    (R.referenceRow coarse) R.reference (R.referenceRow_fits coarse) b listed
  have supported := (QProb.equiv_num_pos_iff mass).mp live
  obtain ⟨measured, condition⟩ := joinFibres_condition coarse.val R.target coarse.property.1 R.meaning
    (R.referenceRow coarse) R.reference (R.referenceRow_fits coarse) b listed supported
  exact ⟨R.referenceLive coarse b supported, condition⟩

open FiniteProbRecord in
/-- Once the class masses are fixed, reference-row locality forces the
complete fine law. This statement refers to actual conditional laws
and their support and contains no entropy optimization premise. -/
theorem lift_unique_from_locality (coarse : R.Coarse) (candidate : R.Fine)
    (classes : (R.project candidate).val.SameLaw coarse.val)
    (retained : R.RetainsReferenceRows candidate) :
    candidate.val.SameLaw (R.lift coarse).val := by
  let lifted := R.lift coarse
  have liftedClasses := R.project_lift coarse
  have liftRows := R.lift_retainsReferenceRows coarse
  apply Distro.sameLaw_of_pmf
  intro cell
  by_cases listed : cell ∈ R.source.cells
  · let cls := R.meaning cell
    have present : cls ∈ R.target.cells := R.covers cell listed
    have cMass := QProb.equiv_trans (QProb.equiv_symm (candidate.val.map_pmf R.meaning cls))
      (classes (singletonEvent cls))
    have lMass := QProb.equiv_trans (QProb.equiv_symm (lifted.val.map_pmf R.meaning cls))
      (liftedClasses (singletonEvent cls))
    have cSplit := fibre_mass_split candidate.val R.meaning cls (singletonEvent cell)
    have lSplit := fibre_mass_split lifted.val R.meaning cls (singletonEvent cell)
    rw [fibre_event_eq R.meaning cls cell rfl] at cSplit lSplit
    by_cases live : 0 < (coarse.val.pmf cls).num
    · have cLive : candidate.val.record.EventPositive (fibreEvidence R.meaning cls) :=
        (QProb.equiv_num_pos_iff cMass).mpr live
      have lLive : lifted.val.record.EventPositive (fibreEvidence R.meaning cls) :=
        (QProb.equiv_num_pos_iff lMass).mpr live
      obtain ⟨_, cRow⟩ := retained cls present cLive
      obtain ⟨_, lRow⟩ := liftRows cls present lLive
      rw [dif_pos cLive] at cSplit
      rw [dif_pos lLive] at lSplit
      exact QProb.equiv_trans cSplit (QProb.equiv_trans (QProb.mul_congr
        (QProb.equiv_trans cMass (QProb.equiv_symm lMass))
        (QProb.equiv_trans (cRow (singletonEvent cell)) (QProb.equiv_symm (lRow (singletonEvent cell)))))
        (QProb.equiv_symm lSplit))
    · have cNull : ¬ candidate.val.record.EventPositive (fibreEvidence R.meaning cls) :=
        fun positive => live ((QProb.equiv_num_pos_iff cMass).mp positive)
      have lNull : ¬ lifted.val.record.EventPositive (fibreEvidence R.meaning cls) :=
        fun positive => live ((QProb.equiv_num_pos_iff lMass).mp positive)
      rw [dif_neg cNull] at cSplit
      rw [dif_neg lNull] at lSplit
      exact QProb.equiv_trans cSplit (QProb.equiv_symm lSplit)
  · exact QProb.equiv_trans (pmf_off_grid candidate.val R.source candidate.property.1 cell listed)
      (QProb.equiv_symm (pmf_off_grid lifted.val R.source lifted.property.1 cell listed))

end ReferenceRefinement
end Thesis.Probability.Distros
