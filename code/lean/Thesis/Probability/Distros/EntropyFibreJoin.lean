import Thesis.Probability.Distros.EntropyFibreConditioning
import Thesis.Probability.Distros.MomentCatalogueMixtures

/-!
# Recombining finite laws from supported fibres

A selector gives the common readout law. One conditional law can be
installed independently in each positive-mass fibre. Recombination
retains the selector's readout weights and realizes each installed
law as its actual conditional on that readout.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

variable {A : Type u} {B : Type v} [DecidableEq B]

/-- The probability of a joint fibre event is the fibre weight times
the corresponding conditional probability. The null branch is computed
directly by monotonicity and requires no conditional. -/
theorem fibre_mass_split (law : Distro A) (readout : A → B) (b : B) (event : Event A) :
    QProb.Equiv (law.record.probVal (fun a => fibreEvidence readout b a && event a))
      (if live : law.record.EventPositive (fibreEvidence readout b) then
        QProb.mul (law.record.probVal (fibreEvidence readout b))
          ((fibreConditional law readout b live).record.probVal event)
      else QProb.zero) := by
  by_cases live : law.record.EventPositive (fibreEvidence readout b)
  · rw [dif_pos live]
    have condition := law.record.conditionOn_probVal (fibreEvidence readout b) event live
    refine QProb.equiv_symm (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) condition) ?_)
    exact QProb.mul_div_cancel _ (law.record.probVal (fibreEvidence readout b)) live
  · rw [dif_neg live]
    have mon := law.record.probVal_mono (fun a => fibreEvidence readout b a && event a)
      (fibreEvidence readout b) (fun a yes => (Bool.and_eq_true_iff.mp yes).1)
    have null : QProb.Equiv (law.record.probVal (fibreEvidence readout b)) QProb.zero := by
      change eventMass law.record.atoms (fibreEvidence readout b) * 1 = 0 * law.record.den
      rw [Nat.eq_zero_of_not_pos live,Nat.zero_mul,Nat.zero_mul]
    exact Nat.le_antisymm (QProb.le_congr (QProb.equiv_refl _) null mon) (QProb.zero_le _)

variable (base : Distro B) (grid : EntropyGrid B) (support : base.AlmostSurely (fun b => b ∈ grid.cells))
variable (readout : A → B)
variable (rows : ∀ b, 0 < (base.pmf b).num → Distro A)
variable (fallback : Distro A)

private def rowAt (b : B) : Distro A :=
  if live : 0 < (base.pmf b).num then rows b live else fallback

private def tickets : List (FiniteProbRecord A × Nat) :=
  grid.cells.map (fun b => ((rowAt base rows fallback b).record,(base.pmf b).num))

include support in
private theorem total : RecordMixture.totalTickets (tickets base grid rows fallback) = base.record.den := by
  simpa only [tickets,RecordMixture.totalTickets,List.map_map,Function.comp_def] using
    base.pmf_grid_numerator_sum grid support

/-- Assemble the prescribed conditional laws with exactly the base
readout weights. Zero-ticket slots use the supplied fallback solely
to form a finite list; their values cannot affect any event. -/
def joinFibres : Distro A :=
  ⟨(RecordMixture.ofTickets (tickets base grid rows fallback) ((total base grid support rows fallback).symm ▸
    base.record.den_pos)).law⟩

private theorem joinFibres_expand (event : Event A) :
    QProb.Equiv ((joinFibres base grid support rows fallback).record.probVal event)
      (QProb.listSum (grid.cells.map (fun value =>
        QProb.mul (base.pmf value) ((rowAt base rows fallback value).record.probVal event)))) := by
  have equation := RecordMixture.ofTickets_event_normalized (tickets base grid rows fallback)
    ((total base grid support rows fallback).symm ▸ base.record.den_pos) event
  have weights := total base grid support rows fallback
  let den := RecordMixture.totalTickets (tickets base grid rows fallback)
  refine QProb.equiv_trans equation ?_
  simp only [tickets,List.map_map,Function.comp_def]
  apply QProb.listSum_map_congr
  intro b
  apply QProb.mul_congr _ (QProb.equiv_refl _)
  change (base.pmf b).num*base.record.den = (base.pmf b).num*den
  rw [show den = base.record.den from weights]

private theorem weighted_rows_support (items : List (FiniteProbRecord A × Nat))
    (positive : 0 < RecordMixture.totalTickets items) (P : A → Prop)
    (rowsSupport : ∀ entry ∈ items, 0 < entry.2 → (⟨entry.1⟩ : Distro A).AlmostSurely P) :
    (⟨(RecordMixture.ofTickets items positive).law⟩ : Distro A).AlmostSurely P := by
  induction items with
  | nil => exact False.elim (Nat.not_lt_zero _ positive)
  | cons entry rest ih =>
    rcases entry with ⟨record,count⟩
    rw [RecordMixture.ofTickets]
    split
    next tail =>
      let remaining := RecordMixture.ofTickets rest tail
      have right := ih tail (fun other there live => rowsSupport other (.tail _ there) live)
      intro atom seen mass
      change atom ∈ _ ++ _ at seen
      rcases List.mem_append.mp seen with first | second
      · obtain ⟨original,there,rfl⟩ := List.mem_map.mp first
        change 0 < count * remaining.law.den * original.2 at mass
        exact rowsSupport (record,count) List.mem_cons_self (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right mass))
          original there (Nat.pos_of_mul_pos_left mass)
      · obtain ⟨original,there,rfl⟩ := List.mem_map.mp second
        exact right original there (Nat.pos_of_mul_pos_left mass)
    next notTail =>
      have tail := Nat.eq_zero_of_not_pos notTail
      change 0 < count + RecordMixture.totalTickets rest at positive
      rw [tail,Nat.add_zero] at positive
      exact rowsSupport (record,count) List.mem_cons_self positive

/-- A property shared by all positive-mass installed rows holds
almost surely after recombination. -/
theorem joinFibres_support (P : A → Prop) (good : ∀ b live, (rows b live).AlmostSurely P) :
    (joinFibres base grid support rows fallback).AlmostSurely P := by
  apply weighted_rows_support
  intro entry there live
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp there
  change 0 < (base.pmf b).num at live
  change (rowAt base rows fallback b).AlmostSurely P
  rw [rowAt,dif_pos live]
  exact good b live

variable (fits : ∀ b live, (rows b live).AlmostSurely (fun a => readout a = b))

include fits

private theorem joinFibres_fibre (b : B) (listed : b ∈ grid.cells) (event : Event A) :
    QProb.Equiv ((joinFibres base grid support rows fallback).record.probVal
      (fun a => fibreEvidence readout b a && event a))
      (QProb.mul (base.pmf b) ((rowAt base rows fallback b).record.probVal event)) := by
  let inside := fun a => fibreEvidence readout b a && event a
  let chosen := QProb.mul (base.pmf b) ((rowAt base rows fallback b).record.probVal event)
  have terms (c : B) :
      QProb.Equiv (QProb.mul (base.pmf c) ((rowAt base rows fallback c).record.probVal inside))
        (if c = b then chosen else QProb.zero) := by
    by_cases live : 0 < (base.pmf c).num
    · have rowIs : rowAt base rows fallback c = rows c live := dif_pos live
      by_cases same : c = b
      · subst c
        simp only [if_true,chosen,rowIs]
        apply QProb.mul_congr (QProb.equiv_refl _)
        apply (rows b live).probVal_congr_positive
        intro atom seen mass
        simp only [inside,fibreEvidence,fits b live atom seen mass,decide_true,Bool.true_and]
      · simp only [rowIs,if_neg same]
        have empty := (rows c live).probVal_congr_positive inside (fun _ => false) (by
          intro atom seen mass
          simp only [inside,fibreEvidence,fits c live atom seen mass,decide_eq_false same,Bool.false_and])
        refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans empty
          (rows c live).record.probVal_false)) ?_
        simp only [QProb.mul,QProb.Equiv,QProb.zero,Nat.mul_zero,Nat.zero_mul]
    · have count := Nat.eq_zero_of_not_pos live
      by_cases same : c = b
      · subst c
        simp only [if_true,chosen,QProb.Equiv,QProb.mul,count,Nat.zero_mul]
      · simp only [if_neg same,QProb.Equiv,QProb.mul,QProb.zero,count,Nat.zero_mul]
  refine QProb.equiv_trans (joinFibres_expand base grid support rows fallback inside)
    (QProb.equiv_trans (QProb.listSum_map_congr grid.cells _ _ terms) ?_)
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum,List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr grid.cells _
    (fun c => if c = b then chosen.toSignedRatio else SignedRatio.zero) (fun c => ?_))
    (SignedRatio.listSum_list_select grid.cells b (fun _ => chosen.toSignedRatio) grid.distinct listed)
  by_cases same : c = b
  · simp only [Function.comp_apply,if_pos same]
    exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply,if_neg same,QProb.toSignedRatio_zero]
    exact SignedRatio.equiv_refl _

/-- If the selector has zero mass at a listed readout, every event in
that fibre has mass zero in the combined law. -/
theorem joinFibres_null (b : B) (listed : b ∈ grid.cells) (null : ¬ 0 < (base.pmf b).num) (event : Event A) :
    QProb.Equiv ((joinFibres base grid support rows fallback).record.probVal
      (fun a => fibreEvidence readout b a && event a)) QProb.zero := by
  refine QProb.equiv_trans (joinFibres_fibre base grid support readout rows fallback fits b listed event) ?_
  simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.eq_zero_of_not_pos null,Nat.zero_mul]

/-- At every listed readout the reconstructed fibre mass is shared with
the base law. -/
theorem joinFibres_mass (b : B) (listed : b ∈ grid.cells) :
    QProb.Equiv ((joinFibres base grid support rows fallback).record.probVal (fibreEvidence readout b))
      (base.pmf b) := by
  have mass := joinFibres_fibre base grid support readout rows fallback fits b listed topEvent
  simp only [topEvent,Bool.and_true] at mass
  exact QProb.equiv_trans mass (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (rowAt base rows fallback b).normalization)
    (QProb.mul_one _))

/-- With positive selector mass, the recombined law has the same
positive fibre mass and conditional law as the supplied row. -/
theorem joinFibres_condition (b : B) (listed : b ∈ grid.cells) (live : 0 < (base.pmf b).num) :
    ∃ measured : (joinFibres base grid support rows fallback).record.EventPositive (fibreEvidence readout b),
      (fibreConditional (joinFibres base grid support rows fallback) readout b measured).SameLaw (rows b live) := by
  let combined := joinFibres base grid support rows fallback
  have rowIs : rowAt base rows fallback b = rows b live := dif_pos live
  have evidence := joinFibres_mass base grid support readout rows fallback fits b listed
  have measured := (QProb.equiv_num_pos_iff evidence).mpr live
  refine ⟨measured,fun event => ?_⟩
  have mass := joinFibres_fibre base grid support readout rows fallback fits b listed event
  rw [rowIs] at mass
  refine QProb.equiv_trans (combined.record.conditionOn_probVal (fibreEvidence readout b) event measured)
    (QProb.equiv_trans (QProb.div_congr mass evidence measured live) ?_)
  change QProb.Equiv (QProb.div (QProb.mul (base.pmf b) ((rows b live).record.probVal event)) (base.pmf b) live) _
  simp only [QProb.Equiv,QProb.div,QProb.mul]
  ac_rfl

/-- Recombining positive conditional laws with matching projected
marginals preserves the original projected law. At null readouts
both sides contribute zero, independently of any fallback. -/
theorem joinFibres_map_same (original : Distro A) (complete : ∀ b, b ∈ grid.cells)
    (baseSame : (original.map readout).SameLaw base) (project : A → C)
    (matchesLaw : ∀ b (live : 0 < (base.pmf b).num)
      (originalLive : original.record.EventPositive (fibreEvidence readout b)),
      ((rows b live).map project).SameLaw ((fibreConditional original readout b originalLive).map project)) :
    ((joinFibres base grid support rows fallback).map project).SameLaw (original.map project) := by
  let combined := joinFibres base grid support rows fallback
  intro event
  let selected := fun a => event (project a)
  refine QProb.equiv_trans (combined.record.map_probVal project event) ?_
  refine QProb.equiv_trans (combined.record.probVal_equiv_listSum_fibres readout selected grid.cells grid.distinct complete) ?_
  refine QProb.equiv_trans (QProb.listSum_map_congr grid.cells _ _ (fun b => ?_))
    (QProb.equiv_trans (QProb.equiv_symm (original.record.probVal_equiv_listSum_fibres readout selected
      grid.cells grid.distinct complete)) (QProb.equiv_symm (original.record.map_probVal project event)))
  have listed := complete b
  have mass := QProb.equiv_trans (QProb.equiv_symm (original.record.map_probVal readout (singletonEvent b)))
    (baseSame (singletonEvent b))
  have split := fibre_mass_split original readout b selected
  by_cases live : 0 < (base.pmf b).num
  · have originalLive : original.record.EventPositive (fibreEvidence readout b) := (QProb.equiv_num_pos_iff mass).mpr live
    rw [dif_pos originalLive] at split
    have agreement := QProb.equiv_trans (QProb.equiv_symm ((rows b live).record.map_probVal project event))
      (QProb.equiv_trans (matchesLaw b live originalLive event)
        ((fibreConditional original readout b originalLive).record.map_probVal project event))
    have start := joinFibres_fibre base grid support readout rows fallback fits b listed selected
    have rowIs : rowAt base rows fallback b = rows b live := dif_pos live
    rw [rowIs] at start
    exact QProb.equiv_trans start (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm mass) agreement)
      (QProb.equiv_symm split))
  · have originalNull : ¬ original.record.EventPositive (fibreEvidence readout b) :=
      fun supported => live ((QProb.equiv_num_pos_iff mass).mp supported)
    rw [dif_neg originalNull] at split
    exact QProb.equiv_trans (joinFibres_null base grid support readout rows fallback fits b listed live selected)
      (QProb.equiv_symm split)

end Thesis.Probability.Distros
