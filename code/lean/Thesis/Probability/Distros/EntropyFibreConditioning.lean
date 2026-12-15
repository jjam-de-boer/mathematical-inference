import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.FiniteRecordConsistencyBounds
import Thesis.Probability.Distros.EntropySelectedReadout

/-!
# Conditional entropy inside actual finite fibres

The grouping remainder for a deterministic readout is the average of
conditioned entropies. Each conditional is constructed from the actual
finite law. A null fibre contributes zero without choosing a conditional
law or testing any property of its zero-weight atoms.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

private def fibreGrid [DecidableEq B] (grid : EntropyGrid A) (f : A → B) (b : B) : EntropyGrid A :=
  ⟨grid.fiber f b,List.Pairwise.filter _ grid.distinct⟩

/-- Pull a singleton readout back to the source sample space. -/
def fibreEvidence [DecidableEq B] (f : A → B) (b : B) : Event A := fun a => decide (f a = b)

/-- Take the conditional law of a readout with strictly positive mass. -/
def fibreConditional [DecidableEq B] (μ : Distro A) (f : A → B) (b : B)
    (live : μ.record.EventPositive (fibreEvidence f b)) : Distro A := ⟨μ.record.conditionOn (fibreEvidence f b) live⟩

private theorem fibreConditional_support [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B)
    (live : μ.record.EventPositive (fibreEvidence f b)) :
    (fibreConditional μ f b live).AlmostSurely (fun a => a ∈ (fibreGrid grid f b).cells) := by
  intro atom seen mass
  obtain ⟨listed,there⟩ := List.mem_filter.mp seen
  exact List.mem_filter.mpr ⟨support atom listed mass,there⟩

/-- The probability-weighted entropy of one fibre. Both the grouping
coefficient and the conditional are determined by the record. -/
def Distro.withinFibreEntropy [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) : ExactLog :=
  if live : μ.record.EventPositive (fibreEvidence f b) then
    ExactLog.scaleRatio (μ.record.probVal (fibreEvidence f b))
      ((fibreConditional μ f b live).entropy (fibreGrid grid f b) (fibreConditional_support μ f grid support b live))
  else ExactLog.zero

private theorem fibre_probability [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) :
    QProb.Equiv (QProb.listSum ((grid.fiber f b).map μ.pmf)) (μ.record.probVal (fibreEvidence f b)) :=
  QProb.equiv_trans (QProb.equiv_symm (μ.map_pmf_fiber_supported f grid support b))
    (by
      refine QProb.equiv_trans (μ.record.map_probVal f (singletonEvent b)) ?_
      exact QProb.equiv_refl _)

private theorem fibre_event_eq [DecidableEq A] [DecidableEq B] (f : A → B) (b : B) (a : A)
    (equal : f a = b) : (fun x => fibreEvidence f b x && singletonEvent a x) = singletonEvent a := by
  funext x
  by_cases same : x = a
  · subst x
    simp [fibreEvidence,equal,singletonEvent]
  · simp [fibreEvidence,singletonEvent,same]

private theorem fibre_rest [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (grid : EntropyGrid A) (support : μ.AlmostSurely (fun a => a ∈ grid.cells)) (b : B) :
    ExactLog.Equiv (ExactLog.sub (entropySum ((grid.fiber f b).map μ.pmf))
      (entropyTerm (QProb.listSum ((grid.fiber f b).map μ.pmf)))) (μ.withinFibreEntropy f grid support b) := by
  let source := grid.fiber f b
  let raw := source.map μ.pmf
  let p := μ.record.probVal (fibreEvidence f b)
  have mass := fibre_probability μ f grid support b
  by_cases live : μ.record.EventPositive (fibreEvidence f b)
  · let ν := fibreConditional μ f b live
    let norm := source.map ν.pmf
    have cond (a : A) (listed : a ∈ source) : QProb.Equiv (μ.pmf a) (QProb.mul p (ν.pmf a)) := by
      have equal : f a = b := of_decide_eq_true (List.mem_filter.mp listed).2
      change QProb.Equiv (μ.pmf a) (QProb.mul p (((μ.record.conditionOn (fibreEvidence f b) live).probVal (singletonEvent a))))
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.mul_congr (QProb.equiv_refl p)
        (μ.record.conditionOn_probVal (fibreEvidence f b) (singletonEvent a) live)))
      rw [fibre_event_eq f b a equal]
      simp only [QProb.Equiv,QProb.mul,QProb.div,p,Distro.pmf]
      ac_rfl
    have parallel := entropySum_map_congr source μ.pmf (fun a => QProb.mul p (ν.pmf a)) cond
    have unit : QProb.Equiv (QProb.listSum norm) QProb.one :=
      ν.pmf_grid_normalization (fibreGrid grid f b) (fibreConditional_support μ f grid support b live)
    have expanded := entropySum_scale_normalized p norm unit
    simp only [norm,List.map_map,Function.comp_def] at expanded
    have group := ExactLog.equiv_trans parallel (ExactLog.equiv_trans expanded
      (ExactLog.add_congr (entropyTerm_congr (QProb.equiv_symm mass)) (ExactLog.equiv_refl _)))
    have law := ExactLog.sub_eq_of_add group
    simp only [Distro.withinFibreEntropy,live,↓reduceDIte,Distro.entropy,entropySum,List.map_map,Function.comp_def]
    simpa only [entropySum,List.map_map,Function.comp_def,source,fibreGrid,ν,p] using law
  · have null : QProb.Equiv p QProb.zero := by
      change p.num * 1 = 0 * p.den
      have zero : p.num = 0 := Nat.eq_zero_of_not_pos live
      rw [zero,Nat.zero_mul,Nat.zero_mul]
    have all (a : A) (listed : a ∈ source) : QProb.Equiv (μ.pmf a) QProb.zero := by
      have equal : f a = b := of_decide_eq_true (List.mem_filter.mp listed).2
      have bounded := μ.record.probVal_mono (singletonEvent a) (fibreEvidence f b) (fun x h => by
        change decide (x=a) = true at h
        rw [of_decide_eq_true h]
        exact decide_eq_true equal)
      exact Nat.le_antisymm (QProb.le_congr (QProb.equiv_refl _) null bounded) (QProb.zero_le _)
    have h := entropySum_map_congr source μ.pmf (fun _ => QProb.zero) all
    have vanished (xs : List A) : entropySum (xs.map (fun _ => QProb.zero)) = ExactLog.zero := by
      induction xs with
      | nil => rfl
      | cons a rest ih => rw [List.map_cons,entropySum_cons_zero,ih]
    rw [vanished] at h
    have remainder := ExactLog.add_congr h (ExactLog.neg_congr (entropyTerm_congr (QProb.equiv_trans mass null)))
    simp only [Distro.withinFibreEntropy,live,↓reduceDIte]
    exact ExactLog.equiv_trans remainder (by rw [entropyTerm_zero_num _ rfl,ExactLog.zero_add]; decide)

/-- The conditional entropy term in the finite chain rule is exactly the
sum of the weighted conditional entropies of the supported fibres. -/
theorem Distro.conditionalEntropyMap_fibres [DecidableEq A] [DecidableEq B] (μ : Distro A) (f : A → B)
    (source : EntropyGrid A) (target : EntropyGrid B) (support : μ.AlmostSurely (fun a => a ∈ source.cells)) :
    ExactLog.Equiv (μ.conditionalEntropyMap f source target)
      (ExactLog.listSum (target.cells.map (μ.withinFibreEntropy f source support))) :=
  ExactLog.listSum_map_congr target.cells _ _ (fun b _ => fibre_rest μ f source support b)


/-- Enlarging a grid to a complete finite alphabet leaves the entropy
unchanged when all positive-weight outcomes already belong to it. -/
theorem Distro.entropy_complete_grid [DecidableEq A] (μ : Distro A) (small full : EntropyGrid A)
    (support : μ.AlmostSurely (fun a => a ∈ small.cells)) (complete : ∀ a, a ∈ full.cells) :
    ExactLog.Equiv (μ.entropy small support) (μ.entropy full (fun atom _ _ => complete atom.1)) := by
  let select := fun a => decide (a ∈ small.cells)
  let filtered := full.restrict select
  have permutation : small.cells.Perm filtered.cells :=
    ConstructivePermutation.perm_of_nodup_mem_iff _ _ small.distinct filtered.distinct (fun a => by
      change a ∈ small.cells ↔ a ∈ full.cells.filter select
      rw [List.mem_filter]
      simp only [select,decide_eq_true_eq,complete a,true_and])
  have retained : μ.AlmostSurely (fun a => a ∈ filtered.cells) := fun atom seen live =>
    List.mem_filter.mpr ⟨complete atom.1,decide_eq_true (support atom seen live)⟩
  refine ExactLog.equiv_trans (μ.entropy_grid_perm small filtered permutation support retained) ?_
  apply μ.entropy_restrict full select (fun atom _ _ => complete atom.1) retained
  intro a _ absent
  apply Nat.eq_zero_of_not_pos
  intro positive
  obtain ⟨atom,there,live,matchAtom⟩ := (eventMass_pos_iff_exists_atom μ.record.atoms (singletonEvent a)).mp positive
  have inSmall : a ∈ small.cells := (of_decide_eq_true matchAtom : atom.1 = a) ▸ support atom there live
  exact of_decide_eq_false absent inSmall

theorem fibreConditional_readout [DecidableEq B] (law : Distro A) (readout : A → B) (value : B)
    (live : law.record.EventPositive (fibreEvidence readout value)) :
    (fibreConditional law readout value live).AlmostSurely (fun a => readout a = value) :=
  fun _ seen _ => of_decide_eq_true (List.mem_filter.mp seen).2

/-- Entropy disintegrates into the readout entropy and the average
conditional entropy. Complete grids keep all finite outcomes available
when the conditional law is independently supplied. -/
theorem fibre_entropy_chain [DecidableEq A] [DecidableEq B] (law : Distro A) (readout : A → B)
    (source : EntropyGrid A) (sourceComplete : ∀ a, a ∈ source.cells)
    (target : EntropyGrid B) (targetComplete : ∀ b, b ∈ target.cells) :
    ExactLog.Equiv (law.entropy source (fun atom _ _ => sourceComplete atom.1))
      (ExactLog.add ((law.map readout).entropy target (fun atom _ _ => targetComplete atom.1))
        (ExactLog.listSum (target.cells.map (fun b =>
          if live : law.record.EventPositive (fibreEvidence readout b) then
            ExactLog.scaleRatio (law.record.probVal (fibreEvidence readout b))
              ((fibreConditional law readout b live).entropy source (fun atom _ _ => sourceComplete atom.1))
          else ExactLog.zero)))) := by
  let support := fun (atom : A × Nat) (_ : atom ∈ law.record.atoms) (_ : 0 < atom.2) => sourceComplete atom.1
  refine ExactLog.equiv_trans (law.entropy_map_chain readout source target support
    (fun atom _ _ => targetComplete atom.1) sourceComplete targetComplete) ?_
  refine ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans
    (law.conditionalEntropyMap_fibres readout source target support) ?_)
  apply ExactLog.listSum_map_congr
  intro b _
  by_cases live : law.record.EventPositive (fibreEvidence readout b)
  · unfold Distro.withinFibreEntropy
    rw [dif_pos live,dif_pos live]
    apply ExactLog.scaleRatio_value_congr
    apply Distro.entropy_complete_grid
  · unfold Distro.withinFibreEntropy
    rw [dif_neg live,dif_neg live]
    exact ExactLog.equiv_refl _

end Thesis.Probability.Distros
