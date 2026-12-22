import Thesis.Probability.Distros.SharedSeedFixedRateTail
import Thesis.Probability.Distros.SharedSeedFixedRateTangent
import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.Distros.EntropyGibbs

/-!
# Entropy of the selected label and the modal tail readout

Keep the selected seed distinct, then merge every other seed according
to its accepted modal readout. The resulting finite law is a function
of the seed alone. Its entropy therefore lower-bounds the proposal's
unconditional seed entropy. There is no conditioning or renormalizing
of the tail.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open FiniteProbRecord FiniteProduct ConstructiveReal MotzkinStraus

local instance readoutWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

private def readout (label : Z) : Option (Word (dimension graph)) :=
  if label = z then none else some ((code graph).modal model label)

private def readoutGrid : EntropyGrid (Option (Word (dimension graph))) where
  cells := none :: ((code graph).grid.cells.map some)
  distinct := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro listed
      obtain ⟨_,_,impossible⟩ := List.mem_map.mp listed
      cases impossible
    · exact List.Pairwise.map some (fun _ _ different same => different (Option.some.inj same))
        (code graph).grid.distinct

private theorem readout_in (label : Z) :
    readout graph model z label ∈ (readoutGrid graph).cells := by
  by_cases same : label = z
  · rw [readout, if_pos same]
    exact List.mem_cons_self
  · rw [readout, if_neg same]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((code graph).modal_in model label))

private theorem readout_support :
    (model.seed.map (readout graph model z)).AlmostSurely
      (fun x => x ∈ (readoutGrid graph).cells) := by
  intro atom seen _
  change atom ∈ model.seed.record.atoms.map
    (fun p => (readout graph model z p.1,p.2)) at seen
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp seen
  exact readout_in graph model z p.1

private theorem readout_none :
    QProb.Equiv ((model.seed.map (readout graph model z)).pmf none) (model.seed.pmf z) := by
  refine QProb.equiv_trans (model.seed.record.map_probVal (readout graph model z) (singletonEvent none)) ?_
  have event : (fun label => singletonEvent none (readout graph model z label)) = singletonEvent z := by
    funext label
    by_cases same : label = z
    · subst label
      simp only [singletonEvent,readout,if_true,decide_true]
    · simp only [singletonEvent,readout,if_neg same,decide_eq_false same,Option.some_ne_none,decide_false]
  rw [event]
  exact QProb.equiv_refl _

private theorem readout_some (w : Word (dimension graph)) :
    QProb.Equiv ((model.seed.map (readout graph model z)).pmf (some w))
      (tailModalMass graph model z w) := by
  refine QProb.equiv_trans (model.seed.record.map_probVal (readout graph model z)
    (singletonEvent (some w))) ?_
  exact QProb.equiv_trans (QProb.equiv_symm (model.tagged_seed_marginal
    (fun label => singletonEvent (some w) (readout graph model z label)))) (by
      have event : (fun p : Z × Word (dimension graph) =>
          singletonEvent (some w) (readout graph model z p.1)) =
          fibreEvent (fun p => (code graph).modal model p.1) (tailLabel graph z) w := by
        funext p
        by_cases same : p.1 = z
        · simp only [singletonEvent,readout,fibreEvent,tailLabel,same,if_true,decide_true,
            Bool.not_true,Bool.and_false]
          exact decide_eq_false (fun impossible => nomatch impossible)
        · simp only [singletonEvent,readout,if_neg same,Option.some.injEq,
            fibreEvent,tailLabel,decide_eq_false same,Bool.not_false,Bool.and_true]
      rw [event]
      exact QProb.equiv_refl _)

set_option maxHeartbeats 650000 in
/-- The selected weight and the unconditional modal masses define a
coarsening of the original finite seed law. The entropy inequality is
valid for any selected seed, without a positivity premise. -/
theorem modal_entropy_le_seed :
    LE (add (entropyNatsCell (model.seed.pmf z))
      (listSum ((code graph).grid.cells.map (fun w => entropyNatsCell
        (tailModalMass graph model z w)))))
      (mul model.cost.interpret lnTwo) := by
  let f := readout graph model z
  let target := readoutGrid graph
  let supported := readout_support graph model z
  have monotone := model.seed.entropy_map_le_supported f model.grid target model.support
    supported (fun label _ => readout_in graph model z label)
  have prices : ExactLog.Equiv ((model.seed.map f).entropy target supported)
      (ExactLog.add (entropyTerm (model.seed.pmf z))
        (ExactLog.listSum ((code graph).grid.cells.map
          (fun w => entropyTerm (tailModalMass graph model z w))))) := by
    simp only [Distro.entropy,target,readoutGrid,List.map_cons,List.map_map,Function.comp_def,
      ExactLog.listSum]
    refine ExactLog.add_congr (entropyTerm_congr (readout_none graph model z)) ?_
    exact ExactLog.listSum_map_congr _ _ _ (fun w _ => entropyTerm_congr (readout_some graph model z w))
  have lnTwo0 := le_trans (readMass_nonnegative (⟨2,3,by decide⟩ : QProb)) lnTwo_certified.1
  have interpreted := mul_le_mul_nonnegative_right lnTwo0 (ExactLog.interpret_mono monotone)
  have conversion := equiv_trans (ExactLog.interpret_congr prices)
    (equiv_trans (ExactLog.interpret_add _ _) (add_congr (equiv_refl _)
      (ExactLog.interpret_listSum _)))
  have read := equiv_trans (mul_congr conversion (equiv_refl lnTwo)) (add_mul _ _ lnTwo)
  exact (le_congr (equiv_trans read (add_congr (equiv_refl _)
    (by simpa only [List.map_map,Function.comp_def,entropyNatsCell] using
      listSum_mul (((code graph).grid.cells).map
        (fun w => (entropyTerm (tailModalMass graph model z w)).interpret)) lnTwo)))
    (equiv_refl _)).mp interpreted

/-- The selected mass and all modal tail masses sum to one on the
existing supported grid. This normalization includes null grid cells. -/
theorem modal_entropy_mass_balance :
    QProb.Equiv (QProb.add (model.seed.pmf z)
      (QProb.listSum ((words graph).map (tailModalMass graph model z)))) QProb.one := by
  let f := readout graph model z
  let target := readoutGrid graph
  have total := (model.seed.map f).pmf_grid_normalization target (readout_support graph model z)
  have rest : QProb.Equiv (QProb.listSum ((words graph).map
      (fun w => (model.seed.map f).pmf (some w)))) (QProb.listSum ((words graph).map
      (tailModalMass graph model z))) :=
    QProb.listSum_map_congr _ _ _ (readout_some graph model z)
  change QProb.Equiv (QProb.add ((model.seed.map f).pmf none)
    (QProb.listSum (((words graph).map some).map (model.seed.map f).pmf))) QProb.one at total
  rw [List.map_map] at total
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm (readout_none graph model z))
    (QProb.equiv_symm rest)) total

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
