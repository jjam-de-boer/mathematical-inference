import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedQuadraticBound
import Thesis.Probability.Distros.SharedSeedDirectedTransfer
import Thesis.Probability.Distros.PositiveSupport

/-!
# Proposal ledger for an odds-parameterized witness

The correcting components are deterministic and preserve their label.
Only the chosen product contributes to rejection and accepted transfers.
The output equal to its center has the same joint (tag, output) mass
as the uniform accepted baseline of the full protocol. This is the
normalization that produces the two powers of code size in the cubic
entropy term.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance oddsLedgerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 850000

variable {n : Nat} (code : Code n) (center : Word n) (odds : Fin n → QProb)
    (centerIn : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one)

local notation "model" => code.oddsProduct center odds centerIn

private theorem copied_event (z : Word n) (unlike : z ≠ center) (event : Event (Word n)) :
    QProb.Equiv (((model).component z).probVal event) (if event z then QProb.one else QProb.zero) :=
  correctedProduct_copy_event code center _ _ centerIn z unlike event

include small in
/-- The modal map is the identity on the accepted labels. It still
has the code's total fallback on labels outside the support grid. -/
theorem oddsWitness_modal (z : Word n) (listed : z ∈ code.grid.cells) : code.modal model z = z := by
  have actual : (model).modalWord z = z := by
    by_cases atCenter : z = center
    · subst z
      exact code.oddsProduct_mode center odds centerIn small
    · have copy (i : Fin n) : (model).chance z i = if z i then QProb.one else QProb.zero := by
        change (if z = center then _ else _) = _
        exact if_neg atCenter
      funext i
      change modalBit ((model).chance z i) = z i
      rw [copy]
      cases z i <;> decide
  have accepted := (code.accepts_iff z).mpr listed
  simp only [modal,Protocol.acceptedMode,actual,accepted,if_true]

/-- Any event vanishing on the deterministic copies receives its
entire mass from the designated product. No condition is imposed at
unlisted labels, which have zero total seed mass. -/
theorem oddsWitness_tagged_mass (event : Event (Word n × Word n))
    (off : ∀ z ∈ code.grid.cells, z ≠ center → event (z,z) = false) :
    QProb.Equiv ((model).tagged.probVal event)
      (QProb.mul ((model).seed.pmf center) (((model).component center).probVal (fun w => event (center,w)))) := by
  let weight := (model).seed.pmf
  let a := fun z => QProb.mul (weight z) (((model).component z).probVal (fun w => event (z,w)))
  refine QProb.equiv_trans ((model).tagged_event event) (QProb.equiv_trans ?_
    (selected_seed_sum code.grid.cells code.grid.distinct center centerIn (a center)))
  refine qprob_listSum_map_congr_on_mem code.grid.cells a (fun z => if z = center then a center else QProb.zero) ?_
  intro z listed
  change QProb.Equiv (a z) (if z = center then a center else QProb.zero)
  by_cases same : z = center
  · subst z
    rw [if_pos rfl]
    exact QProb.equiv_refl _
  · rw [if_neg same]
    have absent := code.copied_event center odds centerIn z same (fun w => event (z,w))
    change QProb.Equiv (((model).component z).probVal (fun w => event (z,w)))
      (if event (z,z) then QProb.one else QProb.zero) at absent
    rw [off z listed same] at absent
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) absent) ?_
    simp [QProb.Equiv,QProb.mul,QProb.zero]

include small in
theorem oddsWitness_modal_law : ((model).seed.map (code.modal model)).SameLaw (model).seed := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal (model).seed (code.modal model) event) ?_
  apply Distro.probVal_congr_positive
  intro atom listed positive
  have inGrid : atom.1 ∈ code.grid.cells := (model).support atom listed positive
  change event (code.modal model atom.1) = event atom.1
  rw [code.oddsWitness_modal center odds centerIn small atom.1 inGrid]

include small in
/-- For this witness the modal law has precisely the seed-law cost.
The duplicate center atom is combined by label in both laws. -/
theorem oddsWitness_saving_eq_modal :
    Equiv (code.naturalSaving model) (code.modalSaving model) := by
  have same := Distro.entropy_sameLaw (code.oddsWitness_modal_law center odds centerIn small) code.grid
    (code.modalSupport model) (model).support
  exact mul_congr (ExactLog.interpret_congr (ExactLog.add_congr (ExactLog.equiv_refl _)
    (ExactLog.neg_congr (ExactLog.equiv_symm same)))) (equiv_refl _)

/-- Weighted mass of the center under the chosen product. -/
def oddsWitness_center_mass : QProb := QProb.mul ((model).seed.pmf center)
  (((model).component center).probVal (singletonEvent center))

/-- Only the non-deterministic product contributes to rejection. -/
theorem oddsWitness_rejection_mass :
    QProb.Equiv (code.rejection model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (complement code.accept))) := by
  have reduced := code.oddsWitness_tagged_mass center odds centerIn (fun p => complement code.accept p.2)
    (fun z listed _ => by simp only [complement,(code.accepts_iff z).mpr listed,Bool.not_true])
  exact QProb.equiv_trans (QProb.equiv_symm ((model).tagged_output (complement code.accept))) reduced

include small in
/-- The complete rejection ledger of the witness. Non-center entries
vanish, including entries of zero seed weight. -/
theorem oddsWitness_rejection_at (word : Word n) :
    QProb.Equiv (code.rejectionAt model word) (if word = center then code.rejection model else QProb.zero) := by
  let event := fibreEvent (fun pair : Word n × Word n => code.modal model pair.1)
    (fun pair => !code.accept pair.2) word
  have selected := code.oddsWitness_tagged_mass center odds centerIn event (fun z listed _ => by
    simp only [event,fibreEvent,(code.accepts_iff z).mpr listed,Bool.not_true,Bool.and_false])
  have here := code.oddsWitness_modal center odds centerIn small center centerIn
  by_cases same : word = center
  · subst word
    have simplified : (fun w => event (center,w)) = complement code.accept := by
      funext w
      simp only [event,fibreEvent,here,decide_true,Bool.true_and,complement]
    rw [simplified] at selected
    rw [if_pos rfl]
    exact QProb.equiv_trans selected (QProb.equiv_symm (code.oddsWitness_rejection_mass center odds centerIn))
  · have impossible : (fun w => event (center,w)) = (fun _ => false) := by
      funext w
      simp only [event,fibreEvent,here,decide_eq_false (Ne.symm same),Bool.false_and]
    rw [impossible] at selected
    exact QProb.equiv_trans selected (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      ((model).component center).probVal_false) (by simp [same,QProb.Equiv,QProb.mul,QProb.zero]))

include small in
/-- Only the non-deterministic product moves accepted mass. -/
theorem oddsWitness_transfer_mass :
    QProb.Equiv (code.transfer model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (fun w => code.accept w && decide (w ≠ center)))) := by
  have selected := code.oddsWitness_tagged_mass center odds centerIn (code.transferEvent model) (fun z member _ => by
    simp [transferEvent,code.oddsWitness_modal center odds centerIn small z member])
  have here := code.oddsWitness_modal center odds centerIn small center centerIn
  simpa only [transferEvent,here] using selected

include small in
/-- At the center all accepted movement is outgoing. It is the only
live source of accepted transfers. -/
theorem oddsWitness_transfer_center :
    QProb.Equiv (code.transferFrom model center) (code.transfer model) ∧
      QProb.Equiv (code.transferTo model center) QProb.zero := by
  let source := fibreEvent (code.modal model ∘ Prod.fst) (code.transferEvent model) center
  let dest := fibreEvent (code.acceptedReadout ∘ Prod.snd) (code.transferEvent model) center
  have outgoing := code.oddsWitness_tagged_mass center odds centerIn source (fun z member _ => by
    simp [source,fibreEvent,transferEvent,code.oddsWitness_modal center odds centerIn small z member])
  have incoming := code.oddsWitness_tagged_mass center odds centerIn dest (fun z member _ => by
    simp [dest,fibreEvent,transferEvent,code.oddsWitness_modal center odds centerIn small z member])
  have here := code.oddsWitness_modal center odds centerIn small center centerIn
  refine ⟨QProb.equiv_trans ?_ (QProb.equiv_symm (code.oddsWitness_transfer_mass center odds centerIn small)),?_⟩
  · simpa only [source,fibreEvent,Function.comp_apply,here,decide_true,Bool.true_and,transferEvent] using outgoing
  · have empty : (fun w => dest (center,w)) = fun _ => false := by
      funext w
      by_cases accept : code.accept w = true
      · by_cases same : w = center
        · subst w
          simp [dest,fibreEvent,transferEvent,here]
        · simp [dest,fibreEvent,acceptedReadout,transferEvent,here,accept,same]
      · cases result : code.accept w
        · simp [dest,fibreEvent,transferEvent,result]
        · exact False.elim (accept result)
    rw [empty] at incoming
    exact QProb.equiv_trans incoming (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      ((model).component center).probVal_false) (by simp [QProb.Equiv,QProb.mul,QProb.zero]))

/-- The weighted center singleton equals the unconditional accepted
mass of one cell. This uses full proposal semantics. -/
theorem oddsWitness_center_mass_eq {threshold : QProb} (fit : code.Feasible model threshold) :
    QProb.Equiv (code.oddsWitness_center_mass center odds centerIn) (code.baseline model) := by
  let event := fun p : Word n × Word n => singletonEvent center p.2
  have selected := code.oddsWitness_tagged_mass center odds centerIn event (fun z _ unlike => by
    simp only [event,singletonEvent,decide_eq_false unlike])
  exact QProb.equiv_trans (QProb.equiv_symm selected) (QProb.equiv_trans
    ((model).tagged_output (singletonEvent center)) (code.proposal_accepted_mass model fit center centerIn))

include small in
/-- The selected label carries its baseline, every rejection and
all outgoing accepted mass. An accepted transfer into the selected
label is impossible because the other labels copy themselves. -/
theorem oddsWitness_center_shift {threshold : QProb} (fit : code.Feasible model threshold) :
    QProb.Equiv ((model).seed.pmf center)
      (QProb.add (QProb.add (code.baseline model) (code.rejection model)) (code.transfer model)) := by
  have law := code.oddsWitness_modal_law center odds centerIn small (singletonEvent center)
  have incoming := (code.oddsWitness_transfer_center center odds centerIn small).2
  have outgoing := (code.oddsWitness_transfer_center center odds centerIn small).1
  have rejection := code.oddsWitness_rejection_at center odds centerIn small center
  rw [if_pos rfl] at rejection
  have neutral := QProb.equiv_trans (QProb.add_congr law incoming) (QProb.add_zero _)
  exact QProb.equiv_trans (QProb.equiv_symm neutral) (QProb.equiv_trans (code.modal_balance model fit center centerIn)
    (QProb.add_congr (QProb.add_congr (QProb.equiv_refl _) rejection) outgoing))

/-- The measured unconditional transfer of the corrected witness has
leading term `b · scale^d · objective`, where `b` is the actual
unconditional accepted mass of each cell. The remainder is bounded
by the number of farther cells times `b · scale^(d+1)`. -/
theorem oddsWitness_distance_transfer (c : Word n) (inside : c ∈ code.grid.cells) (d : Nat)
    (positive : 0 < d) (separated : Distance.SeparatedAt code d)
    (weights : Distance.Weights n) (scale : QProb) (unit : QProb.LT scale QProb.one) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct c odds inside
    let base := code.baseline W
    let leading := QProb.mul (Distance.oddsPower scale d)
      (Distance.objective (Distance.hyperedges code c d) weights)
    let farther := (code.grid.cells.filter (fun word => decide (d < Distance.distance c word))).length
    QProb.LE (QProb.mul base leading) (code.transfer W) ∧
      QProb.LE (code.transfer W)
        (QProb.mul base (QProb.add leading (QProb.scale farther (Distance.oddsPower scale (d+1))))) := by
  let odds := fun i => QProb.mul scale (weights.prob i)
  let W := code.oddsProduct c odds inside
  let R := W.component c
  let p := W.seed.pmf c
  let centerMass := R.probVal (singletonEvent c)
  let leading := QProb.mul (Distance.oddsPower scale d)
    (Distance.objective (Distance.hyperedges code c d) weights)
  let farther := (code.grid.cells.filter (fun word => decide (d < Distance.distance c word))).length
  let error := QProb.scale farther (Distance.oddsPower scale (d+1))
  have small (i : Fin n) : QProb.LT (odds i) QProb.one := by
    have coordinate : weights.num i ≤ weights.den := by
      simpa only [Distance.Weights.prob,QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using weights.bounded i
    have limit : scale.num < scale.den := by
      simpa only [QProb.LT,QProb.one,Nat.mul_one,Nat.one_mul] using unit
    change scale.num*weights.num i*1 < 1*(scale.den*weights.den)
    simp only [Nat.one_mul,Nat.mul_one]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left scale.num coordinate)
      (Nat.mul_lt_mul_of_pos_right limit weights.positive)
  have read := code.oddsWitness_transfer_mass c odds inside small
  have base := code.oddsWitness_center_mass_eq c odds inside (code.oddsProduct_feasible c odds inside small)
  have estimate := Distance.transfer_event_bounds code c d inside positive separated weights scale unit
  have move (t : QProb) : QProb.Equiv (QProb.mul p (QProb.mul centerMass t)) (QProb.mul (code.baseline W) t) :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc p centerMass t))
      (QProb.mul_congr base (QProb.equiv_refl _))
  exact ⟨QProb.le_congr (move leading) (QProb.equiv_symm read)
      (QProb.mul_le_mul (QProb.le_refl p) estimate.1),
    QProb.le_congr (QProb.equiv_symm read) (move (QProb.add leading error))
      (QProb.mul_le_mul (QProb.le_refl p) estimate.2)⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
