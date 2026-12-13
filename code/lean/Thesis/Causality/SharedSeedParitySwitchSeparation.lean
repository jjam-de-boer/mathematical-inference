import Thesis.Causality.SharedSeedParitySwitch
import Thesis.Probability.Distros.EntropySelectedReadout
import Thesis.Probability.Distros.SharedSeedParityEntropy

/-!
# Rejection tolerance for a native parity switch with one missing edge

For the proof only, each seed label is tested in the setting corresponding
to its common first modal bit. This selects the diffuse half of the target.
All actual interventions are the original two hard settings with the same
seed law and mechanisms. The auxiliary selector is used to combine the
retained probability from the two experiments into a single entropy bound.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.GrowingParity

open FiniteProbRecord FiniteProduct Thesis.Causality.SharedSeedSwitch

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The probability and law conditions refer to actual rejected mass and
supported accepted outputs in the two settings. -/
structure WithRejection [DecidableEq Z] (model : Model Z (k+2)) (ε : QProb) : Prop where
  positive : ∀ s, (model.atSetting s).proposal.EventPositive (fun w => !Parity.odd w)
  accepted : ∀ s, (⟨(model.atSetting s).proposal.conditionOn (fun w => !Parity.odd w) (positive s)⟩ :
    Distro (Word (k+2))).SameLaw (target k s)
  rejected : ∀ s, QProb.LE ((model.atSetting s).proposal.probVal Parity.odd) ε

private def keepBudget (ε : QProb) : QProb := ⟨ε.den-5*ε.num,ε.den,ε.den_pos⟩

private def slot [DecidableEq Z] (model : Model Z (k+2)) (z : Z) : Bool := modalBit (model.row z 0 false)

private def selected [DecidableEq Z] (model : Model Z (k+2)) : Protocol Z (k+2) where
  seed := model.seed
  grid := model.grid
  support := model.support
  chance z i := model.chance z i (slot model z)
  bounded z i := model.bounded z i _

private theorem modal_first [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (s : Bool) (z : Z) : (model.atSetting s).modalWord z 0 = slot model z := by
  change modalBit (model.chance z 0 s) = _
  rw [model.chance_of_fixed 0 fixed s z]
  rfl

private def matchesIn [DecidableEq Z] (model : Model Z (k+2)) (s : Bool) (event : Event (Word (k+2))) :
    Event (Z × Word (k+2)) := fun pair =>
  decide (slot model pair.1 = s) && (Parity.acceptedMatch (model.atSetting s) pair &&
    event ((model.atSetting s).modalWord pair.1))

private def matched [DecidableEq Z] (model : Model Z (k+2)) (event : Event (Word (k+2))) :
    Event (Z × Word (k+2)) :=
  fun pair => Parity.acceptedMatch (selected model) pair && event ((selected model).modalWord pair.1)

private theorem selected_component [DecidableEq Z] (model : Model Z (k+2)) (z : Z) (s : Bool)
    (uses : slot model z = s) : (selected model).component z = (model.atSetting s).component z := by
  change (model.atSetting (slot model z)).component z = _
  rw [uses]

private theorem selected_mode [DecidableEq Z] (model : Model Z (k+2)) (z : Z) (s : Bool)
    (uses : slot model z = s) : (selected model).modalWord z = (model.atSetting s).modalWord z := by
  change (model.atSetting (slot model z)).modalWord z = _
  rw [uses]

/-- The auxiliary selected probability is the sum of the retained
unconditional masses from the two declared experimental laws. -/
private theorem matched_sum [DecidableEq Z] (model : Model Z (k+2)) (event : Event (Word (k+2))) :
    QProb.Equiv ((selected model).tagged.probVal (matched model event))
      (QProb.add ((model.atSetting false).tagged.probVal (matchesIn model false event))
        ((model.atSetting true).tagged.probVal (matchesIn model true event))) := by
  let u := fun z => QProb.mul (model.seed.pmf z) (((model.atSetting false).component z).probVal (fun w => matchesIn model false event (z,w)))
  let v := fun z => QProb.mul (model.seed.pmf z) (((model.atSetting true).component z).probVal (fun w => matchesIn model true event (z,w)))
  refine QProb.equiv_trans ((selected model).tagged_event (matched model event)) ?_
  refine QProb.equiv_trans (QProb.listSum_map_congr model.grid.cells _ _ (fun z => ?_))
    (QProb.equiv_trans (QProb.listSum_map_add _ u v) (QProb.add_congr
      (QProb.equiv_symm ((model.atSetting false).tagged_event _)) (QProb.equiv_symm ((model.atSetting true).tagged_event _))))
  have merge (s : Bool) (yes : slot model z = s) :
      (fun w => matched model event (z,w)) = (fun w => matchesIn model s event (z,w)) := by
    funext w
    simp only [matched,matchesIn,yes,decide_true,Bool.true_and,Parity.acceptedMatch,selected_mode model z s yes]
  have none (s : Bool) (no : slot model z ≠ s) :
      (fun w => matchesIn model s event (z,w)) = bottomEvent := by
    funext w
    simp only [matchesIn,decide_eq_false no,Bool.false_and,bottomEvent]
  have zero (s : Bool) (no : slot model z ≠ s) :
      QProb.Equiv (QProb.mul (model.seed.pmf z) (((model.atSetting s).component z).probVal (fun w => matchesIn model s event (z,w)))) QProb.zero := by
    rw [none s no]
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ((model.atSetting s).component z).probVal_false) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  change QProb.Equiv (QProb.mul (model.seed.pmf z) (((selected model).component z).probVal (fun w => matched model event (z,w)))) _
  cases yes : slot model z
  · rw [selected_component model z false yes,merge false yes]
    exact QProb.equiv_symm (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl (u z))
      (zero true (fun e => Bool.false_ne_true (yes.symm.trans e)))) (QProb.add_zero _))
  · rw [selected_component model z true yes,merge true yes]
    exact QProb.equiv_symm (QProb.equiv_trans (QProb.add_congr
      (zero false (fun e => Bool.false_ne_true (e.symm.trans yes))) (QProb.equiv_refl (v z)))
      (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))

private theorem accepted_mass [DecidableEq Z] (model : Model Z (k+2)) (ε : QProb) (fit : WithRejection model ε)
    (s : Bool) (event : Event (Word (k+2))) :
    let r := (model.atSetting s).proposal
    QProb.Equiv (r.probVal (fun w => !Parity.odd w && event w))
      (QProb.mul (r.probVal (fun w => !Parity.odd w)) ((target k s).record.probVal event)) := by
  let r := (model.atSetting s).proposal
  let evidence : Event (Word (k+2)) := fun w => !Parity.odd w
  let a := r.probVal evidence
  let joint := r.probVal (fun w => evidence w && event w)
  have split := QProb.equiv_trans (QProb.equiv_symm (r.conditionOn_probVal evidence event (fit.positive s))) (fit.accepted s event)
  have lift := QProb.mul_congr (QProb.equiv_refl a) split
  refine QProb.equiv_trans (QProb.equiv_symm ?_) lift
  simp only [QProb.Equiv,QProb.mul,QProb.div]
  ac_rfl

private theorem one_setting [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (ε : QProb) (fit : WithRejection model ε) (s : Bool) :
    QProb.LE (keepBudget ε) (QProb.scale 2 ((model.atSetting s).tagged.probVal (matchesIn model s topEvent))) := by
  let p := model.atSetting s
  let M := p.tagged
  let selectedEvent := matchesIn model s topEvent
  let outputBroad : Event (Word (k+2)) := fun w => !Parity.odd w && decide (w 0 = s)
  let disagree : Event (Z × Word (k+2)) := fun pair => !singletonEvent (p.modalWord pair.1) pair.2
  let misses := eventMass M.atoms disagree
  let found := eventMass M.atoms selectedEvent
  let no := eventMass p.proposal.atoms Parity.odd
  let yes := eventMass p.proposal.atoms (fun w => !Parity.odd w)
  let diffuse := eventMass p.proposal.atoms outputBroad
  have broad := QProb.equiv_trans (accepted_mass model ε fit s (fun w => decide (w 0 = s)))
    (QProb.mul_congr (QProb.equiv_refl _) (target_half k s))
  change diffuse*(p.proposal.den*2) = yes*1*p.proposal.den at broad
  have rotate : diffuse*(p.proposal.den*2) = (2*diffuse)*p.proposal.den := by ac_rfl
  rw [Nat.mul_one,rotate] at broad
  have balanced := Nat.eq_of_mul_eq_mul_right p.proposal.den_pos broad
  have cover : eventMass M.atoms (fun pair => outputBroad pair.2) ≤ found+misses := by
    have bound := eventMass_mono M.atoms (fun pair => outputBroad pair.2) (fun pair => selectedEvent pair || disagree pair)
      (fun pair e => by
        by_cases same : pair.2 = p.modalWord pair.1
        · obtain ⟨even,bit⟩ := Bool.and_eq_true_iff.mp e
          have index : slot model pair.1 = s := (modal_first model fixed s pair.1).symm.trans
            ((congrFun same 0).symm.trans (of_decide_eq_true bit))
          have sameWord : pair.2 = (model.atSetting s).modalWord pair.1 := same
          simp only [selectedEvent,matchesIn,index,decide_true,Bool.true_and,Parity.acceptedMatch,even,
            singletonEvent,decide_eq_true sameWord,topEvent,Bool.true_or]
        · simp only [disagree,singletonEvent,decide_eq_false same,Bool.not_false,Bool.or_true])
    have union := eventMass_union_add_inter M.atoms selectedEvent disagree
    change eventMass M.atoms (fun pair => selectedEvent pair || disagree pair) +
      eventMass M.atoms (inter selectedEvent disagree) = found+misses at union
    omega
  have tagged := p.tagged_output outputBroad
  change eventMass M.atoms (fun pair => outputBroad pair.2)*p.proposal.den = diffuse*M.den at tagged
  have disagreeBound := Parity.tagged_mismatch p
  change misses*p.proposal.den ≤ (2*no)*M.den at disagreeBound
  have diffuseBound : diffuse*M.den ≤ found*p.proposal.den+(2*no)*M.den := by
    rw [← tagged]
    refine Nat.le_trans (Nat.mul_le_mul_right p.proposal.den cover) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_refl _) disagreeBound
  have partition : no+yes = p.proposal.den := (eventMass_add_complement _ Parity.odd).trans p.proposal.total_mass
  have costs : p.proposal.den*M.den ≤ (2*found)*p.proposal.den+(5*no)*M.den := by
    have twice := Nat.mul_le_mul_left 2 diffuseBound
    have lifted : yes*M.den ≤ (2*found)*p.proposal.den+(4*no)*M.den := by
      rw [← balanced,Nat.mul_assoc]
      refine Nat.le_trans twice (Nat.le_of_eq ?_)
      rw [Nat.mul_add,← Nat.mul_assoc 2 found,← Nat.mul_assoc 2 (2*no),← Nat.mul_assoc 2 2 no]
    calc
      _ = no*M.den+yes*M.den := (congrArg (fun x => x*M.den) partition).symm.trans (Nat.add_mul _ _ _)
      _ ≤ no*M.den+((2*found)*p.proposal.den+(4*no)*M.den) := Nat.add_le_add_left lifted _
      _ = _ := by
        rw [show (5*no) = 4*no+no from Nat.succ_mul 4 no,Nat.add_mul]
        ac_rfl
  have reject : no*ε.den ≤ ε.num*p.proposal.den := fit.rejected s
  have dominate : ((5*no)*M.den)*ε.den ≤ ((5*ε.num)*M.den)*p.proposal.den := by
    calc
      _ = 5*M.den*(no*ε.den) := by ac_rfl
      _ ≤ 5*M.den*(ε.num*p.proposal.den) := Nat.mul_le_mul_left _ reject
      _ = _ := by ac_rfl
  have raised := Nat.mul_le_mul_right ε.den costs
  rw [Nat.add_mul] at raised
  have finish : ((ε.den-5*ε.num)*M.den)*p.proposal.den ≤ ((2*found)*ε.den)*p.proposal.den := by
    rw [Nat.sub_mul,Nat.sub_mul]
    have shuffle : (ε.den*M.den)*p.proposal.den = (p.proposal.den*M.den)*ε.den := by ac_rfl
    have shuffle' : ((2*found)*p.proposal.den)*ε.den = ((2*found)*ε.den)*p.proposal.den := by ac_rfl
    rw [shuffle,← shuffle']
    omega
  exact Nat.le_of_mul_le_mul_right finish p.proposal.den_pos

private theorem average_bound (q a b : QProb) (l : QProb.LE q (QProb.scale 2 a)) (r : QProb.LE q (QProb.scale 2 b)) :
    QProb.LE q (QProb.add a b) := by
  change q.num*a.den ≤ (2*a.num)*q.den at l
  change q.num*b.den ≤ (2*b.num)*q.den at r
  have plus := Nat.add_le_add (Nat.mul_le_mul_right b.den l) (Nat.mul_le_mul_right a.den r)
  have twoLeft : q.num*a.den*b.den+q.num*b.den*a.den = 2*(q.num*(a.den*b.den)) := by
    rw [Nat.two_mul]
    congr 1 <;> ac_rfl
  have twoRight : (2*a.num)*q.den*b.den+(2*b.num)*q.den*a.den = 2*((a.num*b.den+b.num*a.den)*q.den) := by
    rw [Nat.add_mul,Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [twoLeft,twoRight] at plus
  exact Nat.le_of_mul_le_mul_left plus (by decide : 0 < 2)

private theorem selected_mass [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (ε : QProb) (fit : WithRejection model ε) :
    QProb.LE (keepBudget ε) ((selected model).tagged.probVal (matched model topEvent)) :=
  QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (matched_sum model topEvent))
    (average_bound _ _ _ (one_setting model fixed ε fit false) (one_setting model fixed ε fit true))


private def singletonCap (k : Nat) : PositiveRatio :=
  ⟨1,2*size k,Nat.zero_lt_one,Nat.mul_pos (by decide) (by rw [size_eq]; exact Nat.pow_pos (by decide))⟩

private theorem cap_one_setting [DecidableEq Z] (model : Model Z (k+2)) (ε : QProb)
    (fit : WithRejection model ε) (s : Bool) (w : Word (k+2)) (broad : w 0 = s) :
    QProb.LE ((model.atSetting s).tagged.probVal (matchesIn model s (singletonEvent w))) (singletonCap k).toQProb := by
  let p := model.atSetting s
  let event := fun x : Word (k+2) => !Parity.odd x && singletonEvent w x
  have covered := p.tagged.probVal_mono (matchesIn model s (singletonEvent w)) (fun pair => event pair.2) (fun pair appears => by
    obtain ⟨_,m,h⟩ := Bool.and_eq_true_iff.mp appears |>.imp_right Bool.and_eq_true_iff.mp
    obtain ⟨even,same⟩ := Bool.and_eq_true_iff.mp m
    have exactly : pair.2 = w := (of_decide_eq_true same : pair.2 = p.modalWord pair.1).trans (of_decide_eq_true h)
    exact Bool.and_eq_true_iff.mpr ⟨even,decide_eq_true exactly⟩)
  have ledger := QProb.equiv_trans (p.tagged_output event) (accepted_mass model ε fit s (singletonEvent w))
  refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) ledger covered) ?_
  have bound := QProb.mul_le_mul (p.proposal.probVal_le_one (fun x => !Parity.odd x)) (target_cell_cap k s w broad)
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) bound

private theorem cap_other_setting [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (s : Bool) (w : Word (k+2)) (wrong : w 0 ≠ s) :
    QProb.Equiv ((model.atSetting s).tagged.probVal (matchesIn model s (singletonEvent w))) QProb.zero := by
  let p := model.atSetting s
  refine QProb.equiv_trans (p.tagged.probVal_congr _ bottomEvent (fun pair => ?_)) p.tagged.probVal_false
  cases taken : matchesIn model s (singletonEvent w) pair with
  | false => rfl
  | true =>
    obtain ⟨source,_,readout⟩ := Bool.and_eq_true_iff.mp taken |>.imp_right Bool.and_eq_true_iff.mp
    have same : p.modalWord pair.1 = w := of_decide_eq_true readout
    have q := (congrFun same 0).symm.trans (modal_first model fixed s pair.1)
    exact False.elim (wrong (q.trans (of_decide_eq_true source)))

private theorem selected_cap [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false) (ε : QProb)
    (fit : WithRejection model ε) (w : Word (k+2)) :
    QProb.LE ((selected model).tagged.probVal (matched model (singletonEvent w))) (singletonCap k).toQProb := by
  have equal := matched_sum model (singletonEvent w)
  let mass := fun s => (model.atSetting s).tagged.probVal (matchesIn model s (singletonEvent w))
  cases bit : w 0 with
  | false =>
    have absent := cap_other_setting model fixed true w (fun h => Bool.false_ne_true (bit.symm.trans h))
    have collapse := QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl (mass false)) absent) (QProb.add_zero _)
    exact QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans equal collapse)) (QProb.equiv_refl _)
      (cap_one_setting model ε fit false w bit)
  | true =>
    have absent := cap_other_setting model fixed false w (fun h => Bool.false_ne_true (h.symm.trans bit))
    have collapse := QProb.equiv_trans (QProb.add_congr absent (QProb.equiv_refl (mass true)))
      (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))
    exact QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans equal collapse)) (QProb.equiv_refl _)
      (cap_one_setting model ε fit true w bit)


private def oneBit : ExactLog := ExactLog.log (PositiveRatio.ofNat 2 (by decide))

/-- The nonasymptotic lower bound `(1-5ε)*(k+1)-1` in bits. -/
def restrictedRejectionCost (k : Nat) (ε : QProb) : ExactLog :=
  ExactLog.sub (ExactLog.scaleRatio (keepBudget ε) (restrictedCost k)) oneBit

private theorem weight_mono {p q : QProb} (order : QProb.LE p q) {x : ExactLog}
    (nonnegative : ExactLog.LE ExactLog.zero x) : ExactLog.LE (ExactLog.scaleRatio p x) (ExactLog.scaleRatio q x) := by
  have add := ExactLog.le_add_of_nonneg_right (ExactLog.scaleRatio p x) (ExactLog.scaleRatio (QProb.sub q p order) x)
    (ExactLog.scaleRatio_nonnegative _ nonnegative)
  have split := ExactLog.equiv_trans
    (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight p (QProb.sub q p order) x))
    (ExactLog.scaleRatio_weight_congr
      (QProb.equiv_trans (QProb.add_comm _ _) (QProb.sub_add q p order)) x)
  exact (ExactLog.le_congr (ExactLog.equiv_refl _) split).mp add

private theorem restrictedCost_nonnegative (k : Nat) : ExactLog.LE ExactLog.zero (restrictedCost k) := by
  change ExactLog.LE (ExactLog.log PositiveRatio.one) (ExactLog.log ((PositiveRatio.ofNat 2 (by decide)).pow (k+1)))
  apply (ExactLog.log_le_log_iff _ _).mpr
  change 1*1^(k+1) ≤ 2^(k+1)*1
  simpa only [Nat.one_pow,Nat.one_mul,Nat.mul_one] using (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(k+1))

/-- A missing first-bit switch edge gives an entropy penalty linear in
the number of bits at every fixed rejection below one fifth. The proof
uses unconditional matches across both experiments and pays at most
one bit for the selection loss, even when some cells remain null. -/
theorem restricted_rejection_lower [DecidableEq Z] (model : Model Z (k+2)) (fixed : model.canRead 0 = false)
    (ε : QProb) (small : 5*ε.num < ε.den) (fit : WithRejection model ε) :
    ExactLog.LE (restrictedRejectionCost k ε) model.cost := by
  let p := selected model
  let source := p.tagged
  let gate := matched model topEvent
  let read := fun pair : Z × Word (k+2) => p.modalWord pair.1
  let cells := ExchangeableCountEntropy.binaryGrid (k+2)
  let complete := ExchangeableCountEntropy.binaryGrid_complete (k+2)
  have probability := selected_mass model fixed ε fit
  have live : source.EventPositive gate := by
    change (ε.den-5*ε.num)*source.den ≤ (eventMass source.atoms gate)*ε.den at probability
    by_cases present : source.EventPositive gate
    · exact present
    · have no : eventMass source.atoms gate = 0 := Nat.eq_zero_of_not_pos present
      rw [no,Nat.zero_mul] at probability
      exact False.elim ((Nat.not_le_of_lt (Nat.mul_pos (Nat.sub_pos_of_lt small) source.den_pos)) probability)
  let m : PositiveRatio := ⟨eventMass source.atoms gate,source.den,live,source.den_pos⟩
  have bound := selected_readout_cap_le source gate live read cells complete (singletonCap k) (fun w _ => by
    have gateEq : (fun x => gate x && singletonEvent w (read x)) = matched model (singletonEvent w) := by
      funext x
      simp only [gate,matched,topEvent,Bool.and_true,read,p]
    rw [gateEq]
    exact selected_cap model fixed ε fit w)
  have arithmetic := Parity.selection_rate_bound m PositiveRatio.one (k+1) (source.probVal_le_one gate) (QProb.le_refl _)
  have capEq : PositiveRatio.one.mul (((PositiveRatio.ofNat 2 (by decide)).pow (k+1)).inv) = singletonCap k := by
    apply PositiveRatio.ext
    · change 1*1^(k+1) = 1
      rw [Nat.one_pow,Nat.one_mul]
    · change 1*2^(k+1) = 2*size k
      rw [size_eq,Nat.one_mul,Nat.pow_succ,Nat.mul_comm]
  change ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio m.toQProb (restrictedCost k)) oneBit) _ at arithmetic
  rw [capEq] at arithmetic
  have same : (⟨source.map read⟩ : Distro (Word (k+2))).SameLaw (model.seed.map p.modalWord) := by
    intro event
    refine QProb.equiv_trans (source.map_probVal read event) ?_
    exact QProb.equiv_trans (p.tagged_seed_marginal (fun z => event (p.modalWord z)))
      (QProb.equiv_symm (model.seed.record.map_probVal p.modalWord event))
  have coincides := Distro.entropy_sameLaw same cells (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
  have paid := model.seed.entropy_map_le_supported p.modalWord model.grid cells model.support
    (fun atom _ _ => complete atom.1) (fun z _ => complete (p.modalWord z))
  have start := ExactLog.add_le_add (weight_mono probability (restrictedCost_nonnegative k)) (ExactLog.le_refl (ExactLog.neg oneBit))
  exact ExactLog.le_trans start (ExactLog.le_trans arithmetic
    (ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _) coincides).mp bound) paid))

/-- The same fit stated directly on the native hard intervention records. -/
structure NativeWithRejection (model : Model (Fin m) (k+2)) (ε : QProb) : Prop where
  positive : ∀ s, (nativeProposal model s).EventPositive (fun w => !Parity.odd w)
  accepted : ∀ s, (⟨(nativeProposal model s).conditionOn (fun w => !Parity.odd w) (positive s)⟩ :
    Distro (Word (k+2))).SameLaw (target k s)
  rejected : ∀ s, QProb.LE ((nativeProposal model s).probVal Parity.odd) ε

/-- The lower bound applies to the actual SCM, with the missing edge
read from the native graph and the fit read from the native laws. -/
theorem native_restricted_rejection_lower (model : Model (Fin m) (k+2)) (ε : QProb) (small : 5*ε.num < ε.den)
    (missing : (nativeSignature model).directed (0 : Fin ((k+2)+1)) (0 : Fin (k+2)).succ = false)
    (fit : NativeWithRejection model ε) : ExactLog.LE (restrictedRejectionCost k ε) model.cost := by
  have fixed : model.canRead 0 = false := (native_reads_switch model 0).symm.trans missing
  have positive (s : Bool) : (model.atSetting s).proposal.EventPositive (fun w => !Parity.odd w) :=
    (QProb.equiv_num_pos_iff (nativeProposal_sameLaw model s (fun w => !Parity.odd w))).mp (fit.positive s)
  have rows (s : Bool) : (⟨(model.atSetting s).proposal.conditionOn (fun w => !Parity.odd w) (positive s)⟩ :
      Distro (Word (k+2))).SameLaw (target k s) := by
    intro event
    let evidence : Event (Word (k+2)) := fun w => !Parity.odd w
    refine QProb.equiv_trans ((model.atSetting s).proposal.conditionOn_probVal evidence event (positive s)) ?_
    refine QProb.equiv_trans (QProb.div_congr (QProb.equiv_symm (nativeProposal_sameLaw model s _))
      (QProb.equiv_symm (nativeProposal_sameLaw model s _)) (positive s) (fit.positive s)) ?_
    exact QProb.equiv_trans (QProb.equiv_symm ((nativeProposal model s).conditionOn_probVal evidence event (fit.positive s)))
      (fit.accepted s event)
  exact restricted_rejection_lower model fixed ε small ⟨positive,rows,fun s =>
    QProb.le_congr (nativeProposal_sameLaw model s Parity.odd) (QProb.equiv_refl _) (fit.rejected s)⟩


/-- The responsive native witness meets every supported rational
rejection target with the same entropy as at certainty. -/
theorem responsive_native_jitter_fit (k : Nat) (ε : QProb) (strict : ε.num < ε.den) :
    let bounded : QProb.LE ε QProb.one := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using Nat.le_of_lt strict
    NativeWithRejection (responsiveJitter k ε bounded) ε := by
  let bounded : QProb.LE ε QProb.one := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using Nat.le_of_lt strict
  let model := responsiveJitter k ε bounded
  have live (s : Bool) : (nativeProposal model s).EventPositive (fun w => !Parity.odd w) :=
    (responsiveJitter_accepted_law k ε strict s).elim (fun h _ => h)
  refine ⟨live,?_ ,fun s => Nat.le_of_eq (responsiveJitter_rejection k ε bounded s)⟩
  intro s
  obtain ⟨_,law⟩ := responsiveJitter_accepted_law k ε strict s
  exact law

private def oneTwentieth : QProb := ⟨1,20,by decide⟩
private def threeQuarters : QProb := ⟨3,4,by decide⟩

/-- At five percent rejection the conventionally scaled lower bound is
`3*(k+1)/4 - 1`. The missing edge is a native signature statement. -/
theorem native_lower_at_one_twentieth (model : Model (Fin m) (k+2))
    (missing : (nativeSignature model).directed (0 : Fin ((k+2)+1)) (0 : Fin (k+2)).succ = false)
    (fit : NativeWithRejection model oneTwentieth) :
    ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio threeQuarters (restrictedCost k)) oneBit) model.cost := by
  have bound := native_restricted_rejection_lower model oneTwentieth (by decide) missing fit
  have weights : QProb.Equiv (keepBudget oneTwentieth) threeQuarters := by decide
  have convert := ExactLog.add_congr (ExactLog.scaleRatio_weight_congr weights (restrictedCost k))
    (ExactLog.equiv_refl (ExactLog.neg oneBit))
  exact (ExactLog.le_congr convert (ExactLog.equiv_refl _)).mp bound

/-- The responsive witness accepts exactly nineteen twentieths under
both surgeries while its cost stays `1+k/2`. -/
theorem native_responsive_at_one_twentieth (k : Nat) :
    let model := responsiveJitter k oneTwentieth (by decide)
    NativeWithRejection model oneTwentieth ∧ ExactLog.Equiv model.cost (responsiveCost k) ∧
      ∀ s, QProb.Equiv ((nativeProposal model s).probVal Parity.odd) oneTwentieth :=
  ⟨responsive_native_jitter_fit k oneTwentieth (by decide),responsiveJitter_cost _ _ _,responsiveJitter_rejection _ _ _⟩


private theorem scaled_bits (weight : QProb) (n : Nat) :
    ExactLog.scaleRatio weight (ExactLog.scaleNat n oneBit) =
      ExactLog.ofSignedRatio ⟨Int.ofNat (n*weight.num),weight.den,weight.den_pos⟩ := by
  have positiveExponent : (Int.ofNat (n*weight.num)).toNat = n*weight.num := rfl
  have negativeExponent : (-Int.ofNat (n*weight.num)).toNat = 0 := Int.toNat_neg_natCast _
  simp only [oneBit,ExactLog.scaleRatio,ExactLog.scaleNat,ExactLog.log,ExactLog.ofSignedRatio,PositiveRatio.ofNat,
    PositiveRatio.pow,Nat.one_mul,Nat.one_pow,positiveExponent,negativeExponent,Nat.pow_zero,← Nat.pow_mul]

private theorem oneBit_ratio : oneBit = ExactLog.ofSignedRatio SignedRatio.one := rfl

/-- At five percent rejection the restricted native model pays at least
`(k - 5)/4` more bits than the exhibited responsive native model. Thus
the guaranteed gap is positive from eight output bits and grows by one
quarter bit per additional output coordinate. -/
theorem native_gap_at_one_twentieth (model : Model (Fin m) (k+2))
    (missing : (nativeSignature model).directed (0 : Fin ((k+2)+1)) (0 : Fin (k+2)).succ = false)
    (fit : NativeWithRejection model oneTwentieth) :
    ExactLog.LE (ExactLog.add (responsiveCost k) (ExactLog.ofSignedRatio ⟨Int.ofNat k-5,4,by decide⟩)) model.cost := by
  let r : SignedRatio := ⟨3*(Int.ofNat k+1)-4,4,by decide⟩
  have lower : ExactLog.Equiv (ExactLog.sub (ExactLog.scaleRatio threeQuarters (restrictedCost k)) oneBit)
      (ExactLog.ofSignedRatio r) := by
    change ExactLog.Equiv (ExactLog.sub (ExactLog.scaleRatio threeQuarters (ExactLog.scaleNat (k+1) oneBit)) oneBit) _
    rw [scaled_bits]
    unfold ExactLog.sub
    rw [oneBit_ratio,← ExactLog.ofSignedRatio_neg]
    refine ExactLog.equiv_trans (ExactLog.ofSignedRatio_add _ _) (ExactLog.ofSignedRatio_congr ?_)
    simp only [r,threeQuarters,SignedRatio.Equiv,SignedRatio.add,SignedRatio.neg,SignedRatio.one,Int.natCast_add,
      Int.natCast_mul,Int.natCast_one,Int.mul_one]
    have products : Int.ofNat ((k+1)*3) = (Int.ofNat k+1)*3 := by
      change ((((k+1)*3 : Nat) : Int)) = (Int.ofNat k+1)*3
      push_cast
      rfl
    rw [products]
    omega
  have responsiveValue : ExactLog.Equiv (responsiveCost k) (ExactLog.ofSignedRatio ⟨Int.ofNat k+2,2,by decide⟩) := by
    change ExactLog.Equiv (ExactLog.add oneBit (ExactLog.scaleRatio ⟨1,2,by decide⟩ (ExactLog.scaleNat k oneBit))) _
    rw [scaled_bits,oneBit_ratio]
    refine ExactLog.equiv_trans (ExactLog.ofSignedRatio_add _ _) (ExactLog.ofSignedRatio_congr ?_)
    simp only [SignedRatio.Equiv,SignedRatio.add,SignedRatio.one,Int.natCast_mul,Int.natCast_one,Int.mul_one,Int.one_mul,Nat.mul_one]
    omega
  have combined : ExactLog.Equiv (ExactLog.add (responsiveCost k) (ExactLog.ofSignedRatio ⟨Int.ofNat k-5,4,by decide⟩))
      (ExactLog.ofSignedRatio r) := by
    refine ExactLog.equiv_trans (ExactLog.add_congr responsiveValue (ExactLog.equiv_refl _)) ?_
    refine ExactLog.equiv_trans (ExactLog.ofSignedRatio_add _ _) (ExactLog.ofSignedRatio_congr ?_)
    simp only [r,SignedRatio.Equiv,SignedRatio.add,Int.natCast_mul]
    omega
  exact (ExactLog.le_congr (ExactLog.equiv_trans lower (ExactLog.equiv_symm combined))
    (ExactLog.equiv_refl _)).mp (native_lower_at_one_twentieth model missing fit)

end Thesis.Probability.Distros.SharedSeedAcceptance.Interventions.GrowingParity
