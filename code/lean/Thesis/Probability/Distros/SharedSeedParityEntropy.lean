import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.Distros.EntropySelectedReadout

/-!
# Parity acceptance and the entropy cost of modal matches

Conditioning creates exact uniformity on the even-parity code. To get
an entropy converse at an arbitrary rate, retain only the proposals
that coincide with their seed's accepted modal word. Their weighted
conditional readout entropy is paid for by the unconditional seed.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord

private def oneBit : ExactLog := ExactLog.log (PositiveRatio.ofNat 2 (by decide))

private theorem weight_mono {p q : QProb} (order : QProb.LE p q) {x : ExactLog}
    (nonnegative : ExactLog.LE ExactLog.zero x) : ExactLog.LE (ExactLog.scaleRatio p x) (ExactLog.scaleRatio q x) := by
  have add := ExactLog.le_add_of_nonneg_right (ExactLog.scaleRatio p x) (ExactLog.scaleRatio (QProb.sub q p order) x)
    (ExactLog.scaleRatio_nonnegative _ nonnegative)
  have split := ExactLog.equiv_trans
    (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight p (QProb.sub q p order) x))
    (ExactLog.scaleRatio_weight_congr
      (QProb.equiv_trans (QProb.add_comm _ _) (QProb.sub_add q p order)) x)
  exact (ExactLog.le_congr (ExactLog.equiv_refl _) split).mp add

/-- The selected mass `m` may be smaller than the accepted mass `p`.
Replacing `log₂(m/p)` by zero overestimates the bound by at most one bit,
because its negative contribution is bounded by the binary entropy at
`m/p`. This bound is absolute, even when the ratio is close to zero. -/
theorem selection_loss (m p : PositiveRatio) (order : QProb.LE m.toQProb p.toQProb)
    (unit : QProb.LE p.toQProb QProb.one) :
    ExactLog.LE (ExactLog.neg oneBit) (ExactLog.scaleRatio m.toQProb (ExactLog.log (m.mul p.inv))) := by
  let u := m.mul p.inv
  have bounded : QProb.LE u.toQProb QProb.one := by
    change (m.num*p.den)*1 ≤ 1*(m.den*p.num)
    simpa only [Nat.mul_one,Nat.one_mul,Nat.mul_comm] using order
  have high : QProb.LE m.toQProb u.toQProb := by
    change m.num*(m.den*p.num) ≤ (m.num*p.den)*m.den
    have cap : p.num ≤ p.den := by simpa only [PositiveRatio.toQProb,QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using unit
    calc
      _ ≤ m.num*(m.den*p.den) := Nat.mul_le_mul_left m.num (Nat.mul_le_mul_left m.den cap)
      _ = _ := by ac_rfl
  have logPos : ExactLog.LE ExactLog.zero (ExactLog.log u.inv) := by
    change ExactLog.LE (ExactLog.log PositiveRatio.one) (ExactLog.log u.inv)
    apply (ExactLog.log_le_log_iff _ _).mpr
    change 1*u.num ≤ u.den*1
    simpa only [QProb.LE,PositiveRatio.toQProb,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  have t := weight_mono high logPos
  have term : entropyTerm u.toQProb = ExactLog.scaleRatio u.toQProb (ExactLog.log u.inv) := by
    have live := u.num_pos
    simp only [entropyTerm,PositiveRatio.toQProb,live,↓reduceDIte]
  have comparison := ExactLog.le_add_of_nonneg_right (entropyTerm u.toQProb) (entropyTerm (otherMass u.toQProb))
    (entropyTerm_nonnegative _ (otherMass_bounded _))
  have h := ExactLog.le_trans t (term ▸ ExactLog.le_trans comparison (binaryEntropy_le_one _ bounded))
  have neg := (ExactLog.neg_le_neg_iff _ _).mpr h
  rw [← ExactLog.scaleRatio_neg,ExactLog.log_inv,ExactLog.neg_neg] at neg
  exact neg

/-- For a code of size `2^n`, a selection cap of `accept / 2^n` pays
at least `m*n - 1` bits. Positivity is required only because the proof
passes through the supported conditional selected law. -/
theorem selection_rate_bound (m p : PositiveRatio) (n : Nat)
    (order : QProb.LE m.toQProb p.toQProb) (unit : QProb.LE p.toQProb QProb.one) :
    let card := (PositiveRatio.ofNat 2 (by decide)).pow n
    ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio m.toQProb (ExactLog.scaleNat n oneBit)) oneBit)
      (ExactLog.scaleRatio m.toQProb (ExactLog.log (((p.mul card.inv).mul m.inv).inv))) := by
  let card := (PositiveRatio.ofNat 2 (by decide)).pow n
  have rewriteInv : PositiveRatio.Equiv (((p.mul card.inv).mul m.inv).inv) ((m.mul p.inv).mul card) := by
    rw [PositiveRatio.inv_mul,PositiveRatio.inv_mul,PositiveRatio.inv_inv,PositiveRatio.inv_inv]
    simp only [PositiveRatio.Equiv,QProb.Equiv,PositiveRatio.toQProb,PositiveRatio.inv,PositiveRatio.mul]
    ac_rfl
  have split := (ExactLog.log_equiv_log_iff _ _).mpr rewriteInv
  rw [← ExactLog.log_mul,ExactLog.log_pow] at split
  have distributed := ExactLog.equiv_trans (ExactLog.scaleRatio_value_congr m.toQProb split)
    (ExactLog.scaleRatio_add_value _ _ _)
  have loss := selection_loss m p order unit
  have lower := ExactLog.add_le_add (ExactLog.le_refl (ExactLog.scaleRatio m.toQProb (ExactLog.scaleNat n oneBit))) loss
  exact (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.equiv_symm distributed))).mp lower


/-- The nonnegative part of twice a probability minus one. For an
acceptance threshold at or above one half this is `2*a - 1`. -/
def excess (a : QProb) : QProb := ⟨2*a.num-a.den,a.den,a.den_pos⟩

theorem excess_mono {a p : QProb} (order : QProb.LE a p) : QProb.LE (excess a) (excess p) := by
  change (2*a.num-a.den)*p.den ≤ (2*p.num-p.den)*a.den
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm p.den a.den]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 order) _

private theorem excess_le_matches [DecidableEq Z] (model : Protocol Z n) :
    QProb.LE (excess (model.proposal.probVal (fun w => !odd w)))
      (model.tagged.probVal (acceptedMatch model)) := by
  let r := model.proposal
  let m := eventMass model.tagged.atoms (acceptedMatch model)
  let yes := eventMass r.atoms (fun w => !odd w)
  let no := eventMass r.atoms odd
  have split : no+yes = r.den := (eventMass_add_complement _ odd).trans r.total_mass
  have mixed := proposal_match model
  change yes * (model.tagged.den*r.den) ≤ (m*r.den+no*model.tagged.den)*r.den at mixed
  rw [← Nat.mul_assoc] at mixed
  have paid := Nat.le_of_mul_le_mul_right mixed r.den_pos
  change (2*yes-r.den)*model.tagged.den ≤ m*r.den
  have converted : (2*yes-r.den)*model.tagged.den =
      2*(yes*model.tagged.den)-(no*model.tagged.den+yes*model.tagged.den) := by
    rw [Nat.sub_mul,Nat.mul_assoc,← split,Nat.add_mul]
  rw [converted]
  omega

private theorem oneBit_nonnegative : ExactLog.LE ExactLog.zero oneBit := by decide

private theorem cardinal_nonnegative (n : Nat) : ExactLog.LE ExactLog.zero (ExactLog.scaleNat n oneBit) := by
  change ExactLog.LE (ExactLog.log PositiveRatio.one) (ExactLog.log ((PositiveRatio.ofNat 2 (by decide)).pow n))
  apply (ExactLog.log_le_log_iff _ _).mpr
  change 1*1^n ≤ 2^n*1
  simpa only [Nat.one_pow,Nat.one_mul,Nat.mul_one] using (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^n)



private def acceptedRate [DecidableEq Z] (model : Protocol Z (n+1)) (a : QProb)
    (fit : (code n).Feasible model a) : PositiveRatio :=
  ⟨eventMass model.proposal.atoms (code n).accept,model.proposal.den,fit.supported,model.proposal.den_pos⟩

private def acceptedCap (p : PositiveRatio) (n : Nat) : PositiveRatio :=
  p.mul (((PositiveRatio.ofNat 2 (by decide)).pow n).inv)

/-- The uniform fit caps the selected mass of every output label by
`accept / code size`. On a modal match, the readout label is the actual
accepted output. Outside the code the selected event has mass zero. -/
private theorem match_cell_cap [DecidableEq Z] (model : Protocol Z (n+1)) (a : QProb)
    (fit : (code n).Feasible model a) (w : Word (n+1)) :
    QProb.LE (model.tagged.probVal (fun pair => acceptedMatch model pair && singletonEvent w (model.modalWord pair.1)))
      (acceptedCap (acceptedRate model a fit) n).toQProb := by
  let event : Event (Z × Word (n+1)) := fun pair => acceptedMatch model pair && singletonEvent w (model.modalWord pair.1)
  have exactWord (pair : Z × Word (n+1)) (listed : event pair = true) : pair.2 = w := by
    obtain ⟨selected,read⟩ := Bool.and_eq_true_iff.mp listed
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp selected).2 : pair.2 = model.modalWord pair.1).trans
      (of_decide_eq_true read)
  have even (pair : Z × Word (n+1)) (listed : event pair = true) : (code n).accept pair.2 = true := by
    rw [code_accept]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp listed).1).1
  by_cases inside : w ∈ (code n).grid.cells
  · have modalCap := ((code n).conditionOn_uniform model fit.supported).mpr fit.uniform w inside
    have marginal := model.tagged_output (singletonEvent w)
    have order := model.tagged.probVal_mono event (fun pair => singletonEvent w pair.2)
      (fun pair appears => decide_eq_true (exactWord pair appears))
    refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) marginal order) ?_
    have exact : QProb.Equiv (model.proposal.probVal (singletonEvent w)) (acceptedCap (acceptedRate model a fit) n).toQProb := by
      unfold acceptedCap acceptedRate
      simp only [PositiveRatio.toQProb,PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.pow,
        PositiveRatio.ofNat,QProb.Equiv,Nat.one_pow,Nat.mul_one,FiniteProbRecord.probVal] at modalCap ⊢
      rw [code_size] at modalCap
      simpa only [QProb.mul,QProb.ofNat,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using modalCap
    exact Nat.le_of_eq exact
  · have empty : QProb.Equiv (model.tagged.probVal event) QProb.zero := by
      refine QProb.equiv_trans (model.tagged.probVal_congr event bottomEvent ?_) model.tagged.probVal_false
      intro pair
      cases e : event pair
      · rfl
      · exact False.elim (inside ((code n).accepts_iff w |>.mp ((exactWord pair e) ▸ even pair e)))
    exact QProb.le_congr (QProb.equiv_symm empty) (QProb.equiv_refl _) (QProb.zero_le _)


/-- For `n+1` bits and a positive uniform fit at threshold `a`, the
unconditional seed costs at least `(2*a-1)₊ * n - 1` bits. Selection
support is case split, so an instance with no accepted modal matches
still satisfies the converse. -/
theorem frontier_lower [DecidableEq Z] (model : Protocol Z (n+1)) (a : QProb)
    (fit : (code n).Feasible model a) :
    ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio (excess a) (ExactLog.scaleNat n oneBit)) oneBit) model.cost := by
  let source := model.tagged
  let gate := acceptedMatch model
  let weight := source.probVal gate
  let p := acceptedRate model a fit
  let g := model.modalWord
  have pSame : p.toQProb = model.proposal.probVal (fun w => !odd w) := by
    change model.proposal.probVal ((code n).accept) = _
    rw [show (code n).accept = (fun w => !odd w) from funext code_accept]
  have weightLe : QProb.LE (excess a) weight := by
    have actual := excess_le_matches model
    rw [← pSame] at actual
    exact QProb.le_trans (excess_mono fit.rate) actual
  by_cases live : source.EventPositive gate
  · let m : PositiveRatio := ⟨eventMass source.atoms gate,source.den,live,source.den_pos⟩
    let grid := ExchangeableCountEntropy.binaryGrid (n+1)
    let complete := ExchangeableCountEntropy.binaryGrid_complete (n+1)
    let read := fun pair : Z × Word (n+1) => g pair.1
    have order : QProb.LE m.toQProb p.toQProb := by
      have denominator := model.tagged_output (fun w => !odd w)
      rw [← pSame] at denominator
      refine QProb.le_congr (QProb.equiv_refl _) denominator ?_
      apply source.probVal_mono
      intro pair selected
      exact (Bool.and_eq_true_iff.mp selected).1
    have bound := selection_rate_bound m p n order (model.proposal.probVal_le_one (code n).accept)
    have entropy := selected_readout_cap_le source gate live read grid complete (acceptedCap p n)
      (fun w _ => match_cell_cap model a fit w)
    have same : (⟨source.map read⟩ : Distro (Word (n+1))).SameLaw (model.seed.map g) := by
      intro event
      exact QProb.equiv_trans (source.map_probVal read event)
        (QProb.equiv_trans (model.tagged_seed_marginal (fun z => event (g z)))
          (QProb.equiv_symm (model.seed.record.map_probVal g event)))
    have sameCost := Distro.entropy_sameLaw same grid (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
    have cost := model.seed.entropy_map_le_supported g model.grid grid model.support
      (fun atom _ _ => complete atom.1) (fun z _ => complete (g z))
    have start := ExactLog.add_le_add (weight_mono weightLe (cardinal_nonnegative n)) (ExactLog.le_refl (ExactLog.neg oneBit))
    exact ExactLog.le_trans start (ExactLog.le_trans bound
      (ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _) sameCost).mp entropy) cost))
  · have zeroWeight : weight.num = 0 := Nat.eq_zero_of_not_pos live
    have zeroExcess : (excess a).num = 0 := by
      change (excess a).num * weight.den ≤ weight.num * (excess a).den at weightLe
      rw [zeroWeight,Nat.zero_mul] at weightLe
      exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero weightLe)).resolve_right (Nat.ne_of_gt weight.den_pos)
    have zero : QProb.Equiv (excess a) QProb.zero := by simp only [QProb.Equiv,zeroExcess,QProb.zero,Nat.zero_mul]
    have vanished := ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr zero (ExactLog.scaleNat n oneBit))
      (ExactLog.scaleRatio_zero_weight _)
    have reduction := ExactLog.add_congr vanished (ExactLog.equiv_refl (ExactLog.neg oneBit))
    rw [ExactLog.zero_add] at reduction
    exact (ExactLog.le_congr reduction (ExactLog.equiv_refl _)).mpr (ExactLog.le_trans
      (by decide : ExactLog.LE (ExactLog.neg oneBit) ExactLog.zero) (model.seed.entropy_nonnegative model.grid model.support))

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
