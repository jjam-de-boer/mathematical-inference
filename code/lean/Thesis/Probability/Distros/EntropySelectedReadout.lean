import Thesis.Probability.Distros.EntropyConcavity
import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.Distros.EntropyDominantMass
import Thesis.Probability.FiniteRecordAlmostSure

/-!
# Entropy of a deterministic readout selected by a finite event

The selection event may depend on additional random outcomes. The readout
itself is fixed by the paid-for label. Conditioning can increase entropy,
but the weighted contribution of the selected branch is bounded by the
original unconditional cost. The proof splits the actual record in two.
A null complement is treated before forming its conditional law.
-/

namespace Thesis.Probability

open Distros FiniteProbRecord

private theorem event_partition (atoms : List (A × Nat)) (gate event : Event A) :
    eventMass atoms (fun a => gate a && event a) + eventMass atoms (fun a => !gate a && event a) = eventMass atoms event := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    obtain ⟨a,w⟩ := atom
    cases hg : gate a <;> cases he : event a <;> simp [eventMass,hg,he] <;> omega

private theorem map_conditioned_mass (source : FiniteProbRecord A) (gate : Event A)
    (supported : source.EventPositive gate) (encode : A → B) (event : Event B) :
    ((source.conditionOn gate supported).map encode).probVal event =
      ⟨eventMass source.atoms (fun a => gate a && event (encode a)),eventMass source.atoms gate,supported⟩ := by
  simp only [FiniteProbRecord.map,FiniteProbRecord.probVal,FiniteProbRecord.conditionOn,
    eventMass_map_labels,eventMass_filter_event]

private theorem mixed_conditioned (source : FiniteProbRecord A) (gate : Event A) (encode : A → B)
    (left : source.EventPositive gate) (right : source.EventPositive (fun a => !gate a)) :
    let l := eventMass source.atoms gate
    let r := eventMass source.atoms (fun a => !gate a)
    let lp : Distro B := ⟨(source.conditionOn gate left).map encode⟩
    let rp : Distro B := ⟨(source.conditionOn (fun a => !gate a) right).map encode⟩
    (lp.mixture rp l r (Nat.add_pos_left left _)).SameLaw ⟨source.map encode⟩ := by
  dsimp only
  intro event
  let l := eventMass source.atoms gate
  let r := eventMass source.atoms (fun a => !gate a)
  have split := (eventMass_add_complement source.atoms gate).trans source.total_mass
  refine QProb.equiv_trans (FiniteProbRecord.mixture_probVal _ _ l r (Nat.add_pos_left left _) event) ?_
  rw [map_conditioned_mass,map_conditioned_mass]
  simp only [FiniteProbRecord.probVal,FiniteProbRecord.map,eventMass_map_labels]
  have joined := event_partition source.atoms gate (fun a => event (encode a))
  simp only [QProb.weightedPair,QProb.Equiv]
  change (l * eventMass source.atoms (fun a => gate a && event (encode a)) * r +
      r * eventMass source.atoms (fun a => !gate a && event (encode a)) * l) * source.den =
      eventMass source.atoms (fun a => event (encode a)) * ((l+r)*l*r)
  change l+r = source.den at split
  rw [← joined,← split]
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- An accepted deterministic readout pays its conditional entropy only
on the selected proposals. All finite record atoms, including repeated
labels, are handled through the original probability law. -/
theorem selected_readout_entropy_le [DecidableEq B] (source : FiniteProbRecord A) (gate : Event A)
    (selected : source.EventPositive gate) (encode : A → B) (grid : EntropyGrid B)
    (complete : ∀ b, b ∈ grid.cells) :
    ExactLog.LE (ExactLog.scaleRatio (source.probVal gate)
      ((⟨(source.conditionOn gate selected).map encode⟩ : Distro B).entropy grid (fun atom _ _ => complete atom.1)))
      ((⟨source.map encode⟩ : Distro B).entropy grid (fun atom _ _ => complete atom.1)) := by
  let good : Distro B := ⟨(source.conditionOn gate selected).map encode⟩
  let raw : Distro B := ⟨source.map encode⟩
  let l := eventMass source.atoms gate
  let r := eventMass source.atoms (fun a => !gate a)
  have split := (eventMass_add_complement source.atoms gate).trans source.total_mass
  let supp (law : Distro B) : law.AlmostSurely (fun b => b ∈ grid.cells) := fun atom _ _ => complete atom.1
  by_cases leave : 0 < r
  · let bad : Distro B := ⟨(source.conditionOn (fun a => !gate a) leave).map encode⟩
    let positive : 0 < l+r := Nat.add_pos_left selected _
    let mix := good.mixture bad l r positive
    let u : QProb := ⟨l,l+r,positive⟩
    let v : QProb := ⟨r,l+r,positive⟩
    have conc := (good.entropy_mixture_comparison bad grid (supp good) (supp bad) l r positive selected leave).1
    have drop := ExactLog.le_add_of_nonneg_right (ExactLog.scaleRatio u (good.entropy grid (supp good)))
      (ExactLog.scaleRatio v (bad.entropy grid (supp bad)))
      (ExactLog.scaleRatio_nonnegative v (bad.entropy_nonnegative grid (supp bad)))
    have same := Distro.entropy_sameLaw (mixed_conditioned source gate encode selected leave)
      grid (good.mixture_support bad l r positive _ (supp good) (supp bad)) (supp raw)
    have weight : QProb.Equiv (source.probVal gate) u := by
      change l*(l+r) = l*source.den
      rw [split]
    exact (ExactLog.le_congr (ExactLog.equiv_symm (ExactLog.scaleRatio_weight_congr weight _)) same).mp
      (ExactLog.le_trans drop conc)
  · have full : l = source.den := by
      change l+r = source.den at split
      omega
    have sameLaw : good.SameLaw raw := by
      intro event
      change QProb.Equiv (((source.conditionOn gate selected).map encode).probVal event) ((source.map encode).probVal event)
      rw [map_conditioned_mass]
      have preserved := event_partition source.atoms gate (fun a => event (encode a))
      have null : eventMass source.atoms (fun a => !gate a && event (encode a)) = 0 := by
        have bound := eventMass_mono source.atoms (fun a => !gate a && event (encode a)) (fun a => !gate a)
          (fun a h => (Bool.and_eq_true_iff.mp h).1)
        exact Nat.eq_zero_of_le_zero (Nat.le_trans bound (Nat.eq_zero_of_not_pos leave ▸ Nat.le_refl 0))
      rw [null,Nat.add_zero] at preserved
      simp only [QProb.Equiv,FiniteProbRecord.map,FiniteProbRecord.probVal,eventMass_map_labels]
      change eventMass source.atoms gate = source.den at full
      rw [preserved,full]
    have weight : QProb.Equiv (source.probVal gate) QProb.one := by
      simpa only [QProb.Equiv,QProb.one,FiniteProbRecord.probVal,Nat.mul_one,Nat.one_mul] using full
    have cancel := ExactLog.scaleRatio_weight_congr weight (good.entropy grid (supp good))
    rw [ExactLog.scaleRatio_one] at cancel
    exact ((ExactLog.equiv_iff_le _ _).mp (ExactLog.equiv_trans cancel
      (Distro.entropy_sameLaw sameLaw grid (supp good) (supp raw)))).1


/-- If every selected readout cell has unconditional mass at most `cap`,
its supported conditional probability is at most `cap / m`, where `m`
is the mass of selection. The resulting entropy lower bound on the
unconditional readout is `m * log₂(m / cap)`. It can be negative for a
loose cap and needs no positivity assumption on individual cells. -/
theorem selected_readout_cap_le [DecidableEq B] (source : FiniteProbRecord A) (gate : Event A)
    (selected : source.EventPositive gate) (encode : A → B) (grid : EntropyGrid B)
    (complete : ∀ b, b ∈ grid.cells) (cap : PositiveRatio)
    (bounded : ∀ b ∈ grid.cells, QProb.LE
      (source.probVal (fun a => gate a && singletonEvent b (encode a))) cap.toQProb) :
    let m : PositiveRatio := ⟨eventMass source.atoms gate,source.den,selected,source.den_pos⟩
    ExactLog.LE (ExactLog.scaleRatio m.toQProb (ExactLog.log ((cap.mul m.inv).inv)))
      ((⟨source.map encode⟩ : Distro B).entropy grid (fun atom _ _ => complete atom.1)) := by
  let m : PositiveRatio := ⟨eventMass source.atoms gate,source.den,selected,source.den_pos⟩
  let ν : Distro B := ⟨(source.conditionOn gate selected).map encode⟩
  let conditionalCap := cap.mul m.inv
  let supported : ν.AlmostSurely (fun b => b ∈ grid.cells) := fun atom _ _ => complete atom.1
  have capHere (b : B) (listed : b ∈ grid.cells) : QProb.LE (ν.pmf b) conditionalCap.toQProb := by
    change QProb.LE (((source.conditionOn gate selected).map encode).probVal (singletonEvent b)) _
    rw [map_conditioned_mass]
    let count := eventMass source.atoms (fun a => gate a && singletonEvent b (encode a))
    change count*(cap.den*m.num) ≤ (cap.num*m.den)*m.num
    have order : count*cap.den ≤ cap.num*m.den := bounded b listed
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right m.num order
  let masses := grid.cells.map ν.pmf
  have entropy := entropySum_cap masses conditionalCap (fun mass listed => by
    obtain ⟨b, present, rfl⟩ := List.mem_map.mp listed
    exact capHere b present)
  have unit := ExactLog.scaleRatio_weight_congr (ν.pmf_grid_normalization grid supported)
    (ExactLog.log conditionalCap.inv)
  rw [ExactLog.scaleRatio_one] at unit
  have bound : ExactLog.LE (ExactLog.log conditionalCap.inv) (ν.entropy grid supported) :=
    (ExactLog.le_congr unit (ExactLog.equiv_refl _)).mp (by
      simpa only [Distro.entropy, entropySum, masses, List.map_map, Function.comp_def] using entropy)
  exact ExactLog.le_trans (ExactLog.scaleRatio_mono m.toQProb bound)
    (selected_readout_entropy_le source gate selected encode grid complete)

end Thesis.Probability
