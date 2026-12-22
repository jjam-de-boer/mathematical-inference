import Thesis.Probability.Distros.SharedSeedFixedRateWitness
import Thesis.Probability.Distros.SharedSeedFixedRateWitnessPrice

/-!
# The cost of the corrected clique protocol

The parity block has a single seed label with nonzero mass. The other
parity labels are explicitly present at zero mass because their cells
are already supplied entirely by the selected proposal. Only the
outside correction labels contribute to the residual entropy sum.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

local instance priceWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n)) (clique : List (Fin n)) (positive : 0 < clique.length)

private abbrev model := cliqueWitness graph clique positive

private theorem center_guard : baselineCenter graph ∈ parityWords graph :=
  List.mem_map_of_mem ((Parity.mem_cells (GraphCode.zeroWord : Word (parityFree graph+1))).mpr (odd_zero _))

private theorem center_not_outside : baselineCenter graph ∉ outsideWords graph := by
  intro o
  have nodup := words_nodup graph
  rw [words_partition] at nodup
  exact (List.nodup_append.mp nodup).2.2 _ (center_guard graph) _ o rfl

private theorem guard_mass (many : 2 ≤ n) (valid : graph.Clique clique)
    (w : Word (dimension graph)) (guard : w ∈ parityWords graph) :
    QProb.Equiv ((model graph clique positive).seed.pmf w)
      (if w = baselineCenter graph then witnessHeavy graph clique positive else QProb.zero) := by
  have fit := cliqueWitness_certified graph clique positive many valid
  by_cases same : w = baselineCenter graph
  · subst w
    simpa only [if_pos rfl] using fit.mass
  · rw [if_neg same]
    obtain ⟨u,seen,rfl⟩ := List.mem_map.mp guard
    have listed : parityWord graph u ∈ words graph := by
      rw [words_partition]
      exact List.mem_append_left _ (List.mem_map_of_mem seen)
    have residual := fit.residual _ listed same
    have cap := witness_parity_cell graph clique positive many valid u
    apply QProb.add_cancel_right (common := cellMass graph)
    exact QProb.equiv_trans (QProb.equiv_symm (QProb.add_congr (QProb.equiv_refl _) cap))
      (QProb.equiv_trans residual (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))))

private theorem guard_distinct : (parityWords graph).Nodup := by
  have full := words_nodup graph
  rw [words_partition] at full
  exact (List.nodup_append.mp full).1

private theorem guard_mass_sum (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.Equiv (QProb.listSum ((parityWords graph).map (model graph clique positive).seed.pmf))
      (witnessHeavy graph clique positive) := by
  let f := (model graph clique positive).seed.pmf
  let heavy := witnessHeavy graph clique positive
  let z := baselineCenter graph
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum,List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr_on_mem (parityWords graph)
    _ (fun x => if x = z then heavy.toSignedRatio else SignedRatio.zero) (fun x seen => ?_))
    (SignedRatio.listSum_list_select (parityWords graph) z (fun _ => heavy.toSignedRatio)
      (guard_distinct graph) (center_guard graph))
  have eq := QProb.toSignedRatio_congr (guard_mass graph clique positive many valid x seen)
  by_cases same : x = baselineCenter graph
  · simpa only [z,Function.comp_apply,if_pos same] using eq
  · simpa only [z,Function.comp_apply,if_neg same,QProb.toSignedRatio_zero] using eq

private theorem guard_entropy_sum (many : 2 ≤ n) (valid : graph.Clique clique) :
    ExactLog.Equiv (ExactLog.listSum ((parityWords graph).map
      (fun w => entropyTerm ((model graph clique positive).seed.pmf w))))
      (entropyTerm (witnessHeavy graph clique positive)) := by
  let f := (model graph clique positive).seed.pmf
  let z := baselineCenter graph
  let heavy := witnessHeavy graph clique positive
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr (parityWords graph) _
    (fun w => if w = z then entropyTerm heavy else ExactLog.zero) (fun w seen => ?_))
    (selected_term_sum (parityWords graph) z (guard_distinct graph) (center_guard graph) (entropyTerm heavy))
  have eq := entropyTerm_congr (guard_mass graph clique positive many valid w seen)
  by_cases same : w = baselineCenter graph
  · simpa only [z,if_pos same] using eq
  · simpa only [z,if_neg same,entropyTerm_zero_num QProb.zero rfl] using eq

private theorem normalized_corrections (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.Equiv (QProb.add (QProb.listSum ((outsideWords graph).map (model graph clique positive).seed.pmf))
      (witnessHeavy graph clique positive)) QProb.one := by
  let seed := (model graph clique positive).seed
  have pmf := seed.pmf_grid_normalization (code graph).grid (model graph clique positive).support
  change QProb.Equiv (QProb.listSum ((words graph).map seed.pmf)) QProb.one at pmf
  rw [words_partition,List.map_append] at pmf
  have split := QProb.equiv_trans (QProb.equiv_symm (QProb.listSum_append _ _)) pmf
  exact QProb.equiv_trans (QProb.add_comm _ _) (QProb.equiv_trans
    (QProb.add_congr (QProb.equiv_symm (guard_mass_sum graph clique positive many valid)) (QProb.equiv_refl _)) split)

private theorem interpreted_corrections (many : 2 ≤ n) (valid : graph.Clique clique) :
    Equiv ((model graph clique positive).cost.interpret*ᶜlnTwo)
      (entropyNatsCell (witnessHeavy graph clique positive)+ᶜ
        listSum ((outsideWords graph).map (fun w => entropyNatsCell ((model graph clique positive).seed.pmf w)))) := by
  let f := fun w => entropyTerm ((model graph clique positive).seed.pmf w)
  let bottom := entropyTerm (witnessHeavy graph clique positive)
  let extra := ExactLog.listSum ((outsideWords graph).map f)
  have split : ExactLog.Equiv (model graph clique positive).cost (ExactLog.add bottom extra) := by
    change ExactLog.Equiv (ExactLog.listSum ((words graph).map f)) _
    rw [words_partition,List.map_append,ExactLog.listSum_append]
    exact ExactLog.add_congr (guard_entropy_sum graph clique positive many valid) (ExactLog.equiv_refl _)
  have lifted := equiv_trans (ExactLog.interpret_congr split) (ExactLog.interpret_add _ _)
  have read := equiv_trans (mul_congr lifted (equiv_refl lnTwo)) (add_mul _ _ lnTwo)
  exact equiv_trans read (add_congr (equiv_refl _) (by
    refine equiv_trans (mul_congr (ExactLog.interpret_listSum _) (equiv_refl lnTwo)) ?_
    simpa only [List.map_map,Function.comp_def,entropyNatsCell,f] using
      listSum_mul (((outsideWords graph).map f).map ExactLog.interpret) lnTwo))

set_option maxHeartbeats 850000 in
/-- The selected component plus its deterministic corrections cost
at most the baseline minus the natural-log price of the transferred
edge mass. The tangent also holds at null correction cells. -/
theorem witness_entropy_by_transfer (many : 2 ≤ n) (valid : graph.Clique clique) :
    ((model graph clique positive).cost.interpret*ᶜlnTwo) ≤ᶜ
      (baselineNats graph-ᶜlogGap graph*ᶜreadMass (witnessTransfer graph clique positive)) := by
  let p := model graph clique positive
  let w := witnessHeavy graph clique positive
  let T := readMass (witnessTransfer graph clique positive)
  let c := cellMass graph
  let G := cellReferencePrice graph
  let ell := logGap graph
  let H := baselineNats graph
  have cert := cliqueWitness_certified graph clique positive many valid
  have capUnit : c.num ≤ c.den := by
    change 2 ≤ 3*(2*anchorCount graph+1)
    omega
  have bounded (x : Word (dimension graph)) : (p.seed.pmf x).num ≤ (p.seed.pmf x).den := by
    have fit := (p.seed.probVal_bounds (singletonEvent x)).2
    change (p.seed.pmf x).num*1 ≤ 1*(p.seed.pmf x).den at fit
    simpa only [Nat.one_mul,Nat.mul_one] using fit
  have residual (x : Word (dimension graph)) (seen : x ∈ outsideWords graph) :
      QProb.Equiv (QProb.add (p.seed.pmf x) (witnessWeightedCell graph clique positive x)) c :=
    cert.residual x (outsideWord_in graph seen) (fun same => center_not_outside graph (same ▸ seen))
  have charges := witness_correction_price (outsideWords graph) w c capUnit (by decide : 0 < 2)
    p.seed.pmf (witnessWeightedCell graph clique positive)
    (fun x _ => bounded x) residual (normalized_corrections graph clique positive many valid)
  have upper := (le_congr (equiv_symm (interpreted_corrections graph clique positive many valid))
    (add_congr (equiv_refl _) (readMass_equiv (witness_outside_transfer graph clique positive many valid)))).mp charges
  have wUnit : w.num ≤ w.den := by
    have unit : QProb.LE w QProb.one := QProb.le_congr
      cert.mass (QProb.equiv_refl _) ((p.seed.probVal_bounds (singletonEvent (baselineCenter graph))).2)
    change w.num*1 ≤ 1*w.den at unit
    simpa only [Nat.one_mul,Nat.mul_one] using unit
  have head := headEntropy_tangent_upper w (anchorWeight graph) wUnit (anchorWeight_unit graph)
    (anchorWeight_pos graph) G
  have Δ : Equiv (readMass w-ᶜreadMass (anchorWeight graph)) T := by
    exact equiv_trans (add_congr (readMass_add (anchorWeight graph) (witnessTransfer graph clique positive))
      (equiv_refl _)) (polynomialIdentity 2 [readMass (anchorWeight graph),T]
      (pv[0]+ₚpv[1]-ₚpv[0]) pv[1] (by decide +kernel))
  have subtract := (le_congr (equiv_refl _) (add_congr (equiv_symm (baselineNats_value graph))
    (neg_congr (mul_congr (equiv_refl (ell+ᶜone)) Δ)))).mp head
  exact le_trans upper ((le_congr (equiv_refl _) (polynomialIdentity 3 [H,ell,T]
    (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚpv[2]+ₚpv[2]) (pv[0]-ₚpv[1]*ₚpv[2]) (by decide +kernel))).mp
      (add_le_add subtract (le_refl T)))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
