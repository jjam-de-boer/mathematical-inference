import Thesis.Probability.FiniteRecord
import Thesis.Probability.RationalSquareObstruction
import Thesis.Probability.SignedRatioFiniteSum
import Thesis.Probability.SignedRatioAlgebra
import Thesis.Probability.FiniteSignedProduct
import Thesis.Probability.FiniteProductExtensional
import Thesis.Probability.FiniteProductSupportLaw
import Thesis.Probability.FiniteRecordAlmostSure
import Thesis.Probability.FiniteRecordSupport
import Thesis.CausalTransport.CliqueRootNative
import Thesis.CausalTransport.ProjectedHiddenDAGModels

namespace Thesis.Causality.Examples.FourCycleRationalFit

open Probability FiniteProbRecord

/-!
# Exact rational incompatibility on the bidirected four-cycle

An even-parity rational law on four observed bits admits a finite
algebraic realization on the cycle. No rational hidden-DAG model of
this projection has that law, even with arbitrary hidden alphabets and
topology. Grouping by edges preserves the observed law. Independence
then forces parity on the entire product of positive source supports.
Two adjacent outputs share a single source bit, and their three signed
means would force that source's rational mean to have square one half.

The algebraic calculation uses pairs of integer coefficients with the
relation `√2 * √2 = 2`. It checks the separating example without
adding algebraic weights to the probability model.
-/

abbrev signature : ObservedSignature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  value_nodup := by intro _; decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by intro _ _ impossible; cases impossible

def graph : ObservedGraph signature where
  bidirected first second := decide ((first.val + 1) % 4 = second.val ∨ (second.val + 1) % 4 = first.val)
  bidirected_symmetric := by
    intro first second edge
    exact decide_eq_true (Or.symm (of_decide_eq_true edge))
  bidirected_irreflexive := by decide +kernel

def endpoints (edge : Fin 4) (vertex : Fin signature.count) : Bool :=
  decide (vertex.val = edge.val ∨ vertex.val = (edge.val + 1) % 4)

private def covered (mask : NodeSet signature) (edge : Fin 4) :=
  NodeSet.subsetBool mask (endpoints edge)

private theorem all_cliques_covered :
    graph.cliqueMasks.all (fun mask => (List.finRange 4).any (covered mask)) = true := by decide +kernel

private def edgeFor (mask : NodeSet signature) : Fin 4 :=
  ((List.finRange 4).find? (covered mask)).getD 0

private theorem edgeFor_covers {mask : NodeSet signature} (clique : graph.IsClique mask) :
    NodeSet.Subset mask (endpoints (edgeFor mask)) := by
  have listed := (graph.mem_cliqueMasks_iff mask).mpr clique
  have h := List.all_eq_true.mp all_cliques_covered mask listed
  cases found : (List.finRange 4).find? (covered mask) with
  | none =>
    obtain ⟨edge, member, yes⟩ := List.any_eq_true.mp h
    exact False.elim (List.find?_eq_none.mp found edge member yes)
  | some edge =>
    have yes := List.find?_some found
    unfold edgeFor
    rw [found]
    exact (NodeSet.subsetBool_eq_true_iff ..).mp yes

private def originalProjection (original : ProjectedHiddenDAGModel graph) (first second : Fin signature.count) :
    original.model.toLatentRootSCM.latent.projectedBidirected first second = graph.bidirected first second :=
  (original.model.toLatentRootSCM_projectedGraph first second).trans (original.projected first second)

def layout (original : ProjectedHiddenDAGModel graph) : LatentRootLayout original.model.toLatentRootSCM.latent where
  count := 4
  owner root := edgeFor (original.model.toLatentRootSCM.latent.incident root)
  incident := endpoints
  covers root vertex present :=
    edgeFor_covers (original.model.toLatentRootSCM.rootChildMask_isClique graph (originalProjection original) root)
      vertex present

/-- Every original hidden DAG of the declared projection has an actual
four-block rational model with the same full observational law. -/
theorem edge_grouping_preserves (original : ProjectedHiddenDAGModel graph) (event : Event signature.Assignment) :
    QProb.Equiv ((original.model.toLatentRootSCM.blockGroupedModel (layout original)).observationalValue event)
      (original.model.observationalValue event) := by
  rw [← original.model.toLatentRootSCM_observationalValue event]
  exact original.model.toLatentRootSCM.blockGroupedModel_observationalValue (layout original) event

private theorem isolateFirst (a b c d : Bool)
    (even : Bool.xor (Bool.xor a b) (Bool.xor c d) = false) :
    a = Bool.xor d (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases even

private theorem isolateSecond (a b c d e : Bool)
    (even : Bool.xor (Bool.xor a b) (Bool.xor c d) = false)
    (first : a = Bool.xor d e) : b = Bool.xor c e := by
  subst a
  cases b <;> cases c <;> cases d <;> cases e <;> first | rfl | cases even

/-- Two adjacent outputs factor through the same shared bit on the
positive-support rectangle. The source alphabets need not be binary. -/
private theorem adjacent_factorization {A B C D : Type}
    (sA : Event A) (sB : Event B) (sC : Event C) (sD : Event D) (b₀ : B) (c₀ : C) (d₀ : D)
    (atB : sB b₀ = true) (atC : sC c₀ = true) (atD : sD d₀ = true)
    (f₀ : D → A → Bool) (f₁ : A → B → Bool) (f₂ : B → C → Bool) (f₃ : C → D → Bool)
    (even : ∀ a b c d, sA a = true → sB b = true → sC c = true → sD d = true →
      Bool.xor (Bool.xor (f₀ d a) (f₁ a b)) (Bool.xor (f₂ b c) (f₃ c d)) = false) :
    ∃ shared : A → Bool, ∃ left : D → Bool, ∃ right : B → Bool,
      (∀ a d, sA a = true → sD d = true → f₀ d a = Bool.xor (left d) (shared a)) ∧
      ∀ a b, sA a = true → sB b = true → f₁ a b = Bool.xor (right b) (shared a) := by
  let shared := fun a => Bool.xor (f₁ a b₀) (f₂ b₀ c₀)
  let left := f₃ c₀
  let right := fun b => f₂ b c₀
  have localLeft (a : A) (d : D) (ha : sA a = true) (hd : sD d = true) :
      f₀ d a = Bool.xor (left d) (shared a) :=
    isolateFirst _ _ _ _ (even a b₀ c₀ d ha atB atC hd)
  exact ⟨shared, left, right, localLeft,
    fun a b ha hb => isolateSecond _ _ _ _ _ (even a b c₀ d₀ ha hb atC atD) (localLeft a d₀ ha atD)⟩

private def halfSigned : SignedRatio := ⟨1, 2, by decide⟩

private theorem halfProductMass (x y : SignedRatio)
    (same : SignedRatio.Equiv (SignedRatio.mul x y) halfSigned) :
    2 * (x.num.natAbs * y.num.natAbs) = x.den * y.den := by
  have absolute := congrArg Int.natAbs same
  have oneAbs : (1 : Int).natAbs = 1 := rfl
  simpa only [SignedRatio.mul, halfSigned, Int.natAbs_mul, Int.natAbs_natCast, oneAbs,
    Nat.mul_one, Nat.mul_comm] using absolute

/-- The two individual signed means and their joint signed mean cannot
all be one half when they come from three independent rational bits
with a common shared factor. -/
theorem half_moments_inconsistent (shared left right : SignedRatio)
    (leftHalf : SignedRatio.Equiv (SignedRatio.mul shared left) halfSigned)
    (rightHalf : SignedRatio.Equiv (SignedRatio.mul shared right) halfSigned)
    (jointHalf : SignedRatio.Equiv (SignedRatio.mul left right) halfSigned) : False := by
  have l := halfProductMass _ _ leftHalf
  have r := halfProductMass _ _ rightHalf
  have joint := halfProductMass _ _ jointHalf
  have cleared : (2 * (shared.num.natAbs * shared.num.natAbs)) * (left.den * right.den) =
      (shared.den * shared.den) * (left.den * right.den) := by
    calc
      _ = (2 * (shared.num.natAbs * shared.num.natAbs)) * (2 * (left.num.natAbs * right.num.natAbs)) := by
        rw [joint]
      _ = (2 * (shared.num.natAbs * left.num.natAbs)) * (2 * (shared.num.natAbs * right.num.natAbs)) := by
        ac_rfl
      _ = _ := by rw [l, r]; ac_rfl
  exact RationalSquareObstruction.twice_square_ne_square shared.num.natAbs shared.den shared.den_pos
    (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos left.den_pos right.den_pos) cleared)

private def bits (a b c d : Bool) : Fin 4 → Bool := fun i => [a,b,c,d].get i

def observed : FiniteProbRecord (Fin 4 → Bool) where
  atoms := [
    (bits false false false false, 17),
    (bits true true false false, 3), (bits false true true false, 3),
    (bits false false true true, 3), (bits true false false true, 3),
    (bits true false true false, 1), (bits false true false true, 1),
    (bits true true true true, 1)]
  den := 32
  den_pos := by decide
  total_mass := rfl

private def odd (s : signature.Assignment) : Bool :=
  Bool.xor (Bool.xor (s 0) (s 1)) (Bool.xor (s 2) (s 3))

theorem oddMass : (observed.probVal odd).num = 0 := by decide +kernel

theorem firstMoment : QProb.Equiv (observed.probVal (fun s => !s 0)) ⟨3, 4, by decide⟩ := by decide +kernel
theorem secondMoment : QProb.Equiv (observed.probVal (fun s => !s 1)) ⟨3, 4, by decide⟩ := by decide +kernel
theorem jointMoment : QProb.Equiv (observed.probVal (fun s => s 0 == s 1)) ⟨3, 4, by decide⟩ := by decide +kernel

private def grouped (original : ProjectedHiddenDAGModel graph) : ExactModel signature :=
  original.model.toLatentRootSCM.blockGroupedModel (layout original)

private abbrev EdgeValue (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :=
  (grouped original).latent.Value edge

private def previous (vertex : Fin 4) : Fin 4 :=
  ⟨(vertex.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

private theorem incident_cases : ∀ (vertex edge : Fin 4),
    endpoints edge vertex = true → edge = previous vertex ∨ edge = vertex := by decide +kernel

/-- In the grouped model a vertex's equation reads its two incident edges.
The observational signature has no directed parents. -/
private def output (original : ProjectedHiddenDAGModel graph) (vertex : Fin 4)
    (before : EdgeValue original (previous vertex)) (after : EdgeValue original vertex) : Bool :=
  (grouped original).mechanism vertex (fun _ edge => nomatch edge) (fun edge allowed =>
    if same : edge = previous vertex then same.symm ▸ before
    else ((incident_cases vertex edge allowed).resolve_left same).symm ▸ after)

private theorem eval_output (original : ProjectedHiddenDAGModel graph) (vertex : Fin 4)
    (draw : (grouped original).latent.Assignment) :
    (grouped original).eval draw vertex = output original vertex (draw (previous vertex)) (draw vertex) := by
  change (grouped original).evalNodeUnder (FiniteLatentSCM.noIntervention signature) draw vertex = _
  rw [FiniteLatentSCM.evalNodeUnder]
  unfold FiniteLatentSCM.equationUnder FiniteLatentSCM.noIntervention output
  dsimp only
  congr 1
  · funext parent edge
    cases edge
  · funext edge allowed
    split
    · next same => cases same; rfl
    · next different =>
      have same := (incident_cases vertex edge allowed).resolve_left different
      cases same
      rfl

private def four {V : Fin 4 → Type} (a : V 0) (b : V 1) (c : V 2) (d : V 3) :
    (index : Fin 4) → V index :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => Fin.elim0 i))))

private theorem forall_four {p : Fin 4 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀ index, p index :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => Fin.elim0 i))))

private theorem support_full {A : Type} [DecidableEq A] (record : FiniteProbRecord A) :
    QProb.Equiv (record.probVal record.support) QProb.one := by
  have zero : eventMass record.atoms (fun a => !record.support a) = 0 := by
    cases Nat.eq_zero_or_pos (eventMass record.atoms (fun a => !record.support a)) with
    | inl zero => exact zero
    | inr positive =>
      obtain ⟨a, supported, rejected⟩ :=
        (record.eventPositive_iff_exists_supported _).mp positive
      rw [supported] at rejected
      cases rejected
  have partition := eventMass_add_complement record.atoms record.support
  rw [zero, Nat.add_zero, record.total_mass] at partition
  simpa only [QProb.Equiv, probVal, QProb.one, Nat.mul_one, Nat.one_mul] using partition

private def sourceSupports (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :
    Event (EdgeValue original edge) :=
  @FiniteProbRecord.support _ ((grouped original).latent.valueDecidableEq edge) ((grouped original).factor edge)

private def supportedDraw (original : ProjectedHiddenDAGModel graph) :
    Event (grouped original).latent.Assignment :=
  FiniteProduct.rectangularEvent 4 (EdgeValue original) (sourceSupports original)

private theorem supportedDraw_full (original : ProjectedHiddenDAGModel graph) :
    QProb.Equiv ((grouped original).prior.probVal (supportedDraw original)) QProb.one := by
  refine QProb.equiv_trans ((grouped original).product_law (sourceSupports original)) ?_
  have coordinate (edge : Fin 4) :
      (((grouped original).factor edge).probVal (sourceSupports original edge)).num =
      (((grouped original).factor edge).probVal (sourceSupports original edge)).den := by
    have same := @support_full _ ((grouped original).latent.valueDecidableEq edge) ((grouped original).factor edge)
    simpa only [QProb.Equiv, QProb.one, Nat.mul_one, Nat.one_mul] using same
  change QProb.Equiv (FiniteProduct.qProduct 4
    (fun edge => ((grouped original).factor edge).probVal (sourceSupports original edge))) QProb.one
  simp only [FiniteProduct.qProduct, QProb.Equiv, QProb.mul, QProb.one, Nat.mul_one, Nat.one_mul, coordinate]

/-- Every tuple of positive source labels has positive joint mass.
Thus an unsupported odd-parity event is false at each such tuple, even
when the finite records list zero-weight atoms or repeated labels. -/
private theorem pointwise_parity (original : ProjectedHiddenDAGModel graph)
    (zero : (((grouped original).prior).probVal (fun draw => odd ((grouped original).eval draw))).num = 0)
    (draw : (grouped original).latent.Assignment) (supported : supportedDraw original draw = true) :
    odd ((grouped original).eval draw) = false := by
  have allSupported := (FiniteProduct.rectangularEvent_eq_true_iff ..).mp supported
  let decEq := (grouped original).latent.valueDecidableEq
  have joint := (grouped original).product_law (fun edge value => @decide (value = draw edge) (decEq edge _ _))
  unfold LatentExtension.rectangularEvent at joint
  rw [FiniteProduct.rectangularEvent_assignment_singleton decEq draw] at joint
  have pos : 0 < (FiniteProduct.qProduct 4 (fun edge =>
      ((grouped original).factor edge).probVal (fun value => @decide (value = draw edge) (decEq edge _ _)))).num :=
    (FiniteProduct.qProduct_num_pos_iff 4 _).mpr (fun edge => of_decide_eq_true (allSupported edge))
  have atDraw := (QProb.equiv_num_pos_iff joint).mpr pos
  cases oddAt : odd ((grouped original).eval draw) with
  | false => rfl
  | true =>
    have positive : (grouped original).prior.EventPositive (fun draw => odd ((grouped original).eval draw)) :=
      ((grouped original).prior.eventPositive_iff_exists_supported _).mpr
        ⟨draw, decide_eq_true atDraw, oddAt⟩
    exact False.elim ((Nat.ne_of_gt positive) zero)

private def mean {A : Type} (record : FiniteProbRecord A) (integrand : A → Int) : SignedRatio :=
  ⟨record.signedMass integrand, record.den, record.den_pos⟩

private theorem character_half {A : Type} (record : FiniteProbRecord A) (event : Event A)
    (threeQuarters : QProb.Equiv (record.probVal (fun a => !event a)) ⟨3, 4, by decide⟩) :
    SignedRatio.Equiv (mean record (fun a => characterSign (event a))) halfSigned := by
  have split := eventMass_add_complement record.atoms event
  rw [record.total_mass] at split
  change eventMass record.atoms (fun a => !event a) * 4 = 3 * record.den at threeQuarters
  simp only [mean, SignedRatio.Equiv, halfSigned, signedMass_character]
  omega

private theorem character_xor (a b : Bool) :
    characterSign (Bool.xor a b) = characterSign a * characterSign b := by
  cases a <;> cases b <;> rfl

private theorem xor_cancels (a b common : Bool) :
    Bool.xor (Bool.xor a common) (Bool.xor b common) = Bool.xor a b := by
  cases a <;> cases b <;> cases common <;> rfl

private theorem mean_one {A : Type} (record : FiniteProbRecord A) :
    SignedRatio.Equiv (mean record (fun _ => 1)) SignedRatio.one := by
  simp only [mean, SignedRatio.Equiv, SignedRatio.one, signedMass_const, Int.natCast_one, Int.mul_one, Int.one_mul]

/-- Multiply signed means against the actual independent prior. The
coordinate order agrees with the finite product's denominator. -/
private theorem fourMean (original : ProjectedHiddenDAGModel graph)
    (a : EdgeValue original 0 → Int) (b : EdgeValue original 1 → Int)
    (c : EdgeValue original 2 → Int) (d : EdgeValue original 3 → Int) :
    SignedRatio.Equiv
      (mean (grouped original).prior (fun draw => d (draw (3 : Fin 4)) * (c (draw (2 : Fin 4)) * (b (draw (1 : Fin 4)) * (a (draw (0 : Fin 4)) * 1)))))
      (SignedRatio.mul (mean ((grouped original).factor (3 : Fin 4)) d)
        (SignedRatio.mul (mean ((grouped original).factor (2 : Fin 4)) c)
          (SignedRatio.mul (mean ((grouped original).factor (1 : Fin 4)) b)
            (SignedRatio.mul (mean ((grouped original).factor (0 : Fin 4)) a) SignedRatio.one)))) := by
  let factors := (grouped original).factor
  let functions := four (V := fun edge => EdgeValue original edge → Int) a b c d
  have mass := FiniteProduct.record_signedMass_rectangular 4 (EdgeValue original) factors functions
  change SignedRatio.Equiv
    (mean (FiniteProduct.record 4 (EdgeValue original) factors)
      (fun draw => FiniteProduct.iProduct 4 (fun edge => functions edge (draw edge)))) _
  unfold SignedRatio.Equiv mean
  rw [mass]
  rfl

/-- Exact rational incompatibility with the graph, quantified over all
finite hidden topologies, mechanisms, alphabets and rational priors. -/
theorem no_rational_fit (original : ProjectedHiddenDAGModel graph)
    (fits : ∀ event, QProb.Equiv (original.model.observationalValue event) (observed.probVal event)) :
    False := by
  let model := grouped original
  have fit (event : Event signature.Assignment) :
      QProb.Equiv (model.prior.probVal (fun draw => event (model.eval draw))) (observed.probVal event) :=
    QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq event))
      (QProb.equiv_trans (edge_grouping_preserves original event) (fits event))
  have oddZero := (QProb.equiv_num_zero_iff (fit odd)).mpr oddMass
  -- The factorization only needs one baseline tuple, obtained from the
  -- probability-one support rectangle. No zero-weight edge label is used.
  have full := supportedDraw_full original
  have positive : model.prior.EventPositive (supportedDraw original) :=
    (QProb.equiv_num_pos_iff full).mpr (by decide)
  obtain ⟨atom, _, _, atBase⟩ := (eventMass_pos_iff_exists_atom ..).mp positive
  let base := atom.1
  have baseEdges := (FiniteProduct.rectangularEvent_eq_true_iff ..).mp atBase
  have even (a : EdgeValue original 0) (b : EdgeValue original 1)
      (c : EdgeValue original 2) (d : EdgeValue original 3)
      (ha : sourceSupports original 0 a = true) (hb : sourceSupports original 1 b = true)
      (hc : sourceSupports original 2 c = true) (hd : sourceSupports original 3 d = true) :
      Bool.xor (Bool.xor (output original 0 d a) (output original 1 a b))
        (Bool.xor (output original 2 b c) (output original 3 c d)) = false := by
    let draw := four a b c d
    have supported : supportedDraw original draw = true :=
      (FiniteProduct.rectangularEvent_eq_true_iff ..).mpr (forall_four ha hb hc hd)
    have parity := pointwise_parity original oddZero draw supported
    simpa only [odd, eval_output] using parity
  obtain ⟨shared, left, right, leftForm, rightForm⟩ := adjacent_factorization
    (sourceSupports original 0) (sourceSupports original 1)
    (sourceSupports original 2) (sourceSupports original 3) (base (1 : Fin 4)) (base (2 : Fin 4)) (base (3 : Fin 4))
    (baseEdges 1) (baseEdges 2) (baseEdges 3)
    (output original 0) (output original 1) (output original 2) (output original 3) even
  let sharedSign := fun value => characterSign (shared value)
  let leftSign := fun value => characterSign (left value)
  let rightSign := fun value => characterSign (right value)
  let sharedMean := mean (model.factor (0 : Fin 4)) sharedSign
  let leftMean := mean (model.factor (3 : Fin 4)) leftSign
  let rightMean := mean (model.factor (1 : Fin 4)) rightSign
  have output₀ (draw : model.latent.Assignment) (supported : supportedDraw original draw = true) :
      model.eval draw (0 : Fin 4) = Bool.xor (left (draw (3 : Fin 4))) (shared (draw (0 : Fin 4))) := by
    have edges := (FiniteProduct.rectangularEvent_eq_true_iff ..).mp supported
    exact (eval_output original 0 draw).trans (leftForm (draw (0 : Fin 4)) (draw (3 : Fin 4)) (edges 0) (edges 3))
  have output₁ (draw : model.latent.Assignment) (supported : supportedDraw original draw = true) :
      model.eval draw (1 : Fin 4) = Bool.xor (right (draw (1 : Fin 4))) (shared (draw (0 : Fin 4))) := by
    have edges := (FiniteProduct.rectangularEvent_eq_true_iff ..).mp supported
    exact (eval_output original 1 draw).trans (rightForm (draw (0 : Fin 4)) (draw (1 : Fin 4)) (edges 0) (edges 1))
  -- Agreement on the full support rectangle suffices for the three
  -- observed moments. The observable equality event cancels the shared bit.
  have moment (event : Event signature.Assignment) (test : Event model.latent.Assignment)
      (data : QProb.Equiv (observed.probVal (fun sample => !event sample)) ⟨3, 4, by decide⟩)
      (agrees : ∀ draw, supportedDraw original draw = true → event (model.eval draw) = test draw) :
      SignedRatio.Equiv (mean model.prior (fun draw => characterSign (test draw))) halfSigned := by
    apply character_half
    exact QProb.equiv_trans (QProb.equiv_symm
      (model.prior.probVal_congr_on_probability_one (supportedDraw original) _ _ full
        (fun draw supported => congrArg (fun bit => !bit) (agrees draw supported))))
      (QProb.equiv_trans (fit (fun sample => !event sample)) data)
  have leftHalf := moment (fun sample => sample 0)
    (fun draw => Bool.xor (left (draw (3 : Fin 4))) (shared (draw (0 : Fin 4)))) firstMoment output₀
  have rightHalf := moment (fun sample => sample 1)
    (fun draw => Bool.xor (right (draw (1 : Fin 4))) (shared (draw (0 : Fin 4)))) secondMoment output₁
  have jointData : QProb.Equiv (observed.probVal (fun sample => !Bool.xor (sample 0) (sample 1)))
      ⟨3, 4, by decide⟩ := by
    refine QProb.equiv_trans (observed.probVal_congr _ _ (fun sample => ?_)) jointMoment
    cases sample 0 <;> cases sample 1 <;> rfl
  have jointHalf := moment (fun sample => Bool.xor (sample 0) (sample 1))
    (fun draw => Bool.xor (left (draw (3 : Fin 4))) (right (draw (1 : Fin 4)))) jointData
    (fun draw supported => by
      change Bool.xor (model.eval draw 0) (model.eval draw 1) = _
      rw [output₀ draw supported, output₁ draw supported, xor_cancels])
  have sameLeft := fourMean original sharedSign (fun _ => 1) (fun _ => 1) leftSign
  have sameRight := fourMean original sharedSign rightSign (fun _ => 1) (fun _ => 1)
  have sameJoint := fourMean original (fun _ => 1) rightSign (fun _ => 1) leftSign
  simp only [character_xor] at leftHalf rightHalf jointHalf
  simp only [Int.one_mul, Int.mul_one] at sameLeft sameRight sameJoint
  have withoutSource {value neutral : SignedRatio} (same : SignedRatio.Equiv neutral SignedRatio.one) :
      SignedRatio.Equiv (SignedRatio.mul neutral value) value :=
    SignedRatio.equiv_trans (SignedRatio.mul_congr same (SignedRatio.equiv_refl value)) (SignedRatio.one_mul value)
  have source₁ := mean_one (model.factor (1 : Fin 4))
  have source₂ := mean_one (model.factor (2 : Fin 4))
  have source₃ := mean_one (model.factor (3 : Fin 4))
  have simplifyLeft := SignedRatio.mul_congr (SignedRatio.equiv_refl leftMean)
    (SignedRatio.equiv_trans (withoutSource source₂)
      (SignedRatio.equiv_trans (withoutSource source₁) (SignedRatio.mul_one sharedMean)))
  have simplifyRight := SignedRatio.equiv_trans (withoutSource source₃)
    (SignedRatio.equiv_trans (withoutSource source₂)
      (SignedRatio.mul_congr (SignedRatio.equiv_refl rightMean) (SignedRatio.mul_one sharedMean)))
  have simplifyJoint := SignedRatio.mul_congr (SignedRatio.equiv_refl leftMean)
    (SignedRatio.equiv_trans (withoutSource source₂)
      (SignedRatio.equiv_trans
        (SignedRatio.mul_congr (SignedRatio.equiv_refl rightMean) (withoutSource (mean_one (model.factor (0 : Fin 4)))))
        (SignedRatio.mul_one rightMean)))
  have transfer {originalMoment product withUnits : SignedRatio}
      (integrated : SignedRatio.Equiv originalMoment withUnits)
      (simplified : SignedRatio.Equiv withUnits product)
      (known : SignedRatio.Equiv originalMoment halfSigned) : SignedRatio.Equiv product halfSigned :=
    SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.equiv_trans integrated simplified)) known
  exact half_moments_inconsistent sharedMean leftMean rightMean
    (SignedRatio.equiv_trans (SignedRatio.mul_comm ..) (transfer sameLeft simplifyLeft leftHalf))
    (SignedRatio.equiv_trans (SignedRatio.mul_comm ..) (transfer sameRight simplifyRight rightHalf))
    (transfer sameJoint simplifyJoint jointHalf)

private def emit (edgeBits : Fin 4 → Bool) (vertex : Fin 4) : Bool :=
  Bool.xor (edgeBits (previous vertex)) (edgeBits vertex)

private def matchBits (first second : Fin 4 → Bool) : Bool :=
  finAll 4 (fun vertex => first vertex == second vertex)

-- A pair represents the numerator coefficients of 1 and sqrt(2).
-- Every edge has denominator 4. Multiplying the four edge numerators
-- and adding by observed atom leaves denominator 256.
private def quadraticMul (first second : Int × Int) : Int × Int :=
  (first.1 * second.1 + 2 * first.2 * second.2,
    first.1 * second.2 + first.2 * second.1)

private def edgeNumerator (bit : Bool) : Int × Int := (2, if bit then -1 else 1)

private def weightedImage (target : Fin 4 → Bool) : Int × Int :=
  signature.assignmentEnumeration.foldl (fun running edgeBits =>
    if matchBits (emit edgeBits) target then
      let contribution := (List.finRange 4).foldl
        (fun product vertex => quadraticMul product (edgeNumerator (edgeBits vertex))) (1, 0)
      (running.1 + contribution.1, running.2 + contribution.2)
    else running) (0, 0)

/-- Independent edge weights `(2 ± √2)/4` give precisely the observed
law. Every observed singleton numerator has zero quadratic coefficient
and equals its rational numerator scaled from denominator 32 to 256. -/
theorem algebraic_image_exact (target : signature.Assignment) : weightedImage target =
    (8 * ((observed.probVal (matchBits target)).num : Int), 0) := by
  have checked : signature.assignmentEnumeration.all (fun value => decide
      (weightedImage value = (8 * ((observed.probVal (matchBits value)).num : Int), 0))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked target (signature.assignmentEnumeration_complete target))


end Thesis.Causality.Examples.FourCycleRationalFit
