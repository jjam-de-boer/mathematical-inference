import Thesis.CausalTransport.ProjectedHiddenDAGModels
import Thesis.Causality.ParitySourceSupport
import Thesis.Probability.FiniteRecordSupport

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Four independent edge sources for two opposite bows

The observed directed arrows are A → B and C → D. The bidirected cycle
has edges AB, BC, CD and DA, in that order. Every latent child mask of
an original model fits in one of these four edges. Grouping by such an
edge preserves the observational law and the risk under the hard setting
of A, including the child's response at its forced parent input.
-/

abbrev signature : ObservedSignature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  value_nodup := by intro _; decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun parent child => decide ((parent = 0 ∧ child = 1) ∨ (parent = 2 ∧ child = 3))
  directed_earlier := by decide +kernel

def graph : ObservedGraph signature where
  bidirected first second := decide ((first.val + 1) % 4 = second.val ∨ (second.val + 1) % 4 = first.val)
  bidirected_symmetric := by
    intro first second edge
    exact decide_eq_true (Or.symm (of_decide_eq_true edge))
  bidirected_irreflexive := by decide +kernel

def endpoints (edge : Fin 4) (vertex : Fin 4) : Bool :=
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
theorem grouped_observationalValue (original : ProjectedHiddenDAGModel graph) (event : Event signature.Assignment) :
    QProb.Equiv ((original.model.toLatentRootSCM.blockGroupedModel (layout original)).observationalValue event)
      (original.model.observationalValue event) := by
  rw [← original.model.toLatentRootSCM_observationalValue event]
  exact original.model.toLatentRootSCM.blockGroupedModel_observationalValue (layout original) event

private def four {V : Fin 4 → Type} (a : V 0) (b : V 1) (c : V 2) (d : V 3) :
    (index : Fin 4) → V index :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => Fin.elim0 i))))

private theorem forall_four {p : Fin 4 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀ index, p index :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => Fin.elim0 i))))

def setAZero : HardIntervention signature := ⟨fun index => if index = 0 then some false else none⟩

/-- The probability of B = 1 when A is forcibly set to zero. -/
def childRisk (model : ProjectedHiddenDAGModel graph) : QProb :=
  model.model.interventionalValue setAZero (fun sample => sample 1)

/-- The four edge sources reconstruct both the observed and forced laws. -/
abbrev grouped (original : ProjectedHiddenDAGModel graph) : ExactModel signature :=
  original.model.toLatentRootSCM.blockGroupedModel (layout original)

theorem grouped_childRisk (original : ProjectedHiddenDAGModel graph) :
    QProb.Equiv ((grouped original).interventionalValue setAZero.value (fun sample => sample 1))
      (childRisk original) := by
  rw [childRisk, ← original.model.toLatentRootSCM_interventionalValue setAZero]
  exact original.model.toLatentRootSCM.blockGroupedModel_interventionalValue (layout original) _ _

abbrev EdgeValue (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :=
  (grouped original).latent.Value edge

private def previous (vertex : Fin 4) : Fin 4 :=
  ⟨(vertex.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

private theorem incident_cases : ∀ (vertex edge : Fin 4),
    endpoints edge vertex = true → edge = previous vertex ∨ edge = vertex := by decide +kernel

/-- Read a node's equation at a supplied parent value and its two incident
edge inputs. At a node without parents the parent value is ignored. -/
def response (original : ProjectedHiddenDAGModel graph) (vertex : Fin 4) (parent : Bool)
    (before : EdgeValue original (previous vertex)) (after : EdgeValue original vertex) : Bool :=
  (grouped original).mechanism vertex (fun _ _ => parent) (fun edge allowed =>
    if same : edge = previous vertex then same.symm ▸ before
    else ((incident_cases vertex edge allowed).resolve_left same).symm ▸ after)

/-- Replacing the mechanism arguments by its relevant parent and edge
inputs keeps the value computed in any world where the node is unforced. -/
private theorem eval_response (original : ProjectedHiddenDAGModel graph)
    (target : (vertex : Fin 4) → Option Bool) (draw : (grouped original).latent.Assignment)
    (vertex : Fin 4) (parent : Bool) (unforced : target vertex = none)
    (parentValues : ∀ p : Fin 4, signature.directed p vertex = true →
      (grouped original).evalUnder target draw p = parent) :
    (grouped original).evalUnder target draw vertex =
      response original vertex parent (draw (previous vertex)) (draw vertex) := by
  change (grouped original).evalNodeUnder target draw vertex = _
  rw [(grouped original).evalNodeUnder_unforced _ _ _ unforced]
  unfold response
  congr 1
  · funext p edge
    exact parentValues p edge
  · funext edge allowed
    split
    · next same => cases same; rfl
    · next different =>
      have same := (incident_cases vertex edge allowed).resolve_left different
      cases same
      rfl

private theorem rootA : ∀ p : Fin 4, signature.directed p 0 = false := by decide +kernel
private theorem rootC : ∀ p : Fin 4, signature.directed p 2 = false := by decide +kernel
private theorem parentB : ∀ p : Fin 4, signature.directed p 1 = true → p = 0 := by decide +kernel
private theorem parentD : ∀ p : Fin 4, signature.directed p 3 = true → p = 2 := by decide +kernel

def outputA (original : ProjectedHiddenDAGModel graph)
    (u : EdgeValue original 0) (r : EdgeValue original 3) : Bool :=
  response original 0 false r u

def outputB (original : ProjectedHiddenDAGModel graph) (a : Bool)
    (u : EdgeValue original 0) (v : EdgeValue original 1) : Bool :=
  response original 1 a u v

def outputC (original : ProjectedHiddenDAGModel graph)
    (w : EdgeValue original 2) (v : EdgeValue original 1) : Bool :=
  response original 2 false v w

def outputD (original : ProjectedHiddenDAGModel graph) (c : Bool)
    (w : EdgeValue original 2) (r : EdgeValue original 3) : Bool :=
  response original 3 c w r

theorem eval_A (original : ProjectedHiddenDAGModel graph) (draw : (grouped original).latent.Assignment) :
    (grouped original).eval draw (0 : Fin 4) = outputA original (draw (0 : Fin 4)) (draw (3 : Fin 4)) := by
  apply eval_response original (FiniteLatentSCM.noIntervention signature) draw 0 false rfl
  intro p edge
  rw [rootA p] at edge
  cases edge

theorem eval_B (original : ProjectedHiddenDAGModel graph) (draw : (grouped original).latent.Assignment) :
    (grouped original).eval draw (1 : Fin 4) =
      outputB original (outputA original (draw (0 : Fin 4)) (draw (3 : Fin 4))) (draw (0 : Fin 4)) (draw (1 : Fin 4)) := by
  apply eval_response original (FiniteLatentSCM.noIntervention signature) draw 1 _ rfl
  intro p edge
  rw [parentB p edge]
  exact eval_A original draw

theorem eval_C (original : ProjectedHiddenDAGModel graph) (draw : (grouped original).latent.Assignment) :
    (grouped original).eval draw (2 : Fin 4) = outputC original (draw (2 : Fin 4)) (draw (1 : Fin 4)) := by
  apply eval_response original (FiniteLatentSCM.noIntervention signature) draw 2 false rfl
  intro p edge
  rw [rootC p] at edge
  cases edge

theorem eval_D (original : ProjectedHiddenDAGModel graph) (draw : (grouped original).latent.Assignment) :
    (grouped original).eval draw (3 : Fin 4) =
      outputD original (outputC original (draw (2 : Fin 4)) (draw (1 : Fin 4))) (draw (2 : Fin 4)) (draw (3 : Fin 4)) := by
  apply eval_response original (FiniteLatentSCM.noIntervention signature) draw 3 _ rfl
  intro p edge
  rw [parentD p edge]
  exact eval_C original draw

theorem eval_setAZero_B (original : ProjectedHiddenDAGModel graph)
    (draw : (grouped original).latent.Assignment) :
    (grouped original).evalUnder setAZero.value draw (1 : Fin 4) =
      outputB original false (draw (0 : Fin 4)) (draw (1 : Fin 4)) := by
  apply eval_response original setAZero.value draw 1 false (by decide +kernel)
  intro p edge
  rw [parentB p edge]
  exact (grouped original).evalUnder_effectiveness setAZero.value draw 0 false rfl

/-- Use the actual positive factor supports, since parity need not hold on
a zero-weight source label. -/
abbrev Supported (original : ProjectedHiddenDAGModel graph) (edge : Fin 4) :=
  {value : EdgeValue original edge // (grouped original).factorSupport edge value = true}

def odd (sample : signature.Assignment) : Bool :=
  Bool.xor (Bool.xor (sample 0) (sample 1)) (Bool.xor (sample 2) (sample 3))

/-- Null odd mass gives equality of the two pair parities on the whole
positive source rectangle. Each tuple there has positive joint mass. -/
theorem supported_pairParity (original : ProjectedHiddenDAGModel graph)
    (zero : (original.model.observationalValue odd).num = 0)
    (u : Supported original 0) (v : Supported original 1)
    (w : Supported original 2) (r : Supported original 3) :
    Bool.xor (outputA original u.val r.val)
      (outputB original (outputA original u.val r.val) u.val v.val) =
    Bool.xor (outputC original w.val v.val)
      (outputD original (outputC original w.val v.val) w.val r.val) := by
  let model := grouped original
  let draw : model.latent.Assignment := four u.val v.val w.val r.val
  have supported : model.prior.support draw = true :=
    (model.prior_support_iff_factorSupport draw).mpr (forall_four u.property v.property w.property r.property)
  have noOdd := (QProb.equiv_num_zero_iff
    (QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq odd))
      (grouped_observationalValue original odd))).mpr zero
  have even : odd (model.eval draw) = false := by
    cases mismatch : odd (model.eval draw)
    · rfl
    · have positive := (model.prior.eventPositive_iff_exists_supported (fun values => odd (model.eval values))).mpr
        ⟨draw, supported, mismatch⟩
      exact False.elim (Nat.ne_of_gt positive noOdd)
  change Bool.xor (Bool.xor (model.eval draw (0 : Fin 4)) (model.eval draw (1 : Fin 4)))
    (Bool.xor (model.eval draw (2 : Fin 4)) (model.eval draw (3 : Fin 4))) = false at even
  have xorEq : ∀ a b : Bool, Bool.xor a b = false → a = b := by decide
  have same := xorEq _ _ even
  rw [eval_A, eval_B, eval_C, eval_D] at same
  exact same

end Thesis.Causality.Examples.OppositeBowPointIdentification
