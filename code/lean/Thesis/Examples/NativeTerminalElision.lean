import Thesis.CausalTransport.NativeTraceCertificates
import Thesis.CausalTransport.NativeOutcomeGrade
import Thesis.Examples.NativeCertificateCheck

open Thesis Probability Causality ProbabilityCode NativeDemandTyping NativeDemandEncoding

namespace Thesis.Causality.Examples.NativeTerminalElision

/-!
# A zero-outcome factor can be essential inside a weighted expression

The graph has two isolated observed bits. The observational record gives
equal mass to the two assignments with unequal bits, and the reference
sets both bits to true. This record need not fit the graph: the example
uses an empty native demand, as permitted by the term recognizer. It is
a boundary of observational availability, separate from applying a
certificate to a supported query on a compatible causal model.

Expand the joint kernel with the weighted chain rule. Rewrite its weight
to `(P(Y | X) / P(Y)) * P(Y)`, and its factor to
`P(∅ | X, Y) * P(X | Y)`. The weight is a defined zero, so the undefined
factor is skipped. The ratio has zero outcome grade at every node.
Deleting just that ratio makes the weight positive and the result
undefined. Top-level strict-product elision therefore cannot be lifted
unchanged through a weighted parent.
-/

private def signature : ObservedSignature :=
  { Thesis.Causality.Examples.NativeCertificateCheck.DirectedPair.signature with
    directed := fun _ _ => false
    directed_earlier := by intro _ _ impossible; cases impossible }

private def graph : ObservedGraph signature where
  bidirected := fun _ _ => false
  bidirected_symmetric := by intro _ _ impossible; cases impossible
  bidirected_irreflexive := fun _ => rfl

private def projection := graph.cliqueRootProjection
private def profiles : List (NativeTemplateInstance projection) := []
private def demand : Demand profiles := fun _ _ => false
private def x := NodeSet.singleton (S := signature) (⟨0, by decide⟩ : Fin signature.count)
private def y := NodeSet.singleton (S := signature) (⟨1, by decide⟩ : Fin signature.count)
private def e : NodeSet signature := NodeSet.empty

private def observational (outcome condition : NodeSet signature) : TermCode :=
  .kernel ⟨encodeMask signature outcome, encodeMask signature e, encodeMask signature condition⟩

private def primitive (tag : PrimitiveCode) (outcome extra prior : NodeSet signature) : DerivationCode :=
  .primitive tag (Quad.encode ⟨e, outcome, extra, prior⟩)

private def ratioProof : DerivationCode :=
  .trans (primitive .conditioning e y e)
    (.congr .divide (.symm (primitive .rule1 y x e)) (.refl (observational y e)))

private def weightProof : DerivationCode :=
  .trans (primitive .chain e y e)
    (.congr .multiply ratioProof (.refl (observational y e)))

private def formulaProof : DerivationCode :=
  .trans (primitive .weightedChain x y e)
    (.congr .weightedMultiply weightProof (primitive .chain e x y))

private theorem accepted : (formulaProof.check projection.observedGraph).isSome = true := by decide +kernel

private def proof := (formulaProof.check projection.observedGraph).get accepted

private theorem supported : checkDerivation profiles demand proof.derivation = true := by decide +kernel

private def record : FiniteProbRecord signature.Assignment where
  atoms := [(fun node => node.val == 0, 1), (fun node => node.val == 1, 1)]
  den := 2
  den_pos := by decide
  total_mass := rfl

private def fixed : signature.Assignment := fun _ => true

private def elided : ProbabilityTerm signature :=
  .weightedMultiply (.kernel ⟨y, e, e⟩)
    (.multiply (.kernel ⟨e, e, NodeSet.union x y⟩) (.kernel ⟨x, e, y⟩))

private def ratio : ProbabilityTerm signature :=
  .divide (.kernel ⟨y, e, x⟩) (.kernel ⟨y, e, e⟩)

private def intended : ProbabilityTerm signature :=
  .weightedMultiply (.multiply ratio (.kernel ⟨y, e, e⟩))
    (.multiply (.kernel ⟨e, e, NodeSet.union x y⟩) (.kernel ⟨x, e, y⟩))

theorem intended_target : intended = proof.right := by decide +kernel

theorem original_recognized : (NativeTargetRecognition.recognize record.support demand fixed
    (Term.encode profiles proof.right demand)) = true := by decide +kernel

theorem elided_undefined : ProbabilityResult.status (elided.observationalDenote record fixed) = .undefined := by decide +kernel

theorem removed_factor_empty_grade : ∀ node, ratio.outcomeGrade node = 0 := by decide +kernel

theorem original_trace_checked : (RewriteTrace.ofPath (Path.ofDerivation profiles demand proof.derivation supported)).check demand = true := by
  rw [RewriteTrace.ofPath_check]
  exact Path.ofDerivation_checked ..

end Thesis.Causality.Examples.NativeTerminalElision
