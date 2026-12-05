import Thesis.Causality.Graph

namespace Thesis
namespace Causality
namespace Examples
namespace CurrentKernelFailureExtraction

/-!
# Ordered graph fixtures for the kernel regressions

These builders describe only the observed graph. The original namespace
keeps the same names available to failure extraction and to readout examples
that construct their own graphs and queries.
-/

/-- Directed edges follow the consecutive topological chain.  An optional
last vertex can be made isolated for the ancestral-pruning fixture. -/
def chainSignature (count : Nat) (lastIsolated : Bool := false) : ObservedSignature where
  count := count
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> simp
  value_nodup := by intro _; simp
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun parent child => decide (child.val = parent.val + 1) &&
    !(lastIsolated && decide (child.val + 1 = count))
  directed_earlier := by
    intro parent child edge
    have next : child.val = parent.val + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp edge).1
    omega

/-- Vertices with the same Boolean label form a bidirected clique.
Different labels give separate components; the diagonal is always absent. -/
def partitionGraph (S : ObservedSignature) (label : Fin S.count -> Bool) : ObservedGraph S where
  bidirected := fun left right => decide (left ≠ right) && decide (label left = label right)
  bidirected_symmetric := by
    intro left right edge
    simpa only [ne_comm, eq_comm] using edge
  bidirected_irreflexive := by intro node; simp

end CurrentKernelFailureExtraction
end Examples
end Causality
end Thesis
