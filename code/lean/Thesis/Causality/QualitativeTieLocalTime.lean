import Thesis.Causality.QualitativeTieLocal
import Thesis.Causality.QualitativeTieEncoding

namespace Thesis.Causality.QualitativeTies
open Probability FiniteBinaryEncoding LocalTies

/-!
# Bit cost of component-local realizability

Use a conservative sequential bit model. A lookup may sequentially scan
the explicit parent vector. On words of width `w`, comparison, copy,
index arithmetic and loop bookkeeping cost at most a constant times
`(w+1)^2` by binary digit algorithms. The local solver only compares or
copies these words. Rational arithmetic occurs in the fixed-size component
kernel after normalizing its input to a subset of a constant alphabet.

There is one explicit pass over the ties per component, each with a
constant number of graph lookups. Normalization compares at most eighty
fixed-size judgments against the retained list. The counts here also cover
checking locality and writing a witness as per-vertex rates. They require
no materialization of the urn's ticket list. The kernel cost can be any
total bit-cost function of its fixed alphabet input, so the bound is
independent of the implementation of rational arithmetic on those inputs.
-/

private def filterResults : List α → List (List α)
  | [] => [[]]
  | first :: rest =>
    let suffixes := filterResults rest
    suffixes ++ suffixes.map (first :: ·)

private theorem filter_mem_results (filter : α → Bool) (items : List α) :
    items.filter filter ∈ filterResults items := by
  induction items with
  | nil => exact List.mem_cons_self
  | cons item rest ih =>
    cases accepted : filter item
    · exact List.mem_append_left _ (by simpa [List.filter_cons, accepted] using ih)
    · apply List.mem_append_right
      simpa [List.filter_cons, accepted] using List.mem_map_of_mem (f := (item :: ·)) ih

private def maxCost (cost : α → Nat) : List α → Nat
  | [] => 0
  | first :: rest => max (cost first) (maxCost cost rest)

private theorem cost_le_maxCost (cost : α → Nat) (items : List α) {item : α} (inside : item ∈ items) :
    cost item ≤ maxCost cost items := by
  induction items with
  | nil => cases inside
  | cons first rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

/-- Uniform specialization applies to the actual normalized list, including
the empty list. The maximum over filter outputs is a proof bound and is
not enumerated by the solver. -/
theorem LocalTies.exists_normalized_visit_bound (cost : List Judgment → Nat) :
    ∃ bound, ∀ judgments, cost (normalize judgments) ≤ bound :=
  ⟨maxCost cost (filterResults Judgment.alphabet), fun _ =>
    cost_le_maxCost _ _ (filter_mem_results _ _)⟩

private theorem sum_cost_bound (cost : α → Nat) (items : List α) (ceiling : Nat)
    (bounded : ∀ item ∈ items, cost item ≤ ceiling) : (items.map cost).sum ≤ ceiling * items.length := by
  induction items with
  | nil => simp
  | cons first rest ih =>
    have firstBound := bounded first List.mem_cons_self
    have later := ih (fun item member => bounded item (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private def kernelCost (problem : Instance) (cost : List Judgment → Nat) : Nat :=
  ((List.finRange problem.count).map fun root => cost (normalize (problem.componentJudgments root))).sum

private theorem kernelCost_bound (problem : Instance) (cost : List Judgment → Nat) :
    kernelCost problem cost ≤ maxCost cost (filterResults Judgment.alphabet) * problem.count := by
  unfold kernelCost
  simpa only [List.length_finRange] using (sum_cost_bound
    (fun root => cost (normalize (problem.componentJudgments root))) (List.finRange problem.count)
    (maxCost cost (filterResults Judgment.alphabet))
    (fun _ _ => cost_le_maxCost _ _ (filter_mem_results _ _)))

namespace ExplicitInstance

theorem vertices_le_bits (problem : ExplicitInstance) : problem.count ≤ problem.bitLength := by
  unfold bitLength
  omega

theorem ties_le_bits (problem : ExplicitInstance) : problem.ties.length ≤ problem.bitLength := by
  have scaled := Nat.le_mul_of_pos_right problem.ties.length (show 0 < 3 * nameWidth problem.count + 5 by omega)
  unfold bitLength
  omega

/-- Charge the repeated scans and the bit work for graph names, plus the
component kernel on its actual normalized inputs. The padded factors
also account for empty input and for producing a table of witness rates.
Only the bit-cost model uses this bound, never the decision procedure. -/
def localBitBudget (problem : ExplicitInstance) (cost : List Judgment → Nat) : Nat :=
  200 * (problem.count + 1) * (problem.ties.length + 1) * (problem.count + 1) *
    (nameWidth problem.count + 1) ^ 2 + kernelCost problem.toInstance cost

theorem localBitBudget_polynomial (cost : List Judgment → Nat) :
    ∃ coefficient : Nat, ∀ problem : ExplicitInstance,
      problem.localBitBudget cost ≤ coefficient * (problem.encode.length + 2) ^ 5 := by
  let maximum := maxCost cost (filterResults Judgment.alphabet)
  refine ⟨200 + maximum, fun problem => ?_⟩
  rw [encode_length]
  let b := problem.bitLength + 2
  have n := problem.vertices_le_bits
  have t := problem.ties_le_bits
  have w := Nat.log2_le_self problem.count
  have hn : problem.count + 1 ≤ b := by dsimp [b]; omega
  have ht : problem.ties.length + 1 ≤ b := by dsimp [b]; omega
  have hw : nameWidth problem.count + 1 ≤ b := by unfold nameWidth; dsimp [b]; omega
  have hloop : 200 * (problem.count + 1) * (problem.ties.length + 1) * (problem.count + 1) *
      (nameWidth problem.count + 1) ^ 2 ≤ 200 * b ^ 5 := by
    calc
      _ ≤ 200 * b * b * b * b ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ht) hn) (Nat.mul_le_mul hw hw)
      _ = _ := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hkernel : kernelCost problem.toInstance cost ≤ maximum * b ^ 5 := by
    apply Nat.le_trans (kernelCost_bound _ _)
    apply Nat.mul_le_mul_left
    have hb : b ≤ b ^ 5 := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 5 by decide))
    exact Nat.le_trans (Nat.le_trans n (by dsimp [b]; omega)) hb
  unfold localBitBudget
  rw [Nat.add_mul]
  exact Nat.add_le_add hloop hkernel

end ExplicitInstance

end Thesis.Causality.QualitativeTies
