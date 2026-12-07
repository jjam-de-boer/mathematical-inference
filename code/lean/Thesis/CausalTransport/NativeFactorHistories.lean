import Thesis.CausalTransport.NativeKernelProductRuns

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Compress factor histories at literal boundaries

Each live factor remembers its literal origin and a checked trace from
that origin. Permutations move the entire history. A chain consumes only
literal factors, so their accumulated local traces can be emitted just
before the chain. Other factors do not affect those traces: strict
multiplication routes the same demand to each factor.

A local trace spends only occurrences from its factor's lifetime. This
provides the decreasing argument for a finite kernel summary table.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

structure FactorHistory (demand : Demand profiles) where
  origin : Kernel S
  current : Term profiles
  trace : RewriteTrace profiles (.kernel demand origin) current
  checked : trace.check demand = true

namespace FactorHistory

def start (current : Kernel S)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    FactorHistory demand :=
  ⟨current, .kernel demand current, .nil _, Bool.and_eq_true_iff.mpr
    ⟨Term.checkAnnotations_encode profiles (.kernel current) demand, supported⟩⟩

private def follow (history : FactorHistory demand) (occurrence : RewriteOccurrence profiles)
    (source : history.current = occurrence.left) : FactorHistory demand :=
  ⟨history.origin, occurrence.right, (history.trace.reindex rfl source).append (.single occurrence),
    ((history.trace.reindex rfl source).check_append _ demand).trans
      ((history.trace.check_reindex rfl source demand).trans history.checked)⟩

private theorem length_follow (history : FactorHistory demand) (occurrence : RewriteOccurrence profiles)
    (source : history.current = occurrence.left) :
    (history.follow occurrence source).trace.length = history.trace.length + 1 := by
  simp only [follow, RewriteTrace.length_append, RewriteTrace.length_reindex]
  rfl

/-- This predicate supplies shorter local traces to an abstract summary
relation. It is instantiated by strong induction on the original trace. -/
def Covers (demand : Demand profiles) (relation : Kernel S → Kernel S → Prop) (budget : Nat) : Prop :=
  ∀ (a b : Kernel S) (trace : RewriteTrace profiles (.kernel demand a) (.kernel demand b)),
    trace.check demand = true → trace.length ≤ budget → relation a b

private theorem close (history : FactorHistory demand) (last : Kernel S)
    {relation : Kernel S → Kernel S → Prop} {budget : Nat}
    (isLiteral : history.current = .kernel demand last) (bounded : history.trace.length ≤ budget)
    (covers : Covers demand relation budget) : relation history.origin last :=
  covers _ _ (history.trace.reindex rfl isLiteral)
    ((history.trace.check_reindex rfl isLiteral demand).trans history.checked)
    ((history.trace.length_reindex rfl isLiteral).symm ▸ bounded)

/-- Lift permutations by position. In particular, equal terms never
require comparing or recovering the proofs stored in their histories. -/
private theorem liftPermutation {first last : List (Term profiles)} (order : first.Perm last)
    (histories : List (FactorHistory demand)) (matched : histories.map current = first) :
    ∃ reordered, histories.Perm reordered ∧ reordered.map current = last := by
  induction order generalizing histories with
  | nil => exact ⟨histories, .refl _, matched⟩
  | cons term _ ih =>
    obtain ⟨head, tail, rfl, headEq, tailEq⟩ := List.map_eq_cons_iff.mp matched
    obtain ⟨next, permuted, nextEq⟩ := ih tail tailEq
    exact ⟨head :: next, .cons head permuted, by rw [List.map_cons, headEq, nextEq]⟩
  | swap first second rest =>
    obtain ⟨right, tail, rfl, rightEq, tailEq⟩ := List.map_eq_cons_iff.mp matched
    obtain ⟨left, suffix, rfl, leftEq, suffixEq⟩ := List.map_eq_cons_iff.mp tailEq
    exact ⟨left :: right :: suffix, .swap left right suffix, by
      simp only [List.map_cons, leftEq, rightEq, suffixEq]⟩
  | trans _ _ leftIH rightIH =>
    obtain ⟨middle, firstPerm, middleEq⟩ := leftIH histories matched
    obtain ⟨finish, secondPerm, finishEq⟩ := rightIH middle middleEq
    exact ⟨finish, firstPerm.trans secondPerm, finishEq⟩

private theorem unpack {histories : List (FactorHistory demand)} {before block after : List (Term profiles)}
    (matched : histories.map current = before ++ block ++ after) :
    ∃ left middle right, histories = left ++ middle ++ right ∧
      left.map current = before ∧ middle.map current = block ∧ right.map current = after := by
  obtain ⟨start, right, rfl, startEq, rightEq⟩ := List.map_eq_append_iff.mp matched
  obtain ⟨left, middle, rfl, leftEq, middleEq⟩ := List.map_eq_append_iff.mp startEq
  exact ⟨left, middle, right, rfl, leftEq, middleEq, rightEq⟩

private theorem count_le {histories : List (FactorHistory demand)} {spent : Nat}
    (bounded : ∀ history ∈ histories, history.trace.length ≤ spent) :
    ∀ history ∈ histories, history.trace.length ≤ spent + 1 :=
  fun history listed => Nat.le_succ_of_le (bounded history listed)

end FactorHistory

namespace KernelProductRun

theorem append {relation : Kernel S → Kernel S → Prop} {first middle last : List (Kernel S)}
    (head : KernelProductRun demand relation first middle) (tail : KernelProductRun demand relation middle last) :
    KernelProductRun demand relation first last := by
  induction head with
  | nil => exact tail
  | cons width move _ ih => exact .cons width move (ih tail)

end KernelProductRun

open FactorHistory

private theorem closeBlock {relation : Kernel S → Kernel S → Prop} {budget : Nat}
    (covers : Covers demand relation budget)
    (before after : List (Kernel S)) (histories : List (FactorHistory demand)) (last : List (Kernel S))
    (matched : histories.map current = last.map (Term.kernel demand))
    (bounded : ∀ history ∈ histories, history.trace.length ≤ budget)
    (width : (before ++ histories.map origin ++ after).length ≤ S.count) :
    KernelProductRun demand relation (before ++ histories.map origin ++ after) (before ++ last ++ after) := by
  induction histories generalizing before last with
  | nil =>
    cases last with
    | nil => exact .nil width
    | cons first rest => cases matched
  | cons head tail ih =>
    cases last with
    | nil => cases matched
    | cons first rest =>
      obtain ⟨headEq, tailEq⟩ := List.cons.inj matched
      have replacement := head.close first headEq (bounded _ List.mem_cons_self) covers
      have nextWidth : ((before ++ [first]) ++ tail.map origin ++ after).length ≤ S.count := by
        simpa only [List.length_append, List.length_map, List.length_cons, List.length_singleton,
          List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using width
      have next := ih (before ++ [first]) rest tailEq
        (fun history member => bounded history (List.mem_cons_of_mem _ member)) nextWidth
      simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using
        KernelProductRun.cons
          (by simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using width)
          (KernelProductMove.replace before (tail.map origin ++ after) head.origin first replacement)
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using next)

private theorem listWidth {histories : List (FactorHistory demand)} {terms : List (Term profiles)}
    (matched : histories.map current = terms) (width : terms.length ≤ S.count) :
    (histories.map origin).length ≤ S.count := by
  rw [List.length_map, ← List.length_map (f := current), matched]
  exact width

private theorem closePair {relation : Kernel S → Kernel S → Prop} {budget : Nat}
    (covers : Covers demand relation budget)
    (before after : List (Kernel S)) (left right : FactorHistory demand) (a b : Kernel S)
    (leftEq : left.current = .kernel demand a) (rightEq : right.current = .kernel demand b)
    (leftBound : left.trace.length ≤ budget) (rightBound : right.trace.length ≤ budget)
    (width : (before ++ [left.origin, right.origin] ++ after).length ≤ S.count) :
    KernelProductRun demand relation (before ++ [left.origin, right.origin] ++ after) (before ++ [a, b] ++ after) :=
  closeBlock covers before after [left, right] [a, b]
    (by simp only [List.map_cons, List.map_nil, leftEq, rightEq])
    (fun history member => by
      rcases List.mem_cons.mp member with h | h
      · exact h.symm ▸ leftBound
      · exact (List.mem_singleton.mp h).symm ▸ rightBound)
    width

namespace CountedProductRun

/-- Replay the original control structure after delaying every local
factor path to its next literal boundary. Each such path has length at
most the number of already spent occurrences plus the remaining count.
At the end, retain the actual factors and their checked histories, which
may end at arbitrary expressions. The preceding run involves only their
literal origins. -/
theorem factorize {count : Nat} {first last : List (Term profiles)}
    (run : CountedProductRun demand count first last) {relation : Kernel S → Kernel S → Prop}
    (spent : Nat) (histories : List (FactorHistory demand)) (matched : histories.map current = first)
    (bounded : ∀ history ∈ histories, history.trace.length ≤ spent)
    (covers : Covers demand relation (spent + count)) :
    ∃ final : List (FactorHistory demand), final.map current = last ∧
      (∀ history ∈ final, history.trace.length ≤ spent + count) ∧
      KernelProductRun demand relation (histories.map origin) (final.map origin) := by
  induction run generalizing spent histories with
  | nil width =>
    exact ⟨histories, matched, bounded, .nil (listWidth matched width)⟩
  | @cons count first middle last width move rest ih =>
    have total : spent + (count + 1) = spent + 1 + count := by omega
    rw [total] at covers ⊢
    have within : spent ≤ spent + 1 + count := by omega
    have oldWidth := listWidth matched width
    cases move with
    | perm order =>
      obtain ⟨next, reordered, nextEq⟩ := liftPermutation order histories matched
      obtain ⟨final, finalEq, finalBound, run⟩ := ih (spent + 1) next nextEq
        (fun h member => count_le bounded h (reordered.mem_iff.mpr member)) covers
      exact ⟨final, finalEq, finalBound, .cons oldWidth (.perm (reordered.map origin)) run⟩
    | focus before after occurrence _ _ _ =>
      obtain ⟨left, part, right, rfl, leftEq, partEq, rightEq⟩ := unpack matched
      obtain ⟨head, rfl, headEq⟩ := List.map_eq_singleton_iff.mp partEq
      let touched := head.follow occurrence headEq
      have nextEq : (left ++ [touched] ++ right).map current = before ++ [occurrence.right] ++ after := by
        simp only [List.map_append, List.map_cons, List.map_nil, leftEq, rightEq, touched, follow]
      have next := ih (spent + 1) (left ++ [touched] ++ right) nextEq (fun h member => by
        rcases List.mem_append.mp member with leftPart | rightPart
        · rcases List.mem_append.mp leftPart with leftPart | changed
          · exact count_le bounded h (List.mem_append_left _ (List.mem_append_left _ leftPart))
          · rw [List.mem_singleton.mp changed]
            simp only [touched, length_follow]
            exact Nat.succ_le_succ (bounded head (List.mem_append_left _
              (List.mem_append_right _ List.mem_cons_self)))
        · exact count_le bounded h (List.mem_append_right _ rightPart)) covers
      simpa only [List.map_append, List.map_cons, List.map_nil, touched, follow] using next
    | split before after chain =>
      obtain ⟨left, part, right, rfl, leftEq, partEq, rightEq⟩ := unpack matched
      obtain ⟨head, rfl, headEq⟩ := List.map_eq_singleton_iff.mp partEq
      have replacement := head.close chain.sourceKernel headEq
        (Nat.le_trans (bounded head (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))) within) covers
      let a := start chain.firstKernel chain.supported.2.1
      let b := start chain.secondKernel chain.supported.2.2
      have nextEq : (left ++ [a, b] ++ right).map current = before ++ [chain.first, chain.second] ++ after := by
        simp only [List.map_append, List.map_cons, List.map_nil, leftEq, rightEq, a, b, start,
          StrictChain.firstKernel, StrictChain.secondKernel, StrictChain.first, StrictChain.second]
      obtain ⟨final, finalEq, finalBound, smaller⟩ :=
        ih (spent + 1) (left ++ [a, b] ++ right) nextEq (fun h member => by
          rcases List.mem_append.mp member with leftPart | rightPart
          · rcases List.mem_append.mp leftPart with leftPart | changed
            · exact count_le bounded h (List.mem_append_left _ (List.mem_append_left _ leftPart))
            · rcases List.mem_cons.mp changed with same | extra
              · rw [same]
                exact Nat.zero_le _
              · rw [List.mem_singleton.mp extra]
                exact Nat.zero_le _
          · exact count_le bounded h (List.mem_append_right _ rightPart)) covers
      simp only [List.map_append, List.map_cons, List.map_nil, a, b, start] at smaller oldWidth ⊢
      refine ⟨final, finalEq, finalBound,
        .cons oldWidth (.replace _ _ _ _ replacement) (.cons ?_ (.split _ _ chain) smaller)⟩
      simpa only [List.length_append, List.length_cons, List.length_nil] using oldWidth
    | merge before after chain =>
      obtain ⟨left, part, right, rfl, leftEq, partEq, rightEq⟩ := unpack matched
      obtain ⟨head, suffix, rfl, headEq, suffixEq⟩ := List.map_eq_cons_iff.mp partEq
      obtain ⟨second, rfl, secondEq⟩ := List.map_eq_singleton_iff.mp suffixEq
      have headBound := bounded head (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_self (l := [second]))))
      have secondBound := bounded second (List.mem_append_left _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      let a := start chain.sourceKernel chain.supported.1
      have nextEq : (left ++ [a] ++ right).map current = before ++ [chain.source] ++ after := by
        simp only [List.map_append, List.map_cons, List.map_nil, leftEq, rightEq, a, start,
          StrictChain.sourceKernel, StrictChain.source]
      obtain ⟨final, finalEq, finalBound, smaller⟩ :=
        ih (spent + 1) (left ++ [a] ++ right) nextEq (fun h member => by
          rcases List.mem_append.mp member with leftPart | rightPart
          · rcases List.mem_append.mp leftPart with leftPart | changed
            · exact count_le bounded h (List.mem_append_left _ (List.mem_append_left _ leftPart))
            · rw [List.mem_singleton.mp changed]
              exact Nat.zero_le _
          · exact count_le bounded h (List.mem_append_right _ rightPart)) covers
      simp only [List.map_append, List.map_cons, List.map_nil, a, start] at smaller oldWidth ⊢
      refine ⟨final, finalEq, finalBound, (closePair covers _ _ head second chain.firstKernel chain.secondKernel
        headEq secondEq
        (Nat.le_trans headBound within) (Nat.le_trans secondBound within)
        oldWidth).append (.cons ?_ (.merge _ _ chain) smaller)⟩
      simpa only [List.length_append, List.length_cons, List.length_nil] using oldWidth

private theorem target_width {count : Nat} {first last : List (Term profiles)}
    (run : CountedProductRun demand count first last) : last.length ≤ S.count := by
  induction run with
  | nil width => exact width
  | cons _ _ _ ih => exact ih

/-- At literal endpoints, discharge the remaining histories using the
same local relation as at internal splits and merges. -/
theorem compress {count : Nat} {first last : List (Term profiles)}
    (run : CountedProductRun demand count first last) {relation : Kernel S → Kernel S → Prop}
    (spent : Nat) (histories : List (FactorHistory demand)) (ends : List (Kernel S))
    (matched : histories.map current = first) (terminal : last = ends.map (Term.kernel demand))
    (bounded : ∀ history ∈ histories, history.trace.length ≤ spent)
    (covers : Covers demand relation (spent + count)) :
    KernelProductRun demand relation (histories.map origin) ends := by
  obtain ⟨final, finalEq, finalBound, initial⟩ := run.factorize spent histories matched bounded covers
  have width := run.target_width
  have finish := closeBlock covers [] [] final ends (finalEq.trans terminal) finalBound
    (by simpa only [List.nil_append, List.append_nil] using listWidth finalEq width)
  exact initial.append (by simpa only [List.nil_append, List.append_nil] using finish)

end CountedProductRun

end Thesis.Causality.NativeDemandEncoding
