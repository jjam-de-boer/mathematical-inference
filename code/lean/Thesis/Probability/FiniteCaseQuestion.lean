import Thesis.Probability.QualitativeUrn

/-!
# Finite cases as the domain of a logical question

**Question.** Which cases admitted by a premise also satisfy a claim?

**Domain.** An explicit finite witness enumerates the basic assignments,
and the premise and claim are Boolean tests. For a finite Boolean language
these are truth assignments and decidable formula evaluations. No
decidability of arbitrary propositions is used.

**Transformations and composition.** Rewriting the premise and rewriting the
claim on live cases preserve the answer. A fresh definition gives precisely
one extension of each old case. A separate side choice acts by the uniform
product refinement already proved for qualitative urns.

**Relations.** The qualitative urn scale compares the resulting events.
Coherence, relabelling symmetry and strict inclusion are its starting
principles. The supplied case description declares the distinctions that
can matter; enumerating arbitrary outcome labels does not itself justify
assigning them equal probability.

**Calibration.** Count the claim cases among the premise cases. A premise
with no cases returns no judgment; supported premises include both defined
zero and certainty.

This is the finite semantic presentation of the logical-to-urn step. Its
rewording and definition operations express the corresponding Van Horn
invariances without placing a syntactic proof calculus in the urn layer.
-/

namespace Thesis.Probability
open ClaytonWaddington

/-- An explicitly enumerable case space with a decidable premise and claim. -/
structure FiniteCaseQuestion (Case : Type u) where
  domain : FiniteWitness Case
  premise : Event Case
  claim : Event Case

namespace FiniteCaseQuestion

def liveCases (question : FiniteCaseQuestion Case) : List (Fin question.domain.card) :=
  (List.finRange question.domain.card).filter (question.premise ∘ question.domain.decode)

/-- The premises determine which cells survive before any comparison is made. -/
def ratio? (question : FiniteCaseQuestion Case) : Option UrnRatio :=
  let cases := question.liveCases
  let event := question.claim ∘ question.domain.decode
  if live : 0 < cases.length then
    some ⟨cases.length, count cases event, live, count_le_length cases event⟩
  else none

def judgment? (scale : QualitativeUrnScale) (question : FiniteCaseQuestion Case) :
    Option scale.Plaus :=
  question.ratio?.map scale.ratioPlaus

theorem judgment_none_iff (scale : QualitativeUrnScale) (question : FiniteCaseQuestion Case) :
    question.judgment? scale = none ↔ question.liveCases = [] := by
  by_cases live : 0 < question.liveCases.length
  · have nonempty := List.length_pos_iff.mp live
    simp [judgment?, ratio?, live, nonempty]
  · have empty : question.liveCases = [] := by
      cases cases : question.liveCases with
      | nil => rfl
      | cons head tail => exact False.elim (live (cases ▸ by simp))
    simp [judgment?, ratio?, empty]

/-- Re-expressing what is known preserves the live list. On that list it
suffices for the two claims to give the same answer. -/
theorem judgment_reword (scale : QualitativeUrnScale) (first second : FiniteCaseQuestion Case)
    (sameDomain : first.domain = second.domain)
    (samePremise : ∀ x, first.premise x = second.premise x)
    (sameClaim : ∀ x, first.premise x = true → first.claim x = second.claim x) :
    first.judgment? scale = second.judgment? scale := by
  suffices counts : first.ratio? = second.ratio? from congrArg (Option.map scale.ratioPlaus) counts
  cases first with | mk firstDomain firstPremise firstClaim =>
    cases second with | mk secondDomain secondPremise secondClaim =>
      cases sameDomain
      have premises : firstPremise = secondPremise := funext samePremise
      subst secondPremise
      dsimp [ratio?, liveCases, Function.comp_def]
      have sameCount :
          count ((List.finRange firstDomain.card).filter (fun i => firstPremise (firstDomain.decode i)))
              (fun i => firstClaim (firstDomain.decode i)) =
            count ((List.finRange firstDomain.card).filter (fun i => firstPremise (firstDomain.decode i)))
              (fun i => secondClaim (firstDomain.decode i)) := by
        unfold count
        apply List.countP_congr
        intro i listed
        have same := sameClaim _ (List.mem_filter.mp listed).2
        exact Iff.of_eq (congrArg (· = true) same)
      let n := ((List.finRange firstDomain.card).filter
        (fun i => firstPremise (firstDomain.decode i))).length
      by_cases live : 0 < n
      · simp only [show 0 < ((List.finRange firstDomain.card).filter
          (fun i => firstPremise (firstDomain.decode i))).length from live, dif_pos]
        let cases := (List.finRange firstDomain.card).filter
          (fun i => firstPremise (firstDomain.decode i))
        let left : {k : Nat // k ≤ n} := ⟨count cases (firstClaim ∘ firstDomain.decode),
          count_le_length _ _⟩
        let right : {k : Nat // k ≤ n} := ⟨count cases (secondClaim ∘ firstDomain.decode),
          count_le_length _ _⟩
        have equal : left = right := Subtype.ext (show left.val = right.val from sameCount)
        exact congrArg (fun k : {k : Nat // k ≤ n} => some (⟨n, k.val, live, k.property⟩ : UrnRatio))
          equal
      · simp [show ¬ 0 < ((List.finRange firstDomain.card).filter
          (fun i => firstPremise (firstDomain.decode i))).length from live]

/-- Add a fresh Boolean name determined by the old assignment. Each old case
has exactly one extension, so the finite codes are unchanged. -/
def withDefinition (question : FiniteCaseQuestion Case) (formula : Event Case) :
    FiniteCaseQuestion {assignment : Case × Bool // assignment.2 = formula assignment.1} where
  domain :=
    ⟨question.domain.card,
      fun assignment => question.domain.encode assignment.val.1,
      fun i => ⟨(question.domain.decode i, formula (question.domain.decode i)), rfl⟩,
      by
        intro assignment
        apply Subtype.ext
        exact Prod.ext (question.domain.decode_encode _) (by
          change formula (question.domain.decode (question.domain.encode assignment.val.1)) =
            assignment.val.2
          rw [question.domain.decode_encode]
          exact assignment.property.symm),
      question.domain.encode_decode⟩
  premise assignment := question.premise assignment.val.1
  claim assignment := question.claim assignment.val.1

theorem judgment_withDefinition (scale : QualitativeUrnScale) (question : FiniteCaseQuestion Case)
    (formula : Event Case) :
    (question.withDefinition formula).judgment? scale = question.judgment? scale := rfl

end FiniteCaseQuestion
end Thesis.Probability
