import Thesis.Probability.Distros.RationalParametricSafety

/-!
# Checked affine risk on the original and macro margins

The proposed form specifies integral coefficients and one positive
denominator. On a law simplex an affine intercept can be distributed
across one normalized marginal. To certify the form, project each
installed law to its two full margins and its actual risk value, then
check the two directions of the proposed equality on that image.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

structure MarginalForm (n : Nat) where
  coefficients : Fin n → Int
  denominator : Nat
  positive : 0 < denominator

def MarginalForm.boundFor (form : MarginalForm n) (risk : Inequality joint) : Inequality n :=
  ⟨form.coefficients, scaleInt (form.denominator : Int) risk.bound⟩

namespace ParametricInstallation

variable {old targetCount joint : Nat} (contract : ParametricInstallation old targetCount joint)

structure CheckedRisk (risk : Inequality joint) where
  form : MarginalForm (old + targetCount)
  agrees : ∀ original target law, Satisfies contract.installed law →
    contract.OldMargin original law → contract.NewMargin target law →
    Equiv (dot (old + targetCount) form.coefficients (Fin.addCases original target))
      (scaleInt (form.denominator : Int) (dot joint risk.coefficients law))

private def riskMap (risk : Inequality joint) : Fin ((old + targetCount) + 1) → Fin joint → Int :=
  Fin.addCases (Fin.addCases contract.oldMap contract.newMap) (fun _ => risk.coefficients)

private theorem dot_constant_oneBlock (coefficient : Int) (value : SignedRatio) :
    Equiv (dot 1 (fun _ => coefficient) (fun _ => value)) (scaleInt coefficient value) :=
  add_zero _

/-- Certify a supplied affine form by exact containment. A rejected
form carries no permission to use the convex fragment. -/
def checkRisk (risk : Inequality joint) (form : MarginalForm (old + targetCount)) :
    Option (contract.CheckedRisk risk) :=
  let graph := imageRows contract.installed (contract.riskMap risk)
  let equations := blockEqualityRows form.coefficients (fun _ : Fin 1 => (form.denominator : Int))
  match checkContainment graph equations with
  | .excluded .. => none
  | .included equal =>
    some ⟨form, fun original target law fits oldMatches newMatches => by
      let pair : Fin (old + targetCount) → SignedRatio := Fin.addCases original target
      let value := dot joint risk.coefficients law
      let recorded : Fin ((old + targetCount) + 1) → SignedRatio := Fin.addCases pair (fun _ => value)
      have regards : ∀ i, Equiv (recorded i) (dot joint (contract.riskMap risk i) law) := by
        intro i
        refine Fin.addCases (motive := fun i =>
          Equiv (recorded i) (dot joint (contract.riskMap risk i) law)) (fun k => ?_) (fun _ => ?_) i
        · simp only [recorded, riskMap, Fin.addCases_left, pair]
          refine Fin.addCases (motive := fun j =>
            Equiv (Fin.addCases original target j)
              (dot joint (Fin.addCases contract.oldMap contract.newMap j) law))
            (fun j => ?_) (fun j => ?_) k
          · simpa only [Fin.addCases_left] using oldMatches j
          · simpa only [Fin.addCases_right] using newMatches j
        · simp only [recorded, riskMap, Fin.addCases_right]
          exact equiv_refl _
      have inGraph := imageRows_sound contract.installed (contract.riskMap risk) recorded law fits regards
      have verified := (blockEqualityRows_iff form.coefficients
        (fun _ : Fin 1 => (form.denominator : Int)) recorded).mp (equal recorded inGraph)
      simp only [recorded, Fin.addCases_left, Fin.addCases_right, pair] at verified
      exact equiv_trans verified (dot_constant_oneBlock _ _)⟩

theorem CheckedRisk.holds_iff {risk : Inequality joint} (checked : contract.CheckedRisk risk)
    (original : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio) (law : Fin joint → SignedRatio)
    (fits : Satisfies contract.installed law)
    (oldMatches : contract.OldMargin original law) (newMatches : contract.NewMargin target law) :
    (checked.form.boundFor risk).Holds (Fin.addCases original target) ↔ risk.Holds law := by
  change LE (dot _ checked.form.coefficients _) (scaleInt (checked.form.denominator : Int) risk.bound) ↔ _
  exact (le_congr (checked.agrees _ _ _ fits oldMatches newMatches) (equiv_refl _)).trans
    (scaleInt_le_iff _ (Int.natCast_pos.mpr checked.form.positive) _ _)

/-- Every row of the native safety list has its own checked form. -/
inductive CheckedRisks : List (Inequality joint) → Type where
  | nil : CheckedRisks []
  | cons {risk : Inequality joint} {later : List (Inequality joint)} :
      contract.CheckedRisk risk → CheckedRisks later → CheckedRisks (risk :: later)

def checkRisks : (risks : List (Inequality joint)) →
    List (MarginalForm (old + targetCount)) → Option (contract.CheckedRisks risks)
  | [], [] => some .nil
  | risk :: risks, form :: forms => do
    let first ← contract.checkRisk risk form
    let later ← checkRisks risks forms
    pure (.cons first later)
  | _, _ => none

def CheckedRisks.rows {risks : List (Inequality joint)} :
    contract.CheckedRisks risks → List (Inequality (old + targetCount))
  | .nil => []
  | .cons (risk := risk) first later => first.form.boundFor risk :: later.rows

theorem CheckedRisks.rows_iff {risks : List (Inequality joint)} (checked : contract.CheckedRisks risks)
    (original : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio) (law : Fin joint → SignedRatio)
    (fits : Satisfies contract.installed law)
    (oldMatches : contract.OldMargin original law) (newMatches : contract.NewMargin target law) :
    Satisfies checked.rows (Fin.addCases original target) ↔ Satisfies risks law := by
  induction checked with
  | nil => exact ⟨fun _ _ listed => False.elim (List.not_mem_nil listed),
      fun _ _ listed => False.elim (List.not_mem_nil listed)⟩
  | @cons risk rest first later ih =>
    have this := CheckedRisk.holds_iff contract first original target law fits oldMatches newMatches
    constructor
    · intro rows row listed
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact this.mp (rows _ (List.mem_cons_self ..))
      · exact (ih.mp (fun r mem => rows r (List.mem_cons_of_mem _ mem))) row inTail
    · intro rows row listed
      change row ∈ first.form.boundFor risk :: later.rows at listed
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact this.mpr (rows _ (List.mem_cons_self ..))
      · exact (ih.mpr (fun r mem => rows r (List.mem_cons_of_mem _ mem))) row inTail

end ParametricInstallation

end Thesis.Probability.Distros.RationalLinear
