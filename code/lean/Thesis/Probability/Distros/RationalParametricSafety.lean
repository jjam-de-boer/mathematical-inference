import Thesis.Probability.Distros.RationalUniformImage

/-!
# Exact parametric synthesis under uncertain joint couplings

The common macro law is chosen once. Uniform coverage projects out the
installed coordinates and then optimizes the original coordinates.
Universal safety retains one signed objective at a time; each nonempty
macro fiber meets a tolerance exactly when one of its upper bounds
does. The resulting finite conjunction of disjunctions is checked by
exact feasibility, with no rational denominator limit.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

def SatisfiesChoices (clauses : List (List (Inequality n))) (point : Fin n → SignedRatio) : Prop :=
  ∀ clause ∈ clauses, ∃ row ∈ clause, row.Holds point

private inductive ChoiceSolution (closed : List (Inequality n)) (clauses : List (List (Inequality n))) where
  | feasible (point : Fin n → SignedRatio) (fits : Satisfies closed point) (chooses : SatisfiesChoices clauses point)
  | excluded (none : ∀ point, Satisfies closed point → ¬ SatisfiesChoices clauses point)

private def tryClause (closed : List (Inequality n)) (rest : List (List (Inequality n)))
    (next : ∀ row : Inequality n, ChoiceSolution (row :: closed) rest) :
    (clause : List (Inequality n)) → ChoiceSolution closed (clause :: rest)
  | [] => .excluded (fun point _ choices => by
      obtain ⟨row, member, _⟩ := choices [] (List.mem_cons_self ..)
      exact List.not_mem_nil member)
  | row :: tail =>
    match next row with
    | .feasible point fits others =>
      .feasible point (fun other member => fits other (List.mem_cons_of_mem _ member)) (by
        intro clause listed
        rcases List.mem_cons.mp listed with rfl | later
        · exact ⟨row, List.mem_cons_self .., fits row (List.mem_cons_self ..)⟩
        · exact others clause later)
    | .excluded failed =>
      match tryClause closed rest next tail with
      | .feasible point fits choices =>
        .feasible point fits (by
          intro clause listed
          rcases List.mem_cons.mp listed with rfl | later
          · obtain ⟨other, member, held⟩ := choices tail (List.mem_cons_self ..)
            exact ⟨other, List.mem_cons_of_mem _ member, held⟩
          · exact choices clause (List.mem_cons_of_mem _ later))
      | .excluded allFailed =>
        .excluded (fun point fits choices => by
          have later : SatisfiesChoices rest point :=
            fun clause member => choices clause (List.mem_cons_of_mem _ member)
          obtain ⟨other, member, held⟩ := choices (row :: tail) (List.mem_cons_self ..)
          rcases List.mem_cons.mp member with rfl | inTail
          · apply failed point _ later
            intro bound listed
            exact (List.mem_cons.mp listed).elim (fun equal => equal ▸ held) (fits bound)
          · apply allFailed point fits
            intro clause listed
            rcases List.mem_cons.mp listed with rfl | remaining
            · exact ⟨other, inTail, held⟩
            · exact later clause remaining)

private def solveChoices (closed : List (Inequality n)) :
    (clauses : List (List (Inequality n))) → ChoiceSolution closed clauses
  | [] =>
    match solvePruned n closed with
    | .infeasible no => .excluded (fun point fits _ => no.not_exists ⟨point, fits⟩)
    | .feasible point fits => .feasible point fits (fun _ listed => False.elim (List.not_mem_nil listed))
  | clause :: rest => tryClause closed rest (fun row => solveChoices (row :: closed) rest) clause

structure ParametricInstallation (old coarse joint : Nat) where
  original : List (Inequality old)
  candidates : List (Inequality coarse)
  installed : List (Inequality joint)
  oldMap : Fin old → Fin joint → Int
  newMap : Fin coarse → Fin joint → Int
  safety : List (Inequality joint)

namespace ParametricInstallation

variable (contract : ParametricInstallation old coarse joint)

def NewMargin (target : Fin coarse → SignedRatio) (law : Fin joint → SignedRatio) : Prop :=
  ∀ i, Equiv (target i) (dot joint (contract.newMap i) law)

def OldMargin (original : Fin old → SignedRatio) (law : Fin joint → SignedRatio) : Prop :=
  ∀ i, Equiv (original i) (dot joint (contract.oldMap i) law)

def Covers (target : Fin coarse → SignedRatio) : Prop :=
  ∀ original, Satisfies contract.original original →
    ∃ law, Satisfies contract.installed law ∧ contract.OldMargin original law ∧ contract.NewMargin target law

def Safe (target : Fin coarse → SignedRatio) : Prop :=
  ∀ law, Satisfies contract.installed law → contract.NewMargin target law → Satisfies contract.safety law

def Qualified (target : Fin coarse → SignedRatio) : Prop :=
  Satisfies contract.candidates target ∧ contract.Covers target ∧ contract.Safe target

def jointImage : List (Inequality (old + coarse)) :=
  imageRows contract.installed (Fin.addCases contract.oldMap contract.newMap)

theorem jointImage_iff (original : Fin old → SignedRatio) (target : Fin coarse → SignedRatio) :
    Satisfies contract.jointImage (Fin.addCases original target) ↔
      ∃ law, Satisfies contract.installed law ∧ contract.OldMargin original law ∧ contract.NewMargin target law := by
  refine (imageRows_iff _ _ _).trans ?_
  constructor
  · intro ⟨law, fits, exact⟩
    exact ⟨law, fits, (fun i => by simpa only [Fin.addCases_left] using exact (i.castAdd coarse)),
      (fun i => by simpa only [Fin.addCases_right] using exact (i.natAdd old))⟩
  · intro ⟨law, fits, sameOld, sameNew⟩
    exact ⟨law, fits, Fin.addCases
      (fun i => by simpa only [Fin.addCases_left] using sameOld i)
      (fun i => by simpa only [Fin.addCases_right] using sameNew i)⟩

/-- Grid decoding can multiply presentation denominators. Cancel integer
factors before forming equality rows for an individual lift. -/
private def reducedBound (value : SignedRatio) : {ratio : SignedRatio // Equiv value ratio} := by
  let factor := Nat.gcd value.num.natAbs value.den
  have positive : 0 < factor := Nat.gcd_pos_of_pos_right _ value.den_pos
  have denFactor : factor ∣ value.den := Nat.gcd_dvd_right _ _
  have numFactor : (factor : Int) ∣ value.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  let smaller : SignedRatio := ⟨value.num / (factor : Int), value.den / factor,
    Nat.div_pos (Nat.le_of_dvd value.den_pos denFactor) positive⟩
  refine ⟨smaller, ?_⟩
  have den := congrArg (fun x : Nat => (x : Int)) (Nat.div_mul_cancel denFactor)
  simp only [Int.natCast_mul] at den
  have num := Int.ediv_mul_cancel numFactor
  apply Int.eq_of_mul_eq_mul_right (a := (factor : Int)) (by omega)
  change value.num * (↑(value.den / factor) : Int) * (factor : Int) =
    (value.num / (factor : Int)) * (value.den : Int) * (factor : Int)
  rw [Int.mul_assoc, den, Int.mul_right_comm, num]

private def marginRows (coefficients : Fin n → Int) (value : SignedRatio) : List (Inequality n) :=
  let reduced := (reducedBound value).val
  [⟨coefficients, reduced⟩, ⟨fun i => -coefficients i, neg reduced⟩]

private theorem marginRows_iff (coefficients : Fin n → Int) (value : SignedRatio) (law : Fin n → SignedRatio) :
    Satisfies (marginRows coefficients value) law ↔ Equiv value (dot n coefficients law) := by
  let bound := (reducedBound value).val
  have same := (reducedBound value).property
  have reflected : LE (dot n (fun i => -coefficients i) law) (neg bound) ↔ LE bound (dot n coefficients law) :=
    (le_congr (dot_neg_coefficients n coefficients law) (equiv_refl _)).trans (neg_le_neg_iff _ _)
  constructor
  · intro rows
    exact equiv_trans same (equiv_of_le_of_le
      (reflected.mp (rows ⟨fun i => -coefficients i, neg bound⟩ (by simp [marginRows, bound])))
      (rows ⟨coefficients, bound⟩ (List.mem_cons_self ..)))
  · intro agrees row listed
    have equal := equiv_trans (equiv_symm same) agrees
    have order := (le_congr equal (equiv_refl _)).mpr (le_refl _)
    have reverse := (le_congr (equiv_refl _) equal).mpr (le_refl _)
    change row ∈ [⟨coefficients, bound⟩, ⟨fun i => -coefficients i, neg bound⟩] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact reverse
    · exact reflected.mpr order

private theorem margins_iff (coefficients : Fin m → Fin n → Int) (values : Fin m → SignedRatio)
    (law : Fin n → SignedRatio) :
    Satisfies ((List.finRange m).flatMap (fun i => marginRows (coefficients i) (values i))) law ↔
      ∀ i, Equiv (values i) (dot n (coefficients i) law) := by
  constructor
  · intro all i
    exact (marginRows_iff _ _ _).mp (fun row mem => all row (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, mem⟩))
  · intro exactMargins row listed
    obtain ⟨i, _, generated⟩ := List.mem_flatMap.mp listed
    exact (marginRows_iff _ _ _).mpr (exactMargins i) row generated

/-- Reconstruct a joint vector from a feasible pair of prescribed margins.
With both margins fixed, solve only in the joint coordinates. This
avoids rebuilding the symbolic image to lift an individual population. -/
def lift (original : Fin old → SignedRatio) (target : Fin coarse → SignedRatio)
    (existsJoint : ∃ law, Satisfies contract.installed law ∧ contract.OldMargin original law ∧
      contract.NewMargin target law) :
    {law : Fin joint → SignedRatio // Satisfies contract.installed law ∧ contract.OldMargin original law ∧
      contract.NewMargin target law} := by
  let oldRows := (List.finRange old).flatMap (fun i => marginRows (contract.oldMap i) (original i))
  let newRows := (List.finRange coarse).flatMap (fun i => marginRows (contract.newMap i) (target i))
  let rows := oldRows ++ (newRows ++ contract.installed)
  have equivalent (law : Fin joint → SignedRatio) : Satisfies rows law ↔
      Satisfies contract.installed law ∧ contract.OldMargin original law ∧ contract.NewMargin target law := by
    constructor
    · intro fits
      exact ⟨fun row mem => fits row (List.mem_append_right _ (List.mem_append_right _ mem)),
        (margins_iff _ _ _).mp (fun row mem => fits row (List.mem_append_left _ mem)),
        (margins_iff _ _ _).mp (fun row mem => fits row (List.mem_append_right _ (List.mem_append_left _ mem)))⟩
    · rintro ⟨fits, before, after⟩ row listed
      rcases List.mem_append.mp listed with oldMargin | later
      · exact (margins_iff _ _ _).mpr before row oldMargin
      · exact (List.mem_append.mp later).elim ((margins_iff _ _ _).mpr after row) (fits row)
  let noCoordinates : Fin 0 → Fin joint → Int := Fin.elim0
  let emptyPoint : Fin 0 → SignedRatio := Fin.elim0
  have inImage : Satisfies (imageRows rows noCoordinates) emptyPoint := by
    obtain ⟨law, admitted⟩ := existsJoint
    exact imageRows_sound rows noCoordinates emptyPoint law ((equivalent law).mpr admitted) (fun i => Fin.elim0 i)
  let answer := liftImage rows noCoordinates emptyPoint inImage
  exact ⟨answer.val, ((equivalent answer.val).mp answer.property.1)⟩

private def objectiveImage (row : Inequality joint) : List (Inequality (coarse + 1)) :=
  imageRows contract.installed (Fin.addCases contract.newMap (fun _ : Fin 1 => row.coefficients))

private theorem objectiveImage_iff (row : Inequality joint) (target : Fin coarse → SignedRatio) (value : SignedRatio) :
    Satisfies (contract.objectiveImage row) (extend target value) ↔
      ∃ law, Satisfies contract.installed law ∧ contract.NewMargin target law ∧ Equiv value (dot _ row.coefficients law) := by
  refine (imageRows_iff _ _ _).trans ?_
  have left (i : Fin coarse) : extend target value (i.castAdd 1) = target i := extend_castSucc _ _ i
  have right (i : Fin 1) : extend target value (i.natAdd coarse) = value := by
    have last : i.natAdd coarse = Fin.last coarse := Fin.ext (by
      have bound := i.isLt
      change coarse + i.val = coarse
      omega)
    rw [last, extend_last]
  constructor
  · intro ⟨law, fits, image⟩
    exact ⟨law, fits, (fun i => by simpa only [left, Fin.addCases_left] using image (i.castAdd 1)),
      (by simpa only [right, Fin.addCases_right] using image ((0 : Fin 1).natAdd coarse))⟩
  · intro ⟨law, fits, keep, score⟩
    exact ⟨law, fits, Fin.addCases (fun i => by simpa only [left, Fin.addCases_left] using keep i)
      (fun i => by simpa only [right, Fin.addCases_right] using score)⟩

private def clauses : List (List (Inequality coarse)) :=
  contract.safety.map (fun row => upperGuards (contract.objectiveImage row) row.bound)

private theorem safe_iff_choices (target : Fin coarse → SignedRatio) (seed : Fin joint → SignedRatio)
    (admitted : Satisfies contract.installed seed) (margin : contract.NewMargin target seed) :
    contract.Safe target ↔ SatisfiesChoices contract.clauses target := by
  have equivalent (row : Inequality joint) :
      (∀ law, Satisfies contract.installed law → contract.NewMargin target law → row.Holds law) ↔
        ∃ guard ∈ upperGuards (contract.objectiveImage row) row.bound, guard.Holds target := by
    have nonempty := (contract.objectiveImage_iff row target _).mpr ⟨seed, admitted, margin, equiv_refl _⟩
    refine Iff.trans ?_ (fibre_safe_iff _ target _ row.bound nonempty)
    constructor
    · intro bound value allowed
      obtain ⟨law, lawFits, keeps, score⟩ := (contract.objectiveImage_iff row target value).mp allowed
      exact (le_congr (equiv_symm score) (equiv_refl _)).mp (bound law lawFits keeps)
    · intro bound law lawFits keeps
      exact bound _ ((contract.objectiveImage_iff row target _).mpr ⟨law, lawFits, keeps, equiv_refl _⟩)
  constructor
  · intro safe clause listed
    obtain ⟨row, tested, rfl⟩ := List.mem_map.mp listed
    exact (equivalent row).mp (fun law fits keeps => safe law fits keeps row tested)
  · intro choices law fits keeps row tested
    exact (equivalent row).mpr (choices _ (List.mem_map_of_mem tested)) law fits keeps

inductive Synthesis (contract : ParametricInstallation old coarse joint) where
  | inconsistent (refutes : ∀ point, ¬ Satisfies contract.original point)
  | impossible (refutes : ∀ target, ¬ contract.Qualified target)
  | realized (target : Fin coarse → SignedRatio) (certified : contract.Qualified target)

def synthesize : Synthesis contract :=
  match solvePruned old contract.original with
  | .infeasible excludes => .inconsistent (fun point fits => excludes.not_exists ⟨point, fits⟩)
  | .feasible original fits =>
    match uniformImage contract.original original fits contract.jointImage with
    | .impossible excludes =>
      .impossible (fun target qualified => excludes target (fun point valid =>
        (contract.jointImage_iff point target).mpr (qualified.2.1 point valid)))
    | .rows coverage exact =>
      have coverageIff (target : Fin coarse → SignedRatio) : Satisfies coverage target ↔ contract.Covers target := by
        refine (exact target).trans ?_
        exact ⟨fun holds point valid => (contract.jointImage_iff point target).mp (holds point valid),
          fun covers point valid => (contract.jointImage_iff point target).mpr (covers point valid)⟩
      have choicesIff (target : Fin coarse → SignedRatio) (covers : contract.Covers target) :
          SatisfiesChoices contract.clauses target ↔ contract.Safe target := by
        obtain ⟨seed, admitted, _, margin⟩ := covers original fits
        exact (contract.safe_iff_choices target seed admitted margin).symm
      match solveChoices (contract.candidates ++ coverage) contract.clauses with
      | .excluded impossible =>
        .impossible (fun target ⟨candidate, covers, safe⟩ =>
          impossible target (fun row listed =>
            (List.mem_append.mp listed).elim (candidate row) (((coverageIff target).mpr covers) row))
            ((choicesIff target covers).mpr safe))
      | .feasible target holds uniform =>
        let covers := (coverageIff target).mp (fun row listed => holds row (List.mem_append_right _ listed))
        .realized target ⟨fun row listed => holds row (List.mem_append_left _ listed),
          covers, (choicesIff target covers).mp uniform⟩

end ParametricInstallation

end Thesis.Probability.Distros.RationalLinear
