import Thesis.Probability.Distros.RationalExperimentDesign
import Thesis.Probability.Distros.RationalParametricSafety

/-!
# Compile the host experiment contract

Measurements and retained outcome masses are linear functions of the
old and macro response laws. The same original rows govern both the
attainable observations and each observed fiber. An installation must
project onto that entire old law and use the proposed macro margin.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio LinearFormula

structure HostDesignProblem (read targetCount old joint : Nat) extends ParametricInstallation old targetCount joint where
  readings : Fin read → Fin old → Int
  retainedRows : List ((Fin targetCount → Int) × (Fin old → Int))

namespace HostDesignProblem

variable {read targetCount old joint : Nat}
variable (host : HostDesignProblem read targetCount old joint)

private def equalities (indices : List A) (left : A → Fin a → Int) (right : A → Fin b → Int) :
    List (Inequality (a + b)) := indices.flatMap (fun index => blockEqualityRows (left index) (right index))

private theorem equalities_iff (indices : List A) (left : A → Fin a → Int) (right : A → Fin b → Int)
    (x : Fin a → SignedRatio) (y : Fin b → SignedRatio) :
    Satisfies (equalities indices left right) (Fin.addCases x y) ↔
      ∀ index ∈ indices, Equiv (dot a (left index) x) (dot b (right index) y) := by
  have pair (index : A) := blockEqualityRows_iff (left index) (right index) (Fin.addCases x y)
  simp only [Fin.addCases_left, Fin.addCases_right] at pair
  constructor
  · intro rows index listed
    exact (pair index).mp (fun row mem => rows row (List.mem_flatMap.mpr ⟨index, listed, mem⟩))
  · intro all row listed
    obtain ⟨index, member, generated⟩ := List.mem_flatMap.mp listed
    exact (pair index).mpr (all index member) row generated

private def unit (index : Fin n) : Fin n → Int := fun i => if i = index then 1 else 0

private def observationRows : List (Inequality ((read + targetCount) + old)) :=
  host.original.map (Inequality.rightBlock (read + targetCount)) ++
    equalities (List.finRange read) (fun i => unit (i.castAdd targetCount)) host.readings

private def agreementRows : List (Inequality ((read + targetCount) + old)) :=
  equalities host.retainedRows (fun pair => Fin.addCases (fun _ => 0) pair.1) Prod.snd

private def couplingRows : List (Inequality (((read + targetCount) + old) + joint)) :=
  let newEqualities := equalities (List.finRange targetCount) (fun i => unit ((i.natAdd read).castAdd old)) host.newMap
  let oldEqualities := equalities (List.finRange old) (fun i => unit (i.natAdd (read + targetCount))) host.oldMap
  (host.installed.map (Inequality.rightBlock ((read + targetCount) + old)) ++ newEqualities) ++ oldEqualities

/-- Reuse the same retention, extension and safety constraints when a
design changes its admissible observations. -/
def compileWith (attainable : LinearFormula read) (observations : List (Inequality ((read + targetCount) + old))) :
    ExperimentDesignProblem read targetCount old joint where
  attainable := attainable
  candidates := ofClosed (host.candidates.map (Inequality.rightBlock read))
  original := ofClosed observations
  retained := ofClosed host.agreementRows
  installed := ofClosed host.couplingRows
  safety := ofClosed (host.safety.map (Inequality.rightBlock ((read + targetCount) + old)))

def compiled : ExperimentDesignProblem read targetCount old joint :=
  host.compileWith (ofClosed (imageRows host.original host.readings)) host.observationRows

def Sees (answer : Fin read → SignedRatio) (population : Fin old → SignedRatio) : Prop :=
  ∀ i, Equiv (answer i) (dot old (host.readings i) population)

def Retains (target : Fin targetCount → SignedRatio) (population : Fin old → SignedRatio) : Prop :=
  ∀ pair ∈ host.retainedRows, Equiv (dot targetCount pair.1 target) (dot old pair.2 population)

def ServesOn (observes : (Fin old → SignedRatio) → Prop) (target : Fin targetCount → SignedRatio) : Prop :=
  Satisfies host.candidates target ∧
    ∀ population, Satisfies host.original population → observes population →
      host.Retains target population ∧
        (∃ coupling, Satisfies host.installed coupling ∧ host.OldMargin population coupling ∧ host.NewMargin target coupling) ∧
        ∀ coupling, Satisfies host.installed coupling → host.OldMargin population coupling →
          host.NewMargin target coupling → Satisfies host.safety coupling

def Serves (answer : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio) : Prop :=
  host.ServesOn (host.Sees answer) target

theorem attainable_iff (answer : Fin read → SignedRatio) :
    host.compiled.attainable.Holds answer ↔ ∃ population, Satisfies host.original population ∧ host.Sees answer population :=
  (ofClosed_iff _ _).trans (imageRows_iff _ _ _)

private theorem appendRows_iff (first second : List (Inequality n)) (point : Fin n → SignedRatio) :
    Satisfies (first ++ second) point ↔ Satisfies first point ∧ Satisfies second point :=
  ⟨fun holds => ⟨fun r mem => holds r (List.mem_append_left _ mem), fun r mem => holds r (List.mem_append_right _ mem)⟩,
    fun ⟨left, right⟩ row mem => (List.mem_append.mp mem).elim (left row) (right row)⟩

private theorem rightRows_iff (rows : List (Inequality b)) (x : Fin a → SignedRatio) (y : Fin b → SignedRatio) :
    Satisfies (rows.map (Inequality.rightBlock a)) (Fin.addCases x y) ↔ Satisfies rows y := by
  have agrees (row : Inequality b) := Inequality.rightBlock_iff a row (Fin.addCases x y)
  simp only [Fin.addCases_right] at agrees
  constructor
  · intro fits row member
    exact (agrees row).mp (fits _ (List.mem_map_of_mem member))
  · intro fits row listed
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact (agrees source).mpr (fits source member)

private theorem observation_iff (answer : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio)
    (population : Fin old → SignedRatio) :
    host.compiled.original.Holds (Fin.addCases (Fin.addCases answer target) population) ↔
      Satisfies host.original population ∧ host.Sees answer population := by
  change (ofClosed host.observationRows).Holds _ ↔ _
  rw [ofClosed_iff, observationRows, appendRows_iff, rightRows_iff, equalities_iff]
  refine and_congr Iff.rfl ?_
  have eval (i : Fin read) := dot_unit (read + targetCount) (i.castAdd targetCount) (Fin.addCases answer target)
  simp only [Fin.addCases_left] at eval
  constructor
  · intro reads i
    exact equiv_trans (equiv_symm (eval i)) (reads i (List.mem_finRange i))
  · intro reads i _
    exact equiv_trans (eval i) (reads i)

private theorem retained_iff (answer : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio)
    (population : Fin old → SignedRatio) :
    host.compiled.retained.Holds (Fin.addCases (Fin.addCases answer target) population) ↔ host.Retains target population := by
  change (ofClosed host.agreementRows).Holds _ ↔ _
  rw [ofClosed_iff, agreementRows, equalities_iff]
  refine forall_congr' (fun pair => imp_congr_right (fun _ => ?_))
  have eval := dot_rightBlock read pair.1 (Fin.addCases answer target)
  simp only [Fin.addCases_right] at eval
  exact ⟨equiv_trans (equiv_symm eval), equiv_trans eval⟩

private theorem installed_iff (answer : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio)
    (population : Fin old → SignedRatio) (coupling : Fin joint → SignedRatio) :
    host.compiled.installed.Holds (Fin.addCases (Fin.addCases (Fin.addCases answer target) population) coupling) ↔
      Satisfies host.installed coupling ∧ host.OldMargin population coupling ∧ host.NewMargin target coupling := by
  change (ofClosed host.couplingRows).Holds _ ↔ _
  rw [ofClosed_iff, couplingRows, appendRows_iff, appendRows_iff, rightRows_iff, equalities_iff, equalities_iff]
  let before : Fin ((read + targetCount) + old) → SignedRatio := Fin.addCases (Fin.addCases answer target) population
  have new (i : Fin targetCount) := dot_unit ((read + targetCount) + old) ((i.natAdd read).castAdd old) before
  have old (i : Fin old) := dot_unit ((read + targetCount) + old) (i.natAdd (read + targetCount)) before
  simp only [before, Fin.addCases_left, Fin.addCases_right] at new old
  constructor
  · rintro ⟨⟨fits, targetRow⟩, originalRow⟩
    exact ⟨fits, fun i => equiv_trans (equiv_symm (old i)) (originalRow i (List.mem_finRange i)),
      fun i => equiv_trans (equiv_symm (new i)) (targetRow i (List.mem_finRange i))⟩
  · rintro ⟨fits, original, targetFits⟩
    exact ⟨⟨fits, fun i _ => equiv_trans (new i) (targetFits i)⟩,
      fun i _ => equiv_trans (old i) (original i)⟩

theorem qualifiesWith_iff (attainable : LinearFormula read)
    (observations : List (Inequality ((read + targetCount) + old)))
    (answer : Fin read → SignedRatio) (observes : (Fin old → SignedRatio) → Prop)
    (observation : ∀ target population, Satisfies observations (Fin.addCases (Fin.addCases answer target) population) ↔
      Satisfies host.original population ∧ observes population)
    (target : Fin targetCount → SignedRatio) :
    (host.compileWith attainable observations).Qualifies answer target ↔ host.ServesOn observes target := by
  have candidates : host.compiled.candidates.Holds (Fin.addCases answer target) ↔ Satisfies host.candidates target :=
    (ofClosed_iff _ _).trans (rightRows_iff _ _ _)
  have safety (population coupling) :
      host.compiled.safety.Holds (Fin.addCases (Fin.addCases (Fin.addCases answer target) population) coupling) ↔
        Satisfies host.safety coupling := (ofClosed_iff _ _).trans (rightRows_iff _ _ _)
  constructor
  · rintro ⟨fits, all⟩
    refine ⟨candidates.mp fits, fun pop prior reads => ?_⟩
    obtain ⟨same, ⟨coupling, extension⟩, safe⟩ := all pop
      ((ofClosed_iff _ _).mpr ((observation target pop).mpr ⟨prior, reads⟩))
    exact ⟨(retained_iff host answer target pop).mp same, ⟨coupling, (installed_iff host answer target pop coupling).mp extension⟩,
      fun joint admitted left right => (safety pop joint).mp (safe joint
        ((installed_iff host answer target pop joint).mpr ⟨admitted, left, right⟩))⟩
  · rintro ⟨fits, all⟩
    refine ⟨candidates.mpr fits, fun pop obs => ?_⟩
    obtain ⟨prior, reads⟩ := (observation target pop).mp ((ofClosed_iff _ _).mp obs)
    obtain ⟨same, ⟨coupling, extension⟩, safe⟩ := all pop prior reads
    refine ⟨(retained_iff host answer target pop).mpr same,
      ⟨coupling, (installed_iff host answer target pop coupling).mpr extension⟩, fun joint valid => ?_⟩
    obtain ⟨admitted, left, right⟩ := (installed_iff host answer target pop joint).mp valid
    exact (safety pop joint).mpr (safe joint admitted left right)

theorem qualifies_iff (answer : Fin read → SignedRatio) (target : Fin targetCount → SignedRatio) :
    host.compiled.Qualifies answer target ↔ host.Serves answer target :=
  host.qualifiesWith_iff _ _ answer (host.Sees answer) (fun m p =>
    (ofClosed_iff _ _).symm.trans (observation_iff host answer m p)) target

end HostDesignProblem

end Thesis.Probability.Distros.RationalLinear
