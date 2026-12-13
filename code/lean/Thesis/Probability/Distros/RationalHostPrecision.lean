import Thesis.Probability.Distros.RationalHostBands
import Thesis.Probability.Distros.RationalLinearFibres

/-!
# Parametric precision for common macro synthesis

Keep the radius as the first free variable of the original design
elimination. The remaining free coordinates are report centers. Their
constraints describe the declared report space and are independent of
whether the center itself is attainable.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio LinearFormula

variable {read targetCount old joint : Nat}

structure HostPrecisionProblem (read targetCount old joint : Nat) where
  host : HostDesignProblem read targetCount old joint
  centerRows : List (Inequality read)

namespace HostPrecisionProblem

open HostDesignProblem (appendRows_iff rightRows_iff)

variable (problem : HostPrecisionProblem read targetCount old joint)

def Radius (radius : SignedRatio) : Prop := LE zero radius ∧ LE radius one

def Passes (radius : SignedRatio) : Prop :=
  ∀ center, Satisfies problem.centerRows center →
    (∃ point, Satisfies problem.host.original point ∧ problem.host.InBand center (fun _ => radius) point) →
    ∃ target, problem.host.ServesOn (problem.host.InBand center (fun _ => radius)) target

private def unit (index : Fin n) : Fin n → Int := fun i => if i = index then 1 else 0

private def signed (upper : Bool) (x : SignedRatio) : SignedRatio := if upper then x else neg x

private def signedRow (upper : Bool) (row : Fin n → Int) : Fin n → Int :=
  fun i => if upper then row i else -row i

private theorem dot_signed (upper : Bool) (row : Fin n → Int) (point : Fin n → SignedRatio) :
    Equiv (dot n (signedRow upper row) point) (signed upper (dot n row point)) := by
  cases upper
  · exact dot_neg_coefficients _ _ _
  · exact equiv_refl _

private def bandRow (readRow : Fin old → Int) (i : Fin read) (upper : Bool) (padding : Nat) :
    Inequality (((1 + read) + padding) + old) :=
  ⟨Fin.addCases
    (Fin.addCases (Fin.addCases (fun _ : Fin 1 => -1) (fun j => -(signedRow upper (unit i) j)))
      (fun _ : Fin padding => 0))
    (signedRow upper readRow), zero⟩

private theorem bandRow_iff (readRow : Fin old → Int) (i : Fin read) (upper : Bool)
    (radius : Fin 1 → SignedRatio) (center : Fin read → SignedRatio) (rest : Fin padding → SignedRatio)
    (population : Fin old → SignedRatio) :
    (bandRow readRow i upper padding).Holds (Fin.addCases (Fin.addCases (Fin.addCases radius center) rest) population) ↔
      LE (signed upper (dot old readRow population)) (add (signed upper (center i)) (radius 0)) := by
  let centerRow : Fin read → Int := fun j => -(signedRow upper (unit i) j)
  let headRow : Fin (1 + read) → Int := Fin.addCases (fun _ : Fin 1 => -1) centerRow
  let before : Fin ((1 + read) + padding) → SignedRatio := Fin.addCases (Fin.addCases radius center) rest
  let joined : Fin (((1 + read) + padding) + old) → SignedRatio := Fin.addCases before population
  have centerSigned : Equiv (signed upper (dot read (unit i) center)) (signed upper (center i)) := by
    cases upper
    · exact neg_congr (dot_unit _ i center)
    · exact dot_unit _ i center
  have centerValue := equiv_trans (dot_neg_coefficients _ (signedRow upper (unit i)) center)
    (neg_congr (equiv_trans (dot_signed upper (unit i) center) centerSigned))
  have radiusValue : Equiv (dot 1 (fun _ => -1) radius) (neg (radius 0)) := by
    have same : (fun _ : Fin 1 => (-1 : Int)) = (fun i => if i = 0 then -1 else 0) := by
      funext i
      have atZero : i = 0 := Fin.ext (by have bound := i.isLt; omega)
      rw [atZero, if_pos rfl]
    rw [same]
    exact dot_negative_unit 1 0 radius
  have headValue := dot_blocks (fun _ : Fin 1 => -1) centerRow (Fin.addCases radius center)
  simp only [Fin.addCases_left, Fin.addCases_right] at headValue
  have beforeValue := dot_leftBlock padding headRow before
  simp only [before, Fin.addCases_left] at beforeValue
  have wholeValue := dot_blocks (Fin.addCases headRow (fun _ : Fin padding => 0))
    (signedRow upper readRow) joined
  simp only [joined, Fin.addCases_left, Fin.addCases_right] at wholeValue
  have value := equiv_trans wholeValue (add_congr (dot_signed upper readRow population)
    (equiv_trans (equiv_trans beforeValue headValue)
      (equiv_trans (add_congr centerValue radiusValue) (equiv_symm (neg_add _ _)))))
  exact (le_congr value (equiv_refl _)).trans (sub_le_zero_iff _ _)

private def observations : List (Inequality (((1 + read) + targetCount) + old)) :=
  problem.host.original.map (Inequality.rightBlock ((1 + read) + targetCount)) ++
    (List.finRange read).flatMap (fun i =>
      [bandRow (problem.host.readings i) i true targetCount, bandRow (problem.host.readings i) i false targetCount])

private theorem observations_iff (radius : Fin 1 → SignedRatio) (center : Fin read → SignedRatio)
    (target : Fin targetCount → SignedRatio) (population : Fin old → SignedRatio) :
    Satisfies problem.observations (Fin.addCases (Fin.addCases (Fin.addCases radius center) target) population) ↔
      Satisfies problem.host.original population ∧ problem.host.InBand center (fun _ => radius 0) population := by
  rw [observations, appendRows_iff, rightRows_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro rows i
    exact ⟨(bandRow_iff _ i true _ _ _ _).mp (rows _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_self ..⟩)),
      (bandRow_iff _ i false _ _ _ _).mp (rows _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))⟩
  · intro inside row listed
    obtain ⟨i, _, generated⟩ := List.mem_flatMap.mp listed
    rcases List.mem_cons.mp generated with rfl | later
    · exact (bandRow_iff _ i true _ _ _ _).mpr (inside i).1
    · cases List.mem_singleton.mp later
      exact (bandRow_iff _ i false _ _ _ _).mpr (inside i).2

private def padded : HostDesignProblem (1 + read) targetCount old joint where
  toParametricInstallation := problem.host.toParametricInstallation
  readings := fun _ _ => 0
  retainedRows := problem.host.retainedRows

private def centerDomain : LinearFormula (1 + read) :=
  ofClosed (problem.centerRows.map (Inequality.rightBlock 1))

private def attainable : LinearFormula (1 + read) :=
  problem.centerDomain.intersection
    (existsSuffix _ targetCount (existsSuffix _ old (ofClosed problem.observations)))

def compiled : ExperimentDesignProblem (1 + read) targetCount old joint :=
  problem.padded.compileWith problem.attainable problem.observations

/-- Report simplexes constrain the inner partitions. Attainability is
still checked on the outer report domain, including off-image centers. -/
def lazyObstructions : LinearFormula (1 + read) :=
  problem.compiled.lazyObstructions problem.centerDomain

theorem lazyObstructions_iff (point : Fin (1 + read) → SignedRatio) :
    problem.lazyObstructions.Holds point ↔ problem.compiled.obstructions.Holds point :=
  problem.compiled.lazyObstructions_iff problem.centerDomain
    (fun p fits => ((intersection_iff _ _ p).mp fits).1) point

theorem attainable_iff (radius : Fin 1 → SignedRatio) (center : Fin read → SignedRatio) :
    problem.compiled.attainable.Holds (Fin.addCases radius center) ↔
      Satisfies problem.centerRows center ∧
        ∃ point, Satisfies problem.host.original point ∧ problem.host.InBand center (fun _ => radius 0) point := by
  change problem.attainable.Holds _ ↔ _
  rw [attainable, intersection_iff, centerDomain, ofClosed_iff, rightRows_iff, existsSuffix_addCases]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, fits⟩
    obtain ⟨point, holds⟩ := (existsSuffix_addCases _ _ _ _).mp fits
    exact ⟨point, (problem.observations_iff _ _ _ _).mp ((ofClosed_iff _ _).mp holds)⟩
  · rintro ⟨point, fits⟩
    exact ⟨fun _ => zero, (existsSuffix_addCases _ _ _ _).mpr
      ⟨point, (ofClosed_iff _ _).mpr ((problem.observations_iff _ _ _ _).mpr fits)⟩⟩

theorem qualifies_iff (radius : Fin 1 → SignedRatio) (center : Fin read → SignedRatio)
    (target : Fin targetCount → SignedRatio) :
    problem.compiled.Qualifies (Fin.addCases radius center) target ↔
      problem.host.ServesOn (problem.host.InBand center (fun _ => radius 0)) target :=
  problem.padded.qualifiesWith_iff _ _ _ _ (problem.observations_iff radius center) target

/-- Rejecting a radius returns an actual compatible report center and
excludes all common macros for that center. -/
inductive RadiusCheck (radius : SignedRatio) where
  | passes (all : problem.Passes radius)
  | fails (center : Fin read → SignedRatio) (valid : Satisfies problem.centerRows center)
      (witness : Fin old → SignedRatio) (fits : Satisfies problem.host.original witness)
      (reads : problem.host.InBand center (fun _ => radius) witness)
      (excludes : ∀ target, ¬ problem.host.ServesOn (problem.host.InBand center (fun _ => radius)) target)

/-- Slice any equivalent obstruction formula, reusing the checked
projection across radius queries. Semantic equivalence allows a
different partition of the same reports. -/
def checkRadiusUsing (obstructions : LinearFormula (1 + read))
    (same : ∀ point, obstructions.Holds point ↔ problem.compiled.obstructions.Holds point)
    (radius : SignedRatio) : problem.RadiusCheck radius :=
  match (obstructions.fibre (fun _ : Fin 1 => radius)).check with
  | .feasible center member => by
    obtain ⟨admitted, excludes⟩ := (problem.compiled.obstructions_iff _).mp
      ((same _).mp ((LinearFormula.fibre_iff _ _ _).mp member))
    have compatible := (problem.attainable_iff _ center).mp admitted
    let rows := problem.host.original ++ problem.host.bandRows center (fun _ => radius)
    have rowsIff (p : Fin old → SignedRatio) : Satisfies rows p ↔
        Satisfies problem.host.original p ∧ problem.host.InBand center (fun _ => radius) p :=
      (appendRows_iff _ _ _).trans (and_congr Iff.rfl (problem.host.bandRows_iff _ _ _))
    match (ofClosed rows).check with
    | .feasible witness holds =>
      have fits := (rowsIff witness).mp ((ofClosed_iff _ _).mp holds)
      exact .fails center compatible.1 witness fits.1 fits.2
        (fun m serves => excludes m ((problem.qualifies_iff _ _ _).mpr serves))
    | .excluded impossible =>
      exact False.elim (by
        obtain ⟨witness, fits⟩ := compatible.2
        exact impossible witness ((ofClosed_iff _ _).mpr ((rowsIff witness).mpr fits)))
  | .excluded noObstruction => .passes (fun center valid fits => by
    have qualifies : (existsSuffix _ targetCount problem.compiled.qualifiesFormula).Holds
        (Fin.addCases (fun _ : Fin 1 => radius) center) := by
      by_cases good : (existsSuffix _ targetCount problem.compiled.qualifiesFormula).Holds
        (Fin.addCases (fun _ : Fin 1 => radius) center)
      · exact good
      · exact False.elim (noObstruction center ((LinearFormula.fibre_iff _ _ _).mpr
          ((same _).mpr ((problem.compiled.obstructions_iff _).mpr ⟨(problem.attainable_iff _ _).mpr ⟨valid, fits⟩,
            fun target qualifies => good ((existsSuffix_addCases _ _ _ _).mpr
              ⟨target, (problem.compiled.qualifies_iff _ _).mpr qualifies⟩)⟩))))
    obtain ⟨target, member⟩ := (existsSuffix_addCases _ _ _ _).mp qualifies
    exact ⟨target, (problem.qualifies_iff _ _ _).mp ((problem.compiled.qualifies_iff _ _).mp member)⟩)

def checkRadiusOn (obstructions : LinearFormula (1 + read))
    (same : obstructions = problem.compiled.obstructions) (radius : SignedRatio) : problem.RadiusCheck radius :=
  problem.checkRadiusUsing obstructions (fun _ => same ▸ Iff.rfl) radius

def checkRadius (radius : SignedRatio) : problem.RadiusCheck radius :=
  problem.checkRadiusOn problem.compiled.obstructions rfl radius

/-- Check one radius using the same obstruction partition as the lazy
threshold search. Its failing branch retains a compatible old law. -/
def checkRadiusLazy (radius : SignedRatio) : problem.RadiusCheck radius :=
  problem.checkRadiusUsing problem.lazyObstructions problem.lazyObstructions_iff radius

theorem passes_mono {small large : SignedRatio} (order : LE small large)
    (passes : problem.Passes large) : problem.Passes small := by
  intro center allowed fits
  obtain ⟨point, fit, inBand⟩ := fits
  obtain ⟨target, fitsTarget, extendsTarget⟩ := passes center allowed
    ⟨point, fit, HostDesignProblem.InBand.widen _ inBand (fun _ => order)⟩
  exact ⟨target, fitsTarget, fun p accepted inside =>
    extendsTarget p accepted (HostDesignProblem.InBand.widen _ inside (fun _ => order))⟩

theorem passes_zero (exactCenters : ∀ center, problem.host.compiled.attainable.Holds center →
    Satisfies problem.centerRows center) :
    problem.Passes zero ↔ ∀ center, problem.host.compiled.attainable.Holds center →
      ∃ target, problem.host.compiled.Qualifies center target := by
  have band (center target) : problem.host.ServesOn (problem.host.InBand center (fun _ => zero)) target ↔
      problem.host.Serves center target := by
    unfold HostDesignProblem.Serves HostDesignProblem.ServesOn
    simp only [HostDesignProblem.inBand_zero]
  constructor
  · intro passes center attainable
    obtain ⟨p, fits, sees⟩ := (problem.host.attainable_iff _).mp attainable
    obtain ⟨target, serves⟩ := passes center (exactCenters center attainable)
      ⟨p, fits, (problem.host.inBand_zero _ _).mpr sees⟩
    exact ⟨target, (problem.host.qualifies_iff _ _).mpr ((band _ _).mp serves)⟩
  · rintro passes center _ ⟨p, fits, inside⟩
    obtain ⟨target, qualifies⟩ := passes center ((problem.host.attainable_iff _).mpr
      ⟨p, fits, (problem.host.inBand_zero _ _).mp inside⟩)
    exact ⟨target, (band _ _).mpr ((problem.host.qualifies_iff _ _).mp qualifies)⟩

/-- Synthesis specializes the qualifying formula to the reported center.
For a certified radius and compatible center, the solver must return a
macro. No population is chosen as a stand-in for the band. -/
inductive Synthesis (radius : SignedRatio) (center : Fin read → SignedRatio) where
  | serves (target : Fin targetCount → SignedRatio)
      (certificate : problem.host.ServesOn (problem.host.InBand center (fun _ => radius)) target)
  | excludes (refutes : ∀ target, ¬ problem.host.ServesOn (problem.host.InBand center (fun _ => radius)) target)

def synthesize (radius : SignedRatio) (center : Fin read → SignedRatio) : problem.Synthesis radius center :=
  let parameters : Fin (1 + read) → SignedRatio := Fin.addCases (fun _ : Fin 1 => radius) center
  let formula := problem.compiled.qualifiesFormula
  have meaning (target : Fin targetCount → SignedRatio) :
      (formula.fibre parameters).Holds target ↔
        problem.host.ServesOn (problem.host.InBand center (fun _ => radius)) target :=
    (LinearFormula.fibre_iff formula parameters target).trans
      ((problem.compiled.qualifies_iff parameters target).trans
        (problem.qualifies_iff (fun _ => radius) center target))
  match (formula.fibre parameters).check with
  | .feasible target member => .serves target ((meaning target).mp member)
  | .excluded impossible => .excludes (fun target serves => impossible target ((meaning target).mpr serves))

end HostPrecisionProblem

end Thesis.Probability.Distros.RationalLinear
