import Thesis.Examples.WholeHostPrecision
import Thesis.Probability.FiniteRecordSupport
import Thesis.Probability.Distros.RationalLinearMixture

/-!
# A native host whose worst risk is in the interior

The outside bit and downstream-unit bit both have fair marginals.
Their parity can vary with the original joint law. A marker makes
the old verdict zero. The new macro provides a fair bit, and its
verdict asks whether the bit equals the unchanged context parity.
-/

namespace Thesis.Examples.WholeHostCouplingSensitive

open Probability Probability.Distros Causality FeedForwardSCM PartialAccessSCM
open WholeHost CoupledSerialHost SharedResponse
open Thesis.Examples.WholeHostPrecision (fine coarse protocol)
open Thesis.Examples.PartialAccessReplacement (fairBit)

private def tags : Alphabet (Option Bool) :=
  ⟨FiniteWitness.ofList [none, some false, some true] (by
    intro term
    cases term with
    | none => decide
    | some bit => cases bit <;> decide) (by decide), none⟩

private def face : SerialInterface Bool Bool (Option Bool) Bool Bool Bool Bool :=
  ⟨⟨Alphabet.bool, Alphabet.bool, tags.labels, Alphabet.bool.labels, fairBit⟩,
    Alphabet.bool, Alphabet.bool, Alphabet.bool.labels⟩

private def test : Test Bool Bool (Option Bool) Bool Bool Bool Bool 1 1 :=
  ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false,
    fun tag downstream outside _ _ => tag == some (Bool.xor outside downstream)⟩

private def marker : Test Bool Bool (Option Bool) Bool Bool Bool Bool 1 1 :=
  { test with test := fun tag _ _ _ _ => tag.isSome }

def original : Base fine Bool Bool (Option Bool) Bool Bool Bool Bool 1 1 where
  ledger := ⟨[], by simp⟩
  face := face
  upstream := ⟨fun _ => .empty fine, fun _ => false, tags⟩
  downstream := ⟨Bool, fairBit, id, fun bit _ => bit⟩
  downstreamUnits := Alphabet.bool
  outsideDefault := false
  evidence := [IntervalEntry.ofExact ⟨1, .single marker, (Distro.pointMass false).record⟩]
  uniqueIds := by decide

def installed : Installation original coarse where
  port := ⟨fun _ => .empty coarse, fun _ => false, tags⟩
  Link := Bool
  links := Alphabet.bool
  old _ := (fun _ _ => (), none)
  new bit := (fun _ _ => (), some bit)
  evidence := []
  uniqueIds := by decide

def fairMacro : Distro (TaggedUnit coarse (Option Bool)) := fairBit.map installed.new

def endpoint (side : Bool) : Distro installed.Cell :=
  (fairBit.product fairBit).map (fun pair => (pair.1, pair.2, Bool.xor pair.1 side))

def interior : Distro installed.Cell :=
  (fairBit.product fairBit).map (fun pair => (pair.1, pair.2, Bool.xor pair.1 pair.2))

private def halfRate : QProb := ⟨1, 2, by decide⟩

private instance (row : MomentInterval A) (law : Distro A) : Decidable (row.LawHolds law) := by
  unfold MomentInterval.LawHolds
  infer_instance

theorem endpoint_fits (side : Bool) : installed.FixedFits fairMacro (endpoint side) := by
  apply (installed.fixedMoments_iff _ _).mp
  cases side <;> decide +kernel

theorem interior_fits : installed.FixedFits fairMacro interior := by
  exact (installed.fixedMoments_iff _ _).mp (by decide +kernel)

private def parity (cell : original.Cell) : Bool := Bool.xor cell.1 cell.2.2

private def after (cell : installed.Cell) : Bool :=
  @BEq.beq Bool inferInstance cell.2.1 (parity (installed.forget cell))

private theorem risk_as_event (old : Distro original.Cell) (law : Distro installed.Cell) :
    SignedRatio.Equiv ((installed.replay old fairMacro law).change test) (law.record.probVal after).toSignedRatio := by
  refine SignedRatio.equiv_trans (installed.replay_change old fairMacro law test) ?_
  refine SignedRatio.equiv_trans (law.rationalExpectation_congr _ _ (fun cell => ?_))
    (eventResponse_expectation law after)
  rcases cell with ⟨outside, new, downstream⟩
  cases outside <;> cases new <;> cases downstream <;> decide +kernel

/-- Every feasible coupling over either endpoint has signed change
exactly one half. Only the marginal of the macro bit is used. -/
theorem endpoint_risk (side : Bool) (law : Distro installed.Cell)
    (fits : installed.FixedFits fairMacro law)
    (projects : (installed.project law).SameLaw (installed.project (endpoint side))) :
    SignedRatio.Equiv ((installed.replay (installed.project law) fairMacro law).change test)
      halfRate.toSignedRatio := by
  let originalGood : Event original.Cell := fun cell => parity cell == side
  let good : Event installed.Cell := originalGood ∘ installed.forget
  let selected : Event (TaggedUnit coarse (Option Bool)) := fun unit => unit.2 == some side
  have certain : QProb.Equiv (law.record.probVal good) QProb.one := by
    refine QProb.equiv_trans (QProb.equiv_symm (law.map_probVal installed.forget originalGood))
      (QProb.equiv_trans (projects originalGood) ?_)
    cases side <;> decide +kernel
  have avoids := (law.record.probVal_one_iff_complement_not_positive good).mp certain
  have reports := law.probVal_congr_positive after (selected ∘ installed.macroUnit) (fun atom listed weight => by
    have sameParity : good atom.1 = true := by
      cases found : good atom.1 with
      | true => rfl
      | false =>
        exact False.elim (avoids ((FiniteProbRecord.eventMass_pos_iff_exists_atom _ _).mpr
          ⟨atom, listed, weight, by simp only [found, Bool.not_false]⟩))
    have aligned : parity (installed.forget atom.1) = side :=
      beq_iff_eq.mp (show (parity (installed.forget atom.1) == side) = true from sameParity)
    change @BEq.beq Bool inferInstance atom.1.2.1 (parity (installed.forget atom.1)) =
      @BEq.beq (Option Bool) inferInstance (some atom.1.2.1) (some side)
    rw [aligned]
    rfl)
  have fair : QProb.Equiv (fairMacro.record.probVal selected) halfRate := by
    cases side <;> decide +kernel
  exact SignedRatio.equiv_trans (risk_as_event (installed.project law) law)
    (QProb.toSignedRatio_congr (QProb.equiv_trans reports (QProb.equiv_trans
      (QProb.equiv_symm (law.map_probVal installed.macroUnit selected))
      (QProb.equiv_trans (fits.2 selected) fair))))

theorem interior_violates :
    ¬ Within halfRate ((installed.replay (installed.project interior) fairMacro interior).change test) := by
  have atOne := SignedRatio.equiv_trans (risk_as_event (installed.project interior) interior)
    (show SignedRatio.Equiv (interior.record.probVal after).toSignedRatio SignedRatio.one from by decide +kernel)
  intro safe
  exact (show ¬ SignedRatio.LE SignedRatio.one halfRate.toSignedRatio from by decide)
    ((SignedRatio.le_congr atOne (SignedRatio.equiv_refl _)).mp safe.2)

/-- The unit-valued retained assignments place no restriction on the
unrecorded context parity. All compatible populations keep the same
declared retained laws under this macro. -/
theorem retained (old : Distro original.Cell) :
    ObservationDesign.Matches installed protocol fairMacro old := by
  intro comparison _ event
  let state : coarse.Assignment := fun _ => ()
  have unique (other : coarse.Assignment) : other = state := by
    funext node
    cases other node
    rfl
  cases value : event state with
  | false =>
    have empty : event = bottomEvent := funext (fun x => by rw [unique x]; exact value)
    rw [empty]
    exact QProb.equiv_trans
      ((installed.macroModel fairMacro).interventionalDist comparison.2.value).probVal_false
      (QProb.equiv_symm (original.retainedLaw protocol old comparison.1).probVal_false)
  | true =>
    have full : event = topEvent := funext (fun x => by rw [unique x]; exact value)
    rw [full]
    exact QProb.equiv_trans
      ((installed.macroModel fairMacro).interventionalDist comparison.2.value).normalization
      (QProb.equiv_symm (original.retainedLaw protocol old comparison.1).normalization)

open RationalLinear SignedRatio in
private def hullMap (i : Fin original.problem.cells.length) (j : Fin 2) : Int :=
  let cell := original.problem.cells.getD i.val original.problem.default
  if !cell.2.1.2.isSome && (parity cell == (j.val == 1)) then 1 else 0

open RationalLinear SignedRatio in
private def hullRows : List (Inequality original.problem.cells.length) :=
  (imageRows (simplexRows 2) hullMap).map (fun row =>
    ⟨fun i => 2 * row.coefficients i, row.bound⟩)

open RationalLinear SignedRatio in
private def coverCheck : ContainmentCheck original.problem.rows hullRows :=
  checkContainment original.problem.rows hullRows

open RationalLinear SignedRatio in
private theorem hull_scale (values : Fin original.problem.cells.length → SignedRatio)
    (fits : Satisfies hullRows values) :
    Satisfies (imageRows (simplexRows 2) hullMap) (fun i => scaleInt 2 (values i)) := by
  intro row listed
  have padded := fits _ (List.mem_map_of_mem listed)
  have common := dot_scale_coefficients _ 2 row.coefficients values
  have rescaled := dot_mul_values _ row.coefficients values ⟨2, 1, by decide⟩
  exact (le_congr (equiv_trans common (equiv_symm rescaled)) (equiv_refl _)).mp padded

open RationalLinear SignedRatio in
private def endpointMasses (j : Fin 2) : Fin original.problem.cells.length → SignedRatio :=
  original.masses (installed.project (endpoint (j.val == 1)))

open RationalLinear SignedRatio in
private theorem hull_endpoints (i : Fin original.problem.cells.length) (j : Fin 2) :
    Equiv (scaleInt (hullMap i j) one) (scaleInt 2 (endpointMasses j i)) := by
  revert i j
  decide +kernel

open RationalLinear SignedRatio in
private theorem hull_mix (weights : Fin 2 → SignedRatio) (i : Fin original.problem.cells.length) :
    Equiv (dot 2 (hullMap i) weights) (scaleInt 2 (blend (indexedTerms endpointMasses weights) i)) := by
  let twice : SignedRatio := ⟨2, 1, by decide⟩
  let terms := fun j => mul (weights j) (endpointMasses j i)
  have normalized : Equiv (scaleInt 2 (blend (indexedTerms endpointMasses weights) i))
      (listSum ((List.finRange 2).map (fun j => mul twice (terms j)))) := by
    simpa only [blend, indexedTerms, terms, twice, scaleInt, List.map_map, Function.comp_def] using
      mul_listSum twice ((List.finRange 2).map terms)
  refine equiv_trans (dot_sum 2 (hullMap i) weights) (equiv_trans ?_ (equiv_symm normalized))
  apply listSum_map_congr
  intro j
  let coefficient : SignedRatio := ⟨hullMap i j, 1, by decide⟩
  have weighted : Equiv (scaleInt (hullMap i j) (weights j)) (mul (weights j) (scaleInt (hullMap i j) one)) :=
    equiv_trans (mul_comm coefficient _) (mul_congr (equiv_refl _) (equiv_symm (mul_one coefficient)))
  exact equiv_trans weighted (equiv_trans (mul_congr (equiv_refl _) (hull_endpoints i j))
    (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans
      (mul_congr (mul_comm _ _) (equiv_refl _)) (mul_assoc _ _ _))))

open RationalLinear SignedRatio in
private theorem cancelTwice {x y : SignedRatio} (same : Equiv (scaleInt 2 x) (scaleInt 2 y)) : Equiv x y := by
  refine equiv_of_le_of_le ((scaleInt_le_iff 2 (by decide) _ _).mp ?_)
    ((scaleInt_le_iff 2 (by decide) _ _).mp ?_)
  · exact (le_congr same (equiv_refl _)).mpr (le_refl _)
  · exact (le_congr (equiv_refl _) same).mpr (le_refl _)

open RationalLinear SignedRatio in
/-- The finite hull check covers every compatible original response law.
The doubled cell masses are the image of the two weights. The two
columns are the distinct endpoint populations of this segment. -/
def checkedDecomposition : Option
    (∀ values, Satisfies original.problem.rows values →
      {weights : Fin 2 → SignedRatio // Simplex weights ∧ ∀ i,
        Equiv (values i) (blend (indexedTerms endpointMasses weights) i)}) :=
  match coverCheck with
  | .excluded .. => none
  | .included cover =>
    some (fun values fits =>
      let found := liftImage (simplexRows 2) hullMap _ (hull_scale values (cover values fits))
      ⟨found.val, (satisfies_simplex_iff _ _).mp found.property.1, fun i =>
        cancelTwice (equiv_trans (found.property.2 i) (hull_mix found.val i))⟩)

#guard checkedDecomposition.isSome

open RationalLinear SignedRatio in
theorem interior_is_midpoint (i : Fin original.problem.cells.length) :
    Equiv (original.masses (installed.project interior) i)
      (blend (indexedTerms endpointMasses (fun _ => halfRate.toSignedRatio)) i) := by
  have image : ∀ i : Fin original.problem.cells.length,
      Equiv (scaleInt 2 (original.masses (installed.project interior) i))
        (dot 2 (hullMap i) (fun _ => halfRate.toSignedRatio)) := by decide +kernel
  exact cancelTwice (equiv_trans (image i) (hull_mix _ i))

end Thesis.Examples.WholeHostCouplingSensitive
