import Thesis.CausalTransport.NativeBlockMacroSynthesis
import Thesis.Probability.Distros.PointMass
import Thesis.Probability.RationalApproximation
import Thesis.Probability.Distros.TotalVariation

/-!
The uniform block error is the supremum of the changes of Boolean
events in the block readout, equivalently finite total variation.
For each such event only two fine-side optimizations are needed.
Their endpoints are attained. The macro constraints put one common
radius on the two directed errors, keeping all macro response weights
in a single rational linear system.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {actions outcomes : Nat}

def EventClose (radius p q : SignedRatio) : Prop :=
  SignedRatio.LE p (SignedRatio.add q radius) ∧ SignedRatio.LE q (SignedRatio.add p radius)

theorem eventClose_congr {radius p p' q q' : SignedRatio}
    (left : SignedRatio.Equiv p p') (right : SignedRatio.Equiv q q') :
    EventClose radius p q ↔ EventClose radius p' q' :=
  and_congr (SignedRatio.le_congr left (SignedRatio.add_congr right (SignedRatio.equiv_refl _)))
    (SignedRatio.le_congr right (SignedRatio.add_congr left (SignedRatio.equiv_refl _)))

/-- Both directed differences of every event in every legal block are
bounded. The event characterization avoids any choice of a support grid
in the externally stated guarantee. -/
def BlockClose (reuse : Fin actions → Bool) (depth : Nat) (radius : SignedRatio)
    (left right : Distro (Responses actions outcomes)) : Prop :=
  ∀ order ∈ blockOrders reuse depth, ∀ event,
    EventClose radius ((blockLaw left order).record.probVal event).toSignedRatio
      ((blockLaw right order).record.probVal event).toSignedRatio

theorem blockClose_zero_iff {reuse : Fin actions → Bool} {depth : Nat}
    {left right : Distro (Responses actions outcomes)} :
    BlockClose reuse depth SignedRatio.zero left right ↔ BlockAgreement reuse depth left right := by
  rw [blockAgreement_iff_laws]
  constructor
  · intro close order listed event
    have two := close order listed event
    exact (QProb.toSignedRatio_equiv_iff _ _).mp (SignedRatio.equiv_of_le_of_le
      ((SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.add_zero _)).mp two.1)
      ((SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.add_zero _)).mp two.2))
  · intro equal order listed event
    have same := QProb.toSignedRatio_congr (equal order listed event)
    exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_symm same)
        (SignedRatio.equiv_symm (SignedRatio.add_zero _))).mp (SignedRatio.le_refl _),
      (SignedRatio.le_congr same (SignedRatio.equiv_symm (SignedRatio.add_zero _))).mp (SignedRatio.le_refl _)⟩

/-- The event objective is exactly total variation on any full support
grid for each measured block. No choice of grid affects certification. -/
theorem blockClose_iff_totalVariation (reuse : Fin actions → Bool) (depth : Nat) (radius : SignedRatio)
    (left right : Distro (Responses actions outcomes))
    (grid : List (Fin actions) → EntropyGrid (Readings actions outcomes))
    (coversLeft : ∀ order, (blockLaw left order).AlmostSurely (fun r => r ∈ (grid order).cells))
    (coversRight : ∀ order, (blockLaw right order).AlmostSurely (fun r => r ∈ (grid order).cells)) :
    BlockClose reuse depth radius left right ↔ ∀ order ∈ blockOrders reuse depth,
      SignedRatio.LE ((blockLaw left order).totalVariation (blockLaw right order) (grid order)).toSignedRatio radius := by
  constructor
  · intro close order legal
    let l := blockLaw left order
    let r := blockLaw right order
    let v := l.totalVariation r (grid order)
    let e := l.variationEvent r
    let mass := (r.record.probVal e).toSignedRatio
    have attaining := QProb.toSignedRatio_congr
      (l.totalVariation_attained r (grid order) (coversLeft order) (coversRight order))
    rw [QProb.toSignedRatio_add] at attaining
    have bound := (close order legal e).1
    have addBound := (SignedRatio.le_congr
      (SignedRatio.equiv_trans attaining (SignedRatio.add_comm _ _))
      (SignedRatio.add_comm mass radius)).mp bound
    exact (SignedRatio.add_le_add_right_iff v.toSignedRatio radius mass).mp addBound
  · intro bounded order legal event
    let l := blockLaw left order
    let r := blockLaw right order
    let v := l.totalVariation r (grid order)
    have estimate := l.event_change_le_totalVariation r (grid order) (coversLeft order) (coversRight order) event
    have first := (SignedRatio.toSignedRatio_le_iff _ _).mpr estimate.1
    have second := (SignedRatio.toSignedRatio_le_iff _ _).mpr estimate.2
    rw [QProb.toSignedRatio_add] at first second
    exact ⟨SignedRatio.le_trans first (SignedRatio.add_le_add (SignedRatio.le_refl _) (bounded order legal)),
      SignedRatio.le_trans second (SignedRatio.add_le_add (SignedRatio.le_refl _) (bounded order legal))⟩

private def subsets : List X → List (List X)
  | [] => [[]]
  | x :: tail => subsets tail ++ (subsets tail).map (List.cons x)

private theorem filter_in_subsets (cells : List X) (event : Event X) :
    cells.filter event ∈ subsets cells := by
  induction cells with
  | nil => exact List.mem_cons_self
  | cons x tail ih =>
      cases selected : event x
      · simpa only [List.filter_cons, selected, Bool.false_eq_true, if_false, subsets] using
          List.mem_append_left ((subsets tail).map (List.cons x)) ih
      · simpa only [List.filter_cons, selected, if_true, subsets] using
          List.mem_append_right (subsets tail) (List.mem_map_of_mem (f := List.cons x) ih)

namespace BlockLedger
open RationalLinear

variable {A : Type u} {S : ObservedSignature.{0}}
variable (ledger : BlockLedger A S actions outcomes)

def WithinForAll (radius : SignedRatio) (model : ExactModel S) : Prop :=
  ∀ μ, ledger.admits μ →
    BlockClose ledger.macroMenu.reuse ledger.depth radius
      (μ.map ledger.fineRead) (ledger.macroMenu.responseLaw model)

private abbrev Test (actions outcomes : Nat) := List (Fin actions) × List (Readings actions outcomes)

private def tests : List (Test actions outcomes) :=
  (blockOrders ledger.macroMenu.reuse ledger.depth).flatMap fun order =>
    (subsets (blockReadings outcomes order)).map (fun cells => (order, cells))

private def testEvent (test : Test actions outcomes) : Event (Responses actions outcomes) :=
  fun responses => membershipEvent test.2 (readBlock test.1 responses)

private theorem test_on_filter (order : List (Fin actions)) (event : Event (Readings actions outcomes))
    (responses : Responses actions outcomes) :
    testEvent (order, (blockReadings outcomes order).filter event) responses = event (readBlock order responses) := by
  have present : readBlock order responses ∈ blockReadings outcomes order := by
    have complete := blockReadings_complete (readBlock order responses)
    rw [readBlock_order] at complete
    exact complete
  apply Bool.eq_iff_iff.mpr
  simp only [testEvent, membershipEvent, decide_eq_true_eq, List.mem_filter, present, true_and]

private def fineTest (test : Test actions outcomes) : Event A :=
  fun a => testEvent test (ledger.fineRead a)

private def macroTest (test : Test actions outcomes) : Event (SharedResponse.Table S) :=
  fun a => testEvent test (ledger.macroRead a)

private def fineValue (μ : Distro A) (test : Test actions outcomes) : SignedRatio :=
  (μ.record.probVal (ledger.fineTest test)).toSignedRatio

private def macroValue (law : Distro (SharedResponse.Table S)) (test : Test actions outcomes) : SignedRatio :=
  (law.record.probVal (ledger.macroTest test)).toSignedRatio

private theorem close_iff_tests (μ : Distro A) (law : Distro (SharedResponse.Table S))
    (radius : SignedRatio) :
    BlockClose ledger.macroMenu.reuse ledger.depth radius (μ.map ledger.fineRead) (law.map ledger.macroRead) ↔
      ∀ test ∈ ledger.tests, EventClose radius (ledger.fineValue μ test) (ledger.macroValue law test) := by
  have fine (order : List (Fin actions)) (event : Event (Readings actions outcomes)) :
      QProb.Equiv ((blockLaw (μ.map ledger.fineRead) order).record.probVal event)
        (μ.record.probVal (fun unit => event (readBlock order (ledger.fineRead unit)))) :=
    QProb.equiv_trans ((μ.map ledger.fineRead).map_probVal _ _) (μ.map_probVal _ _)
  have coarse (order : List (Fin actions)) (event : Event (Readings actions outcomes)) :
      QProb.Equiv ((blockLaw (law.map ledger.macroRead) order).record.probVal event)
        (law.record.probVal (fun unit => event (readBlock order (ledger.macroRead unit)))) :=
    QProb.equiv_trans ((law.map ledger.macroRead).map_probVal _ _) (law.map_probVal _ _)
  constructor
  · intro agrees test member
    obtain ⟨order, legal, subset⟩ := List.mem_flatMap.mp member
    obtain ⟨cells, _, rfl⟩ := List.mem_map.mp subset
    exact (eventClose_congr (QProb.toSignedRatio_congr (fine order (membershipEvent cells)))
      (QProb.toSignedRatio_congr (coarse order (membershipEvent cells)))).mp (agrees order legal _)
  · intro agrees order legal event
    let cells := (blockReadings outcomes order).filter event
    have contained : (order, cells) ∈ ledger.tests :=
      List.mem_flatMap.mpr ⟨order, legal, List.mem_map_of_mem (filter_in_subsets _ _)⟩
    have f := QProb.equiv_trans (fine order event)
      (μ.record.probVal_congr _ _ (fun unit => (test_on_filter order event (ledger.fineRead unit)).symm))
    have m := QProb.equiv_trans (coarse order event)
      (law.record.probVal_congr _ _ (fun unit => (test_on_filter order event (ledger.macroRead unit)).symm))
    exact (eventClose_congr (QProb.toSignedRatio_congr f) (QProb.toSignedRatio_congr m)).mpr (agrees _ contained)

private abbrev macroSimplex (S : ObservedSignature.{0}) := macroProblem (S := S) []

private def bandRows [DecidableEq A] (reference : ledger.evidence.CompatibleLaw)
    (test : Test actions outcomes) : List (Inequality ((macroSimplex S).cells.length + 1)) :=
  let bounds := ledger.sharpEvent reference (ledger.fineTest test)
  let c := (macroSimplex S).objectiveCoefficients (eventResponse (ledger.macroTest test))
  [⟨prepend (-1) c, bounds.lower⟩, ⟨prepend (-1) (fun i => -c i), SignedRatio.neg bounds.upper⟩]

private theorem bandRows_iff [DecidableEq A] (reference : ledger.evidence.CompatibleLaw)
    (test : Test actions outcomes) (values : Fin ((macroSimplex S).cells.length + 1) → SignedRatio)
    (law : Distro (SharedResponse.Table S))
    (agrees : SignedRatio.Equiv (dot (macroSimplex S).cells.length
      ((macroSimplex S).objectiveCoefficients (eventResponse (ledger.macroTest test))) (fun i => values i.succ))
      (ledger.macroValue law test)) :
    Satisfies (ledger.bandRows reference test) values ↔
      ∀ μ, ledger.admits μ → EventClose (values 0) (ledger.fineValue μ test) (ledger.macroValue law test) := by
  let c := (macroSimplex S).objectiveCoefficients (eventResponse (ledger.macroTest test))
  let sharp := ledger.sharpEvent reference (ledger.fineTest test)
  let m := ledger.macroValue law test
  let r := values 0
  have low : (⟨prepend (-1) c, sharp.lower⟩ : Inequality _).Holds values ↔
      SignedRatio.LE m (SignedRatio.add sharp.lower r) := by
    refine (SignedRatio.le_congr (SignedRatio.equiv_trans (dot_prepend (-1) c values)
      (SignedRatio.equiv_trans (SignedRatio.add_congr (minus_one_scaleInt _) agrees)
        (SignedRatio.add_comm _ _))) (SignedRatio.equiv_refl _)).trans ?_
    exact SignedRatio.sub_le_iff_le_add m r sharp.lower
  have high : (⟨prepend (-1) (fun i => -c i), SignedRatio.neg sharp.upper⟩ : Inequality _).Holds values ↔
      SignedRatio.LE sharp.upper (SignedRatio.add m r) := by
    refine (SignedRatio.le_congr (SignedRatio.equiv_trans (dot_prepend (-1) _ values)
      (SignedRatio.equiv_trans (SignedRatio.add_congr (minus_one_scaleInt _)
        (SignedRatio.equiv_trans (dot_neg_coefficients _ c _) (SignedRatio.neg_congr agrees)))
        (SignedRatio.equiv_symm (SignedRatio.neg_add r m)))) (SignedRatio.equiv_refl _)).trans ?_
    exact (SignedRatio.neg_le_neg_iff _ _).trans
      (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.add_comm _ _))
  constructor
  · intro valid μ admitted
    have all := sharp.event_bounds μ admitted.1 admitted.2
    exact ⟨SignedRatio.le_trans all.2 (high.mp (valid _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      SignedRatio.le_trans (low.mp (valid _ List.mem_cons_self))
        (SignedRatio.add_le_add all.1 (SignedRatio.le_refl _))⟩
  · intro every row member
    rcases List.mem_cons.mp member with same | last
    · cases same
      apply low.mpr
      exact (eventClose_congr sharp.event_lower_attained (SignedRatio.equiv_refl _)).mp
        (every sharp.lowerLaw.distro ⟨sharp.lowerLaw.support, sharp.lowerLaw.moments⟩) |>.2
    · have same := List.mem_singleton.mp last
      cases same
      apply high.mpr
      exact (eventClose_congr sharp.event_upper_attained (SignedRatio.equiv_refl _)).mp
        (every sharp.upperLaw.distro ⟨sharp.upperLaw.support, sharp.upperLaw.moments⟩) |>.1

private def minimaxRows [DecidableEq A] (reference : ledger.evidence.CompatibleLaw) :
    List (Inequality ((macroSimplex S).cells.length + 1)) :=
  headRow _ (-1) (SignedRatio.neg SignedRatio.zero) :: headRow _ 1 SignedRatio.one ::
    ((macroSimplex S).rows.map Inequality.weaken ++ ledger.tests.flatMap (ledger.bandRows reference))

private theorem minimaxRows_iff [DecidableEq A] (reference : ledger.evidence.CompatibleLaw)
    (values : Fin ((macroSimplex S).cells.length + 1) → SignedRatio)
    (law : Distro (SharedResponse.Table S))
    (agrees : ∀ test, SignedRatio.Equiv (dot (macroSimplex S).cells.length
      ((macroSimplex S).objectiveCoefficients (eventResponse (ledger.macroTest test))) (fun i => values i.succ))
      (ledger.macroValue law test)) :
    Satisfies (ledger.minimaxRows reference) values ↔
      SignedRatio.LE SignedRatio.zero (values 0) ∧ SignedRatio.LE (values 0) SignedRatio.one ∧
        (macroSimplex S).VectorHolds (fun i => values i.succ) ∧
        ∀ μ, ledger.admits μ → BlockClose ledger.macroMenu.reuse ledger.depth (values 0)
          (μ.map ledger.fineRead) (law.map ledger.macroRead) := by
  have nonneg := (headRow_holds_iff (macroSimplex S).cells.length (-1) (SignedRatio.neg SignedRatio.zero) values).trans
    ((SignedRatio.le_congr (minus_one_scaleInt _) (SignedRatio.equiv_refl _)).trans (SignedRatio.neg_le_neg_iff _ _))
  have unit := (headRow_holds_iff (macroSimplex S).cells.length 1 SignedRatio.one values).trans
    (SignedRatio.le_congr (SignedRatio.one_scaleInt _) (SignedRatio.equiv_refl _))
  constructor
  · intro rows
    refine ⟨nonneg.mp (rows _ List.mem_cons_self), unit.mp (rows _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      (macroSimplex S).rows_iff _ |>.mp ?_, ?_⟩
    · intro row member
      exact (row.holds_weaken_iff _).mp (rows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem member)))))
    · intro μ admitted
      apply (ledger.close_iff_tests μ law _).mpr
      intro test member
      apply (ledger.bandRows_iff reference test values law (agrees test)).mp ?_ μ admitted
      intro row hasRow
      exact rows _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨test, member, hasRow⟩))))
  · rintro ⟨positive, bounded, weights, robust⟩ row member
    rcases List.mem_cons.mp member with first | rest
    · cases first
      exact nonneg.mpr positive
    rcases List.mem_cons.mp rest with second | rest
    · cases second
      exact unit.mpr bounded
    rcases List.mem_append.mp rest with mass | bands
    · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp mass
      exact (original.holds_weaken_iff _).mpr ((macroSimplex S).rows_iff _ |>.mpr weights _ listed)
    · obtain ⟨test, listed, hasRow⟩ := List.mem_flatMap.mp bands
      exact (ledger.bandRows_iff reference test values law (agrees test)).mpr
        (fun μ fits => (ledger.close_iff_tests μ law _).mp (robust μ fits) test listed) row hasRow

private theorem blockClose_right {radius : SignedRatio} {fine first second : Distro (Responses actions outcomes)}
    (same : first.SameLaw second) :
    BlockClose ledger.macroMenu.reuse ledger.depth radius fine first ↔
      BlockClose ledger.macroMenu.reuse ledger.depth radius fine second :=
  ⟨fun h order listed event => (eventClose_congr (SignedRatio.equiv_refl _)
      (QProb.toSignedRatio_congr ((same.map (readBlock order)) event))).mp (h order listed event),
    fun h order listed event => (eventClose_congr (SignedRatio.equiv_refl _)
      (QProb.toSignedRatio_congr ((same.map (readBlock order)) event))).mpr (h order listed event)⟩

private theorem close_one (left right : Distro (Responses actions outcomes)) :
    BlockClose ledger.macroMenu.reuse ledger.depth SignedRatio.one left right := by
  intro order _ event
  let p := (blockLaw left order).record.probVal event
  let q := (blockLaw right order).record.probVal event
  have pLower : SignedRatio.LE SignedRatio.zero p.toSignedRatio :=
    (SignedRatio.toSignedRatio_le_iff QProb.zero p).mpr (QProb.zero_le _)
  have qLower : SignedRatio.LE SignedRatio.zero q.toSignedRatio :=
    (SignedRatio.toSignedRatio_le_iff QProb.zero q).mpr (QProb.zero_le _)
  have pUpper : SignedRatio.LE p.toSignedRatio SignedRatio.one :=
    (SignedRatio.toSignedRatio_le_iff p QProb.one).mpr ((blockLaw left order).record.probVal_le_one event)
  have qUpper : SignedRatio.LE q.toSignedRatio SignedRatio.one :=
    (SignedRatio.toSignedRatio_le_iff q QProb.one).mpr ((blockLaw right order).record.probVal_le_one event)
  exact ⟨SignedRatio.le_trans pUpper ((SignedRatio.le_congr
      (SignedRatio.zero_add _) (SignedRatio.equiv_refl _)).mp (SignedRatio.add_le_add qLower (SignedRatio.le_refl _))),
    SignedRatio.le_trans qUpper ((SignedRatio.le_congr
      (SignedRatio.zero_add _) (SignedRatio.equiv_refl _)).mp (SignedRatio.add_le_add pLower (SignedRatio.le_refl _)))⟩

private theorem native_supported (law : Distro (SharedResponse.Table S)) :
    law.AlmostSurely (fun unit => unit ∈ (macroSimplex S).cells) :=
  fun atom _ _ => SharedResponse.enumeration_complete S atom.1

private theorem prepend_valid [DecidableEq A] (reference : ledger.evidence.CompatibleLaw)
    (law : Distro (SharedResponse.Table S)) (radius : SignedRatio)
    (low : SignedRatio.LE SignedRatio.zero radius) (high : SignedRatio.LE radius SignedRatio.one)
    (within : ∀ μ, ledger.admits μ → BlockClose ledger.macroMenu.reuse ledger.depth radius
      (μ.map ledger.fineRead) (law.map ledger.macroRead)) :
    Satisfies (ledger.minimaxRows reference)
      (prepend radius (gridMasses law (macroSimplex S).cells (macroSimplex S).default)) := by
  let grid := macroSimplex S
  let values := prepend radius (gridMasses law grid.cells grid.default)
  have tail : (fun i => values i.succ) = gridMasses law grid.cells grid.default :=
    funext (prepend_succ _ _)
  have head : values 0 = radius := prepend_zero _ _
  have satisfies := grid.vectorOfLaw law (native_supported law) (fun _ member => False.elim (List.not_mem_nil member))
  apply (ledger.minimaxRows_iff reference values law (fun test => ?_)).mpr
  · rw [head, tail]
    exact ⟨low, high, satisfies, within⟩
  · rw [tail]
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (gridMasses_integer_expectation law grid.cells grid.default
      grid.distinct (native_supported law) (eventResponse (ledger.macroTest test)))) (eventResponse_expectation _ _)

inductive MinimaxResult where
  | inconsistent (refutes : ∀ μ, ¬ ledger.admits μ)
  | realized (consistent : ledger.evidence.CompatibleLaw) (model : ExactModel S) (radius : SignedRatio)
      (nonnegative : SignedRatio.LE SignedRatio.zero radius)
      (certified : ledger.WithinForAll radius model)
      (optimal : ∀ rival candidate, SignedRatio.LE SignedRatio.zero candidate →
        ledger.WithinForAll candidate rival → SignedRatio.LE radius candidate)

/-- Exact rational minimax radius, with attainment over the native macro
class permitting one arbitrary finite shared root and the fixed signature.
All repeated fresh draws in a compatible population use that population's
one fixed law. The block objective optimizes a per-unit discrepancy. -/
def synthesizeMinimax [DecidableEq A] : ledger.MinimaxResult :=
  match ledger.evidence.solvePruned with
  | .infeasible no =>
      .inconsistent (fun μ fits => ledger.evidence.refutation_not_realizable no ⟨μ, fits⟩)
  | .feasible reference => by
      let grid := macroSimplex S
      let default := Distro.pointMass grid.default
      let start := prepend SignedRatio.one (gridMasses default grid.cells grid.default)
      let rows := ledger.minimaxRows reference
      have startValid := ledger.prepend_valid reference default SignedRatio.one (by decide)
        (SignedRatio.le_refl _) (fun μ _ => ledger.close_one _ _)
      let optimum := sharpRange grid.cells.length rows start startValid SignedRatio.zero SignedRatio.one
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      let mass := fun i : Fin grid.cells.length => optimum.lower i.succ
      have validMass : grid.VectorHolds mass := by
        apply (grid.rows_iff _).mp
        intro row member
        apply (row.holds_weaken_iff _).mp
        exact optimum.lower_valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem member))))
      let law := (grid.lawOfVector mass validMass).distro
      have agree (test : Test actions outcomes) : SignedRatio.Equiv
          (dot grid.cells.length (grid.objectiveCoefficients (eventResponse (ledger.macroTest test))) mass)
          (ledger.macroValue law test) :=
        SignedRatio.equiv_trans (SignedRatio.equiv_symm (simplexGrid_integer_expectation grid.cells
          grid.default mass validMass.1 grid.nonempty (eventResponse (ledger.macroTest test))))
          (eventResponse_expectation _ _)
      have found := (ledger.minimaxRows_iff reference optimum.lower law agree).mp optimum.lower_valid
      let radius := optimum.lower 0
      refine .realized reference (SharedResponse.model S law.record) radius found.1
        (fun μ admitted => (ledger.blockClose_right (ledger.native_model law)).mpr (found.2.2.2 μ admitted)) ?_
      intro rival candidate nonnegative works
      by_cases band : SignedRatio.LE candidate SignedRatio.one
      · let native : Distro (SharedResponse.Table S) := ⟨SharedResponse.lawOf S rival⟩
        have candidateValid := ledger.prepend_valid reference native candidate nonnegative band
          (fun μ admitted => (ledger.blockClose_right (ledger.native_lawOf rival)).mpr (works μ admitted))
        have least := (optimum.bounds _ candidateValid).1
        rw [prepend_zero] at least
        exact least
      · rcases SignedRatio.le_total candidate SignedRatio.one with below | above
        · exact False.elim (band below)
        · exact SignedRatio.le_trans found.2.1 above

end BlockLedger
end Thesis.Causality.NativeProtocols
