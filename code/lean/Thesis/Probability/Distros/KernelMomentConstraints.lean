import Thesis.Probability.Distros.TicketLikelihoodBayes
import Thesis.Probability.Distros.PartialMomentBounds

/-!
A fixed likelihood kernel defines rational linear constraints on
the joint law of hypothesis and transcript. For each cell, clear
the row denominator in `joint(h,y) = prior(h) * row_h(y)`. This
form remains valid for hypotheses of zero prior mass and can be
used directly as input of the joint information solver.
-/

namespace Thesis.Probability.Distros.TicketLikelihood

open FiniteProbRecord

variable {H : Type u} {Y : Type v} [DecidableEq H] [DecidableEq Y] (kernel : TicketLikelihood H Y)

private def hypEvent (h : H) : Event (H × Y) := fun xy => singletonEvent h xy.1

def jointMoment (h : H) (y : Y) : MomentInterval (H × Y) :=
  MomentInterval.exact (fun xy =>
    (kernel.denominator : Int) * eventResponse (singletonEvent (h,y)) xy -
      (kernel.count (singletonEvent y) h : Int) * eventResponse (hypEvent h) xy) SignedRatio.zero

/-- All the specified conditional rows as exact integer-response moments. -/
def jointMoments (hypotheses : EntropyGrid H) (data : EntropyGrid Y) : List (MomentInterval (H × Y)) :=
  hypotheses.cells.flatMap fun h => data.cells.map (kernel.jointMoment h)

theorem jointMoment_iff (law : Distro (H × Y)) (h : H) (y : Y) :
    (kernel.jointMoment h y).LawHolds law ↔
      QProb.Equiv (law.pmf (h,y)) (QProb.mul ((law.map Prod.fst).pmf h)
        ⟨kernel.count (singletonEvent y) h, kernel.denominator, kernel.positive⟩) := by
  let pair := singletonEvent (h,y)
  let cell := hypEvent (Y := Y) h
  let d : SignedRatio := ⟨kernel.denominator, 1, Nat.zero_lt_one⟩
  let w : SignedRatio := ⟨kernel.count (singletonEvent y) h, 1, Nat.zero_lt_one⟩
  let f := fun v => SignedRatio.mul d (integerResponse (eventResponse pair) v)
  let g := fun v => SignedRatio.mul w (integerResponse (eventResponse cell) v)
  have terms (v : H × Y) :
      SignedRatio.Equiv (integerResponse (kernel.jointMoment h y).response v) (SignedRatio.sub (f v) (g v)) := by
    simp only [integerResponse, jointMoment, MomentInterval.exact, f, g, d, w, SignedRatio.Equiv,
      SignedRatio.sub, SignedRatio.add, SignedRatio.neg, SignedRatio.mul, Nat.one_mul, Int.natCast_one, Int.mul_one,
      Int.sub_eq_add_neg, pair, cell]
  have eqMean : SignedRatio.Equiv ((kernel.jointMoment h y).mean law)
      (SignedRatio.sub (SignedRatio.mul d (law.record.probVal pair).toSignedRatio)
        (SignedRatio.mul w (law.record.probVal cell).toSignedRatio)) :=
    SignedRatio.equiv_trans (law.rationalExpectation_congr _ _ terms) <|
      SignedRatio.equiv_trans (law.rationalExpectation_sub f g) <|
        ratio_sub_congr
          (SignedRatio.equiv_trans (law.rationalExpectation_mul_left _ _)
            (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (eventResponse_expectation law pair)))
          (SignedRatio.equiv_trans (law.rationalExpectation_mul_left _ _)
            (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (eventResponse_expectation law cell)))
  have scaled :
      SignedRatio.Equiv (SignedRatio.mul d (law.record.probVal pair).toSignedRatio)
        (SignedRatio.mul w (law.record.probVal cell).toSignedRatio) ↔
      QProb.Equiv (law.pmf (h,y)) (QProb.mul (law.record.probVal cell)
        ⟨kernel.count (singletonEvent y) h, kernel.denominator, kernel.positive⟩) := by
    simp only [SignedRatio.Equiv, SignedRatio.mul, d, w, QProb.toSignedRatio, Nat.one_mul, QProb.Equiv,
      QProb.mul, Distro.pmf]
    simp only [← Int.natCast_mul, Int.natCast_inj]
    constructor <;> intro eq
    · calc
        _ = (kernel.denominator * (law.record.probVal pair).num) * (law.record.probVal cell).den := by ac_rfl
        _ = _ := by rw [eq]; ac_rfl
    · change (law.record.probVal pair).num * ((law.record.probVal cell).den * kernel.denominator) =
        (law.record.probVal cell).num * kernel.count (singletonEvent y) h * (law.record.probVal pair).den at eq
      calc
        _ = (law.record.probVal pair).num * ((law.record.probVal cell).den * kernel.denominator) := by ac_rfl
        _ = _ := by rw [eq]; ac_rfl
  have zero_iff : (kernel.jointMoment h y).LawHolds law ↔
      SignedRatio.Equiv ((kernel.jointMoment h y).mean law) SignedRatio.zero :=
    ⟨fun holds => SignedRatio.equiv_of_le_of_le holds.2 holds.1,
      fun equal => ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm equal)).mp
        (SignedRatio.le_refl _), (SignedRatio.le_congr (SignedRatio.equiv_symm equal) (SignedRatio.equiv_refl _)).mp
        (SignedRatio.le_refl _)⟩⟩
  have asScaled := zero_iff.trans
    ((show SignedRatio.Equiv ((kernel.jointMoment h y).mean law) SignedRatio.zero ↔
        SignedRatio.Equiv (SignedRatio.sub (SignedRatio.mul d (law.record.probVal pair).toSignedRatio)
        (SignedRatio.mul w (law.record.probVal cell).toSignedRatio)) SignedRatio.zero from
      ⟨fun zero => SignedRatio.equiv_trans (SignedRatio.equiv_symm eqMean) zero, SignedRatio.equiv_trans eqMean⟩).trans
      ((SignedRatio.sub_equiv_zero_iff _ _).trans scaled))
  have marginal : QProb.Equiv ((law.map Prod.fst).pmf h) (law.record.probVal cell) := law.map_pmf Prod.fst h
  exact asScaled.trans ⟨fun eq => QProb.equiv_trans eq (QProb.mul_congr (QProb.equiv_symm marginal) (QProb.equiv_refl _)),
    fun eq => QProb.equiv_trans eq (QProb.mul_congr marginal (QProb.equiv_refl _))⟩

omit [DecidableEq H] in
private theorem integral_of_event (atoms : List (H × Nat)) (event : Event H) (weight : Nat) :
    natIntegral atoms (fun h => if event h then weight else 0) = eventMass atoms event * weight := by
  induction atoms with
  | nil => simp only [natIntegral, eventMass, Nat.zero_mul]
  | cons atom rest ih =>
    cases seen : event atom.1 <;> simp only [seen, if_true, if_false, Bool.false_eq_true, natIntegral,
      eventMass, Nat.mul_zero, Nat.zero_add, Nat.add_mul, ih]

theorem joint_pmf (prior : Distro H) (h : H) (y : Y) :
    QProb.Equiv ((kernel.joint prior).pmf (h,y)) (QProb.mul (prior.pmf h)
      ⟨kernel.count (singletonEvent y) h, kernel.denominator, kernel.positive⟩) := by
  have formula := kernel.joint_value prior (singletonEvent y) (singletonEvent h)
  have both : (fun xy => dataEvent (H := H) (singletonEvent y) xy && singletonEvent h xy.1) = singletonEvent (h,y) := by
    funext xy
    apply Bool.eq_iff_iff.mpr
    simp only [dataEvent, singletonEvent, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun eq => Prod.ext eq.2 eq.1, fun eq => ⟨congrArg Prod.snd eq, congrArg Prod.fst eq⟩⟩
  have agree : (fun h' => if singletonEvent h h' then kernel.count (singletonEvent y) h' else 0) =
      fun h' => if singletonEvent h h' then kernel.count (singletonEvent y) h else 0 := by
    funext h'
    by_cases same : h' = h
    · subst h'
      rfl
    · simp only [singletonEvent, same, decide_false, Bool.false_eq_true, if_false]
  rw [both, agree] at formula
  exact QProb.equiv_trans formula (by
    simp only [QProb.Equiv, QProb.mul, integral_of_event]
    rfl)

omit [DecidableEq H] [DecidableEq Y] in
theorem joint_marginal (prior : Distro H) : ((kernel.joint prior).map Prod.fst).SameLaw prior := by
  intro event
  refine QProb.equiv_trans (Distro.map_probVal _ _ _) ?_
  have counts (h : H) : kernel.count topEvent h = kernel.denominator :=
    (eventMass_top (kernel.row h).record.atoms).trans
      ((kernel.row h).record.total_mass.trans (kernel.common h))
  have formula := kernel.joint_value prior topEvent event
  simp only [dataEvent, topEvent, Bool.true_and] at formula
  change QProb.Equiv ((kernel.joint prior).record.probVal (fun xy => event xy.1)) _
  refine QProb.equiv_trans formula ?_
  change QProb.Equiv ⟨natIntegral prior.record.atoms (fun h => if event h then kernel.count topEvent h else 0), _, _⟩ _
  simp only [counts, integral_of_event, QProb.Equiv, FiniteProbRecord.probVal]
  ac_rfl

/-- On complete declared alphabets the fitted linear joint laws are
exactly the laws obtained by sampling this kernel after a prior draw.
The prior is recovered as the hypothesis marginal. -/
theorem jointMoments_iff (hypotheses : EntropyGrid H) (data : EntropyGrid Y)
    (allH : ∀ h, h ∈ hypotheses.cells) (allY : ∀ y, y ∈ data.cells) (law : Distro (H × Y)) :
    (∀ row ∈ kernel.jointMoments hypotheses data, row.LawHolds law) ↔
      law.SameLaw (kernel.joint (law.map Prod.fst)) := by
  constructor
  · intro rows
    apply Distro.sameLaw_of_pmf
    intro cell
    have member : kernel.jointMoment cell.1 cell.2 ∈ kernel.jointMoments hypotheses data :=
      List.mem_flatMap.mpr ⟨cell.1, allH cell.1, List.mem_map.mpr ⟨cell.2, allY cell.2, rfl⟩⟩
    exact QProb.equiv_trans ((kernel.jointMoment_iff law cell.1 cell.2).mp (rows _ member))
      (QProb.equiv_symm (kernel.joint_pmf (law.map Prod.fst) cell.1 cell.2))
  · intro same row member
    obtain ⟨h, _, inRow⟩ := List.mem_flatMap.mp member
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp inRow
    exact (kernel.jointMoment_iff law h y).mpr (QProb.equiv_trans (same (singletonEvent (h,y)))
      (kernel.joint_pmf (law.map Prod.fst) h y))

/-- The compiler of moment constraints adds no restriction on the
prior, including priors supported on only some hypotheses. -/
theorem joint_satisfies_moments (hypotheses : EntropyGrid H) (data : EntropyGrid Y)
    (allH : ∀ h, h ∈ hypotheses.cells) (allY : ∀ y, y ∈ data.cells) (prior : Distro H) :
    ∀ row ∈ kernel.jointMoments hypotheses data, row.LawHolds (kernel.joint prior) := by
  apply (kernel.jointMoments_iff hypotheses data allH allY _).mpr
  apply Distro.sameLaw_of_pmf
  intro pair
  exact QProb.equiv_trans (kernel.joint_pmf prior pair.1 pair.2) <|
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm (kernel.joint_marginal prior (singletonEvent pair.1))) (QProb.equiv_refl _)) <|
    QProb.equiv_symm (kernel.joint_pmf ((kernel.joint prior).map Prod.fst) pair.1 pair.2)

end Thesis.Probability.Distros.TicketLikelihood
