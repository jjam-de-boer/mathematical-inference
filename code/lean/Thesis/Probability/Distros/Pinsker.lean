import Thesis.Probability.Distros.RelativeEntropyLogSum
import Thesis.Probability.Distros.TotalVariation
import Thesis.Probability.ConstructiveRealBinaryPinsker
import Thesis.Probability.ConstructiveRealRelativeEntropy

/-!
# From a Boolean readout to finite total variation

The event comprising the positive singleton excess attains total
variation. The log-sum inequality passes KL to this event and its
complement. The scalar two-outcome estimate then gives the sharp
constant in natural units, and the proved bit conversion restores
the units of the original ExactLog divergence.
-/

namespace Thesis.Probability.Distros

open ConstructiveReal FiniteProbRecord

private def embedMass (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem mass_le {p q : QProb} (order : QProb.LE p q) : LE (embedMass p) (embedMass q) :=
  (ofSignedRatio_le_iff ..).mpr ((SignedRatio.toSignedRatio_le_iff ..).mpr order)

private theorem mass_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (embedMass p) (embedMass q) :=
  (ofSignedRatio_equiv_iff ..).mpr (QProb.toSignedRatio_congr same)

private theorem mass_as_zero (p : QProb) (empty : p.num = 0) : Equiv (embedMass p) zero :=
  mass_equiv (p := p) (q := QProb.zero) (by simp [QProb.Equiv, QProb.zero, empty])

private theorem sum_complement (law : Distro A) (event : Event A) :
    QProb.Equiv (QProb.add (law.record.probVal event) (law.record.probVal (fun value => !event value))) QProb.one := by
  let p := law.record.probVal event
  let r := law.record.probVal (fun value => !event value)
  have counts : p.num + r.num = law.record.den := by
    change eventMass law.record.atoms event + eventMass law.record.atoms (fun value => !event value) = _
    rw [eventMass_add_complement, law.record.total_mass]
  have same := QProb.add_mk_same_den law.record.den law.record.den_pos p.num r.num
  apply QProb.equiv_trans same
  simp [QProb.Equiv, QProb.one, counts]

private theorem embedMass_add (p q : QProb) :
    Equiv (embedMass (QProb.add p q)) (add (embedMass p) (embedMass q)) := by
  unfold embedMass
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add ..

private theorem mass_complement {p q : QProb} (normalized : QProb.Equiv (QProb.add p q) QProb.one) :
    Equiv (embedMass q) (sub one (embedMass p)) := by
  have added : Equiv (add (embedMass p) (embedMass q)) one :=
    equiv_trans (equiv_symm (embedMass_add p q)) (mass_equiv normalized)
  exact equiv_trans (equiv_symm (add_sub_cancel (embedMass p) (embedMass q)))
    (add_congr added (equiv_refl _))

private theorem event_dominated [DecidableEq A] (observed reference : Distro A) (grid : EntropyGrid A)
    (support : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (absolute : observed.GridAbsolutelyContinuous reference grid) (event : Event A)
    (positive : 0 < (observed.record.probVal event).num) : 0 < (reference.record.probVal event).num := by
  obtain ⟨atom, member, atomPositive, chosen⟩ :=
    (eventMass_pos_iff_exists_atom observed.record.atoms event).mp positive
  have refPositive := absolute atom.1 (support atom member atomPositive)
    (observed.pmf_pos_of_atom atom member atomPositive)
  apply Nat.lt_of_lt_of_le refPositive
  apply eventMass_mono _ (singletonEvent atom.1) event
  intro candidate selected
  have same : candidate = atom.1 := by simpa [singletonEvent, eq_comm] using selected
  exact same ▸ chosen

private def eventFloor (observed reference : Distro A) : PositiveRatio :=
  ⟨1, observed.record.den * reference.record.den, by decide, Nat.mul_pos observed.record.den_pos reference.record.den_pos⟩

private theorem observed_above_floor (observed reference : Distro A) (event : Event A)
    (positive : 0 < (observed.record.probVal event).num) :
    LE (ofSignedRatio (eventFloor observed reference).toSignedRatio) (embedMass (observed.record.probVal event)) := by
  apply mass_le
  change 1 * observed.record.den ≤ (observed.record.probVal event).num * (observed.record.den * reference.record.den)
  simpa only [Nat.one_mul] using Nat.le_trans
    (Nat.le_mul_of_pos_right observed.record.den reference.record.den_pos)
    (Nat.le_mul_of_pos_left _ positive)

private theorem reference_above_floor (observed reference : Distro A) (event : Event A)
    (positive : 0 < (reference.record.probVal event).num) :
    LE (ofSignedRatio (eventFloor observed reference).toSignedRatio) (embedMass (reference.record.probVal event)) := by
  apply mass_le
  change 1 * reference.record.den ≤ (reference.record.probVal event).num * (observed.record.den * reference.record.den)
  simpa only [Nat.one_mul] using Nat.le_trans
    (Nat.le_mul_of_pos_left reference.record.den observed.record.den_pos)
    (Nat.le_mul_of_pos_left _ positive)

private theorem natural_term (p q : QProb) (pUnit : QProb.LE p QProb.one) (positive : 0 < q.num)
    (floor : PositiveRatio) (hp : LE (ofSignedRatio floor.toSignedRatio) (embedMass p))
    (hq : LE (ofSignedRatio floor.toSignedRatio) (embedMass q)) :
    Equiv (mul (relativeEntropyTerm p q positive).interpret lnTwo)
      (mul (embedMass p) (sub ((embedMass p).positiveLn floor hp) ((embedMass q).positiveLn floor hq))) := by
  have nonnegative : LE zero (embedMass p) := mass_le (QProb.zero_le _)
  have bounded : LE (embedMass p) one := mass_le pUnit
  exact equiv_trans
    (mul_congr (equiv_symm (realRelativeEntropyTerm_ofQProb p q nonnegative bounded positive floor hq)) (equiv_refl _))
    (naturalRelativeEntropyTerm_formula _ nonnegative bounded _ floor hq floor hp)

private theorem scaled_square_congr {x y : ConstructiveReal} (equal : Equiv x y) :
    Equiv (mul (mul x x) (ofSignedRatio ⟨2, 1, by decide⟩))
      (mul (mul y y) (ofSignedRatio ⟨2, 1, by decide⟩)) :=
  mul_congr (mul_congr equal equal) (equiv_refl _)

private theorem event_one_of_empty_complement (source : Distro A) (event : Event A)
    (empty : (source.record.probVal (fun value => !event value)).num = 0) :
    Equiv (embedMass (source.record.probVal event)) one := by
  have compZero := equiv_trans (equiv_symm (mass_complement (sum_complement source event)))
    (mass_as_zero _ empty)
  exact ⟨(zero_le_sub_iff _ _).mp compZero.2, (sub_le_zero_iff _ _).mp compZero.1⟩

/-- At the observed boundary all mass is on the selected event. The
complement contributes zero to divergence, and the one surviving
logarithm gives the same quadratic estimate. -/
private theorem event_boundary_quadratic [DecidableEq A] (observed reference : Distro A) (event : Event A)
    (pPositive : 0 < (observed.record.probVal event).num)
    (qPositive : 0 < (reference.record.probVal event).num)
    (qcPositive : 0 < (reference.record.probVal (fun value => !event value)).num)
    (absent : (observed.record.probVal (fun value => !event value)).num = 0) :
    let p := embedMass (observed.record.probVal event)
    let q := embedMass (reference.record.probVal event)
    LE (mul (mul (sub p q) (sub p q)) (ofSignedRatio ⟨2, 1, by decide⟩))
      (add (mul (observed.eventRelativeEntropyTerm reference event).interpret lnTwo)
        (mul (observed.eventRelativeEntropyTerm reference (fun value => !event value)).interpret lnTwo)) := by
  let complement := fun value => !event value
  let P := observed.record.probVal event
  let Q := reference.record.probVal event
  let p := embedMass P
  let q := embedMass Q
  let floor := eventFloor observed reference
  have pOne := event_one_of_empty_complement observed event absent
  have pIn := observed_above_floor observed reference event pPositive
  have qIn := reference_above_floor observed reference event qPositive
  have unc : LE (ofSignedRatio floor.toSignedRatio) (sub one q) :=
    (le_congr (equiv_refl _) (mass_complement (sum_complement reference event))).mp
      (reference_above_floor observed reference complement qcPositive)
  have rear : Equiv (mul (observed.eventRelativeEntropyTerm reference complement).interpret lnTwo) zero := by
    unfold Distro.eventRelativeEntropyTerm
    rw [dif_pos qcPositive, relativeEntropyTerm_zero_num _ _ _ absent]
    exact equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _)
  have front : Equiv (mul (observed.eventRelativeEntropyTerm reference event).interpret lnTwo)
      (neg (q.positiveLn floor qIn)) := by
    unfold Distro.eventRelativeEntropyTerm
    rw [dif_pos qPositive]
    have term := natural_term P Q (observed.record.probVal_le_one event) qPositive floor pIn qIn
    have unitAdmitted := (le_congr (equiv_refl _) pOne).mp pIn
    have value := equiv_trans (positiveLn_congr pOne floor floor pIn unitAdmitted) (positiveLn_one floor unitAdmitted)
    exact equiv_trans term (equiv_trans
      (mul_congr pOne (equiv_trans (add_congr value (equiv_refl _)) (zero_add _))) (one_mul _))
  have reflected : Equiv (sub one (sub one q)) q := by
    let x : RationalPolynomial.Expression 1 := .coordinate 0
    let unit : RationalPolynomial.Expression 1 := .constant SignedRatio.one
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub unit (.sub unit x)) x (by decide +kernel) (fun _ => q)
  have floorAtReflected := (le_congr (equiv_refl _) reflected).mpr qIn
  have compNonnegative := le_trans
    ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr floor.signed_nonnegative)) unc
  have binary := binaryCrossEntropy_at_zero (sub one q) floor compNonnegative floorAtReflected
  have logarithm := neg_congr (positiveLn_congr reflected floor floor floorAtReflected qIn)
  have sum := equiv_trans (add_congr front rear) (add_zero _)
  have square := scaled_square_congr (add_congr pOne (equiv_refl (neg q)))
  exact (le_congr (equiv_symm square) (equiv_trans logarithm (equiv_symm sum))).mp binary

/-- Finite Pinsker in natural units, retaining the exact finite divergence
in bits on the right with the calibrated conversion factor. -/
theorem Distro.pinsker_natural [DecidableEq A] (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (absolute : observed.GridAbsolutelyContinuous reference grid) :
    LE (mul (mul (embedMass (observed.totalVariation reference grid)) (embedMass (observed.totalVariation reference grid)))
        (ofSignedRatio ⟨2, 1, by decide⟩))
      (mul (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport absolute).interpret lnTwo) := by
  let event := observed.variationEvent reference
  let complement := fun value => !event value
  let P := observed.record.probVal event
  let Q := reference.record.probVal event
  let Pc := observed.record.probVal complement
  let Qc := reference.record.probVal complement
  let p := embedMass P
  let q := embedMass Q
  let variation := embedMass (observed.totalVariation reference grid)
  let floor := eventFloor observed reference
  have pm := mass_complement (sum_complement observed event)
  have qm := mass_complement (sum_complement reference event)
  have attained := observed.totalVariation_attained reference grid observedSupport referenceSupport
  have variationAsDiff : Equiv (sub p q) variation :=
    equiv_trans (add_congr (equiv_trans (mass_equiv attained) (embedMass_add ..)) (equiv_refl _)) (add_sub_cancel ..)
  have lnNonnegative : LE zero lnTwo := le_trans
    ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
      RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower
  have klNonnegative : LE zero (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport absolute).interpret :=
    (le_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)).mp
      ((ExactLog.interpret_le_iff ..).mpr
        (observed.relativeEntropyOnSupport_nonnegative reference grid observedSupport referenceSupport absolute))
  have trivial (same : Equiv p q) : LE
      (mul (mul variation variation) (ofSignedRatio ⟨2, 1, by decide⟩))
      (mul (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport absolute).interpret lnTwo) := by
    have variationZero := equiv_trans (equiv_symm variationAsDiff) (equiv_trans (add_congr same (equiv_refl _)) (add_neg q))
    have reduced : Equiv (mul (mul variation variation) (ofSignedRatio ⟨2, 1, by decide⟩)) zero :=
      equiv_trans (scaled_square_congr variationZero)
        (equiv_trans (mul_congr (zero_mul _) (equiv_refl _)) (zero_mul _))
    exact (le_congr reduced (equiv_refl _)).mpr (mul_nonnegative klNonnegative lnNonnegative)
  have observedPosFromRef (refPos : 0 < Q.num) : 0 < P.num := by
    apply (QProb.equiv_num_pos_iff attained).mpr
    change 0 < Q.num * (observed.totalVariation reference grid).den + _
    exact Nat.lt_of_lt_of_le (Nat.mul_pos refPos (observed.totalVariation reference grid).den_pos) (Nat.le_add_right _ _)
  by_cases qPositive : 0 < Q.num
  · by_cases qcPositive : 0 < Qc.num
    · have pPositive := observedPosFromRef qPositive
      have qAdm : LE (ofSignedRatio floor.toSignedRatio) q ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one q) :=
        ⟨reference_above_floor observed reference event qPositive,
          (le_congr (equiv_refl _) qm).mp (reference_above_floor observed reference complement qcPositive)⟩
      have qLEp : LE q p := by
        have nonnegative : LE zero variation := mass_le (QProb.zero_le _)
        exact (zero_le_sub_iff _ _).mp ((le_congr (equiv_refl _) variationAsDiff).mpr nonnegative)
      have pushed := mul_le_mul_nonnegative_right lnNonnegative
        ((ExactLog.interpret_le_iff ..).mpr
          (observed.relativeEntropy_event_le reference grid observedSupport referenceSupport absolute event))
      apply le_trans _ pushed
      apply (le_congr (equiv_refl _) (equiv_trans
        (mul_congr (ExactLog.interpret_add ..) (equiv_refl _)) (add_mul ..))).mpr
      have front : Equiv (mul (observed.eventRelativeEntropyTerm reference event).interpret lnTwo)
          (mul p (sub (p.positiveLn floor (observed_above_floor observed reference event pPositive))
            (q.positiveLn floor qAdm.1))) := by
        unfold Distro.eventRelativeEntropyTerm
        rw [dif_pos qPositive]
        exact natural_term P Q (observed.record.probVal_le_one event) qPositive floor
          (observed_above_floor observed reference event pPositive) qAdm.1
      by_cases pcPositive : 0 < Pc.num
      · have pAdm : LE (ofSignedRatio floor.toSignedRatio) p ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one p) :=
          ⟨observed_above_floor observed reference event pPositive,
            (le_congr (equiv_refl _) pm).mp (observed_above_floor observed reference complement pcPositive)⟩
        have rear : Equiv (mul (observed.eventRelativeEntropyTerm reference complement).interpret lnTwo)
            (mul (sub one p) (sub ((sub one p).positiveLn floor pAdm.2) ((sub one q).positiveLn floor qAdm.2))) := by
          unfold Distro.eventRelativeEntropyTerm
          rw [dif_pos qcPositive]
          refine equiv_trans (natural_term Pc Qc (observed.record.probVal_le_one complement) qcPositive floor
            (observed_above_floor observed reference complement pcPositive)
            (reference_above_floor observed reference complement qcPositive)) ?_
          exact mul_congr pm (add_congr (positiveLn_congr pm _ _ _ _)
            (neg_congr (positiveLn_congr qm _ _ _ _)))
        exact (le_congr (scaled_square_congr variationAsDiff) (equiv_symm (add_congr front rear))).mp
          (binaryLogRatio_quadratic p q floor pAdm qAdm (Or.inr qLEp))
      · have absent : Pc.num = 0 := Nat.eq_zero_of_not_pos pcPositive
        have boundary := event_boundary_quadratic observed reference event pPositive qPositive qcPositive absent
        exact (le_congr (scaled_square_congr variationAsDiff) (equiv_refl _)).mp boundary
    · have qcZero := Nat.eq_zero_of_not_pos qcPositive
      have pcZero : Pc.num = 0 := Nat.eq_zero_of_not_pos (fun positive =>
        qcPositive (event_dominated observed reference grid observedSupport absolute complement positive))
      exact trivial (equiv_trans (event_one_of_empty_complement observed event pcZero)
        (equiv_symm (event_one_of_empty_complement reference event qcZero)))
  · have pZero : P.num = 0 := Nat.eq_zero_of_not_pos (fun positive =>
      qPositive (event_dominated observed reference grid observedSupport absolute event positive))
    exact trivial (equiv_trans (mass_as_zero P pZero) (equiv_symm (mass_as_zero Q (Nat.eq_zero_of_not_pos qPositive))))

/-- In bit units, squared total variation is bounded by the finite
KL divergence multiplied by the calibrated coefficient ln(2)/2. -/
theorem Distro.pinsker_bits [DecidableEq A] (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (absolute : observed.GridAbsolutelyContinuous reference grid) :
    LE (mul (embedMass (observed.totalVariation reference grid)) (embedMass (observed.totalVariation reference grid)))
      (mul (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport absolute).interpret
        (mul lnTwo (ofSignedRatio ⟨1, 2, by decide⟩))) := by
  let halfRatio : SignedRatio := ⟨1, 2, by decide⟩
  let twoRatio : SignedRatio := ⟨2, 1, by decide⟩
  let half := ofSignedRatio halfRatio
  let two := ofSignedRatio twoRatio
  let variation := embedMass (observed.totalVariation reference grid)
  let square := mul variation variation
  let kl := (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport absolute).interpret
  have halfPositive : LE zero half := (ofSignedRatio_le_iff SignedRatio.zero halfRatio).mpr (by decide)
  have twoHalf : Equiv (mul two half) one := equiv_trans (ofSignedRatio_mul twoRatio halfRatio)
    ((ofSignedRatio_equiv_iff (SignedRatio.mul twoRatio halfRatio) SignedRatio.one).mpr (by decide +kernel))
  have scaled := mul_le_mul_nonnegative_right halfPositive
    (observed.pinsker_natural reference grid observedSupport referenceSupport absolute)
  have simplify : Equiv (mul (mul square two) half) square :=
    equiv_trans (mul_assoc square two half) (equiv_trans (mul_congr (equiv_refl square) twoHalf) (mul_one square))
  exact (le_congr simplify (mul_assoc kl lnTwo half)).mp scaled

end Thesis.Probability.Distros
