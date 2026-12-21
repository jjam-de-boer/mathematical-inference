import Thesis.Probability.Distros.SharedSeedTargetUniqueCells
import Thesis.Probability.Distros.SharedSeedTargetLeadingCell
import Thesis.Probability.ConstructiveRealSupportFace

/-!
# Sharp leading score from the heaviest fibre

An ordered cell at the leading distance inherits the target log
ratio and the actual rational odds direction. Its probability
remainder and the change in its log ratio each cost one extra
power of rejection. All other ordered cells are bounded entirely
by a remainder, including those whose actual scores are negative.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance uniqueScoreWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qNonneg (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem scale_power (S : Nat) (r : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.scale S r) k) (QProb.scale (S^k) (oddsPower r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

private theorem natsScale (p : QProb) (score : ExactLog) :
    Equiv (nats (ExactLog.scaleRatio p score)) (mul (qreal p) (nats score)) :=
  equiv_trans (mul_congr (ExactLog.interpret_scaleRatio _ _) (equiv_refl _))
    (equiv_trans (mul_congr (scaleRatio_mul _ _) (equiv_refl _)) (mul_assoc _ _ _))

private theorem natsSum (cells : List A) (score : A → ExactLog) :
    Equiv (nats (ExactLog.listSum (cells.map score))) (listSum (cells.map (fun x => nats (score x)))) := by
  unfold nats
  refine equiv_trans (mul_congr (ExactLog.interpret_listSum _) (equiv_refl _)) ?_
  simpa only [List.map_map,Function.comp_def] using listSum_mul ((cells.map score).map ExactLog.interpret) lnTwo

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) :=
  equiv_trans (addReal _ _) (eqReal (QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul])))

private theorem listSelect [DecidableEq A] (values : List A) (h : A) (inside : h ∈ values)
    (distinct : values.Nodup) (m : ConstructiveReal) :
    Equiv (listSum (values.map (fun x => if x = h then m else zero))) m := by
  induction values with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons head rest ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp inside with eq | later
    · subst head
      have off : Equiv (listSum (rest.map (fun x => if x = h then m else zero))) zero := by
        refine equiv_trans (listSum_map_congr rest _ (fun _ => zero) (fun x hx => ?_)) ?_
        · have apart : x ≠ h := fun same => avoid (same ▸ hx)
          rw [if_neg apart]
          exact equiv_refl _
        · exact equiv_trans (EntropyTaylor.listSum_const rest zero) (mul_zero _)
      simp only [List.map_cons,listSum]
      exact equiv_trans (add_congr (equiv_refl _) off) (add_zero _)
    · have apart : head ≠ h := fun same => avoid (same.symm ▸ later)
      simp only [List.map_cons,listSum,if_neg apart]
      exact equiv_trans (zero_add _) (ih later tail)

/-- Common integer remainder factor for the ordered score sum. -/
def targetUniqueScoreConstant (n D N padding off k : Nat) : Nat :=
  N*N*((D+1)*targetUniqueCellConstant n D padding off k+4*D*(8*D)^(k+1))

set_option maxHeartbeats 2600000 in
/-- The full retained score has the certified weighted objective
as its leading term. All row estimates use a common rational radius
and account for rejection outside the unique heaviest fibre. -/
theorem target_unique_dominant_score {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (h : Word n) (hIn : h ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf h))
    (padding off k : Nat)
    (linear : QProb.LE (code.outsideMass model) (QProb.scale padding (code.rejection model)))
    (offBound : QProb.LE (targetOffRejection code model h) (QProb.scale off (oddsPower (code.rejection model) (k+2))))
    (separated : SeparatedAt code (k+2)) (pivot : Fin n) :
    let r := code.rejection model
    let N := code.grid.cells.length
    LE (targetDominantScore code model)
      (add (mul (targetFlipCoefficient code target positive h hIn maximal (k+2) pivot) (qreal (oddsPower r (k+2))))
        (qreal (QProb.scale (targetUniqueScoreConstant n target.record.den N padding off k) (oddsPower r (k+3))))) := by
  intro r N
  let D := target.record.den
  let S := 8*D
  let q : PositiveRatio := ⟨(target.pmf h).num,(target.pmf h).den,positive h hIn,(target.pmf h).den_pos⟩
  let cells := code.grid.cells
  let objective := targetFlipObjective code target positive h hIn maximal (k+2)
  let fallback := objective.approximateWeights pivot PositiveRatio.one
  let F := QProb.mul (oddsPower q.inv.toQProb (k+1)) (oddsPower r (k+2))
  let C := targetUniqueCellConstant n D padding off k
  let R := oddsPower r (k+3)
  let E := QProb.scale C R
  let C₁ := (D+1)*C
  let C₂ := (4*D)*S^(k+1)
  let error := qreal (QProb.scale (C₁+C₂) R)
  let U := QProb.scale (S^(k+1)) (oddsPower r (k+2))
  let sError := QProb.scale (4*D) r
  let gate := complement (model.seed.nondominant (code.modal model) model.grid)
  let capBits := QProb.ofNat (D+1)
  let B := code.rejectionLedger model
  have H := targetGeometryRadius_checks code target r small
  obtain ⟨w,control⟩ := target_unique_cells code model target fit positive outer small h hIn padding off k
    linear offBound separated fallback
  let ideal := fun y => QProb.mul F (monomial w (differences h y))
  let leading := fun y => mul (qreal (ideal y)) (nats (flipScore target h y))
  let main := fun x y => if x = h ∧ distance x y = k+2 then leading y else zero
  have keepError : LE zero error := qNonneg _
  have smallError : LE (qreal (QProb.scale C₁ R)) error :=
    leReal (QProb.le_of_same_den rfl (Nat.mul_le_mul_right R.num (Nat.le_add_right C₁ C₂)))
  have capMul : Equiv (mul (qreal E) (qreal capBits)) (qreal (QProb.scale C₁ R)) := by
    refine equiv_trans (mulReal E capBits) (eqReal ?_)
    simp only [C₁,E,capBits,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one]
    ac_rfl
  have errorMul : Equiv (mul (qreal U) (qreal sError)) (qreal (QProb.scale C₂ R)) := by
    refine equiv_trans (mulReal U sError) (eqReal ?_)
    simp only [C₂,U,sError,R,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  have raw := target_dominant_score_mono code model (fun x y => add (main x y) error) (fun x _ => by
    have empty : ¬(x = h ∧ distance x x = k+2) := fun both => by
      have eq := both.2
      rw [distance_self] at eq
      omega
    change LE zero (add (main x x) error)
    rw [show main x x = zero from if_neg empty]
    exact (le_congr (equiv_refl zero) (equiv_symm (zero_add error))).mp keepError) (fun x xIn y yIn apart => by
    let p := code.directedTransfer model gate x y
    have actualCap := target_nats_bit_cap (D+1)
      (target_rejection_log_cap code model target fit positive x y xIn yIn H.2.2.1)
    have current := control x xIn y yIn apart
    by_cases active : x = h ∧ distance x y = k+2
    · obtain ⟨central,degree⟩ := active
      subst x
      rw [if_pos (show h = h ∧ distance h y = k+2 from ⟨rfl,degree⟩)] at current
      have selected : (differences h y,flipScore target h y) ∈ objective.rows :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨yIn,decide_eq_true degree⟩)
      have sign := objective.nonnegative _ selected
      have twoNonneg := le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
      have targetSign : LE zero (nats (flipScore target h y)) := by
        have left : Equiv (nats ExactLog.zero) zero :=
          equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _)
        exact (le_congr left (equiv_refl _)).mp (mul_le_mul_nonnegative_right twoNonneg (ExactLog.interpret_mono sign))
      have targetBound := target_nats_bit_cap D (objective.bounded _ selected)
      have targetCap : LE (nats (flipScore target h y)) (qreal capBits) :=
        le_trans targetBound (leReal (show QProb.LE (QProb.ofNat D) capBits by
          simp only [capBits,QProb.LE,QProb.ofNat,Nat.mul_one]; omega))
      have point := target_transfer_le_fibre code model target fit positive outer small h y hIn yIn apart (k+1)
        (Nat.le_of_eq degree.symm)
      have before := QProb.mul_le_mul (target_rejectionAt_le_total code model h hIn)
        (QProb.le_congr (QProb.equiv_refl _) (scale_power S r (k+1))
          (QProb.le_refl (oddsPower (QProb.scale S r) (k+1))))
      have showCap : QProb.Equiv (QProb.mul r (QProb.scale (S^(k+1)) (oddsPower r (k+1)))) U := by
        simp only [U,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
        ac_rfl
      have pUpper : QProb.LE (code.directedTransfer model gate h y) U :=
        QProb.le_trans point (QProb.le_congr (QProb.equiv_refl _) showCap before)
      have bound := leading_transfer_score (qreal (code.directedTransfer model gate h y)) (qreal (ideal y))
        (qreal E) (qreal U) (nats (flipScore B h y)) (nats (flipScore target h y)) (qreal sError) (qreal capBits)
        (qNonneg _) targetSign (qNonneg E) (qNonneg sError)
        ((le_congr (equiv_refl _) (equiv_symm (addReal (ideal y) E))).mp (leReal current))
        (leReal pUpper) (target_rejection_log_upper code model target fit positive h y hIn yIn H.2.2.1) targetCap
      have errorEq := equiv_trans (add_congr capMul errorMul) (sumScales C₁ C₂ R)
      change LE _ (add (main h y) error)
      rw [show main h y = leading y from if_pos (And.intro rfl degree)]
      exact (le_congr (equiv_refl _) (add_congr (equiv_refl _) errorEq)).mp bound
    · have below : QProb.LE p E :=
        QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)) (by simpa only [if_neg active] using current)
      have bound := transfer_score_le_product p E (nats (flipScore B x y)) (qreal capBits)
        below actualCap (qNonneg capBits)
      change LE _ (add (main x y) error)
      rw [show main x y = zero from if_neg active]
      exact (le_congr (equiv_refl _) (equiv_symm (zero_add error))).mp
        (le_trans ((le_congr (equiv_refl _) capMul).mp bound) smallError))
  have readLead : Equiv (listSum (cells.map (main h))) (mul (qreal F) (nats (objective.score w))) := by
    let chosenDegree := fun y => decide (distance h y = k+2)
    let term := fun y => ExactLog.scaleRatio (monomial w (differences h y)) (flipScore target h y)
    have scoreEq : objective.score w = ExactLog.listSum ((cells.filter chosenDegree).map term) :=
      targetFlipObjective_score code target positive h hIn maximal (k+2) w
    have filtered := listSum_filter_zero cells chosenDegree (main h) (fun y _ rejected => by
      have absent : ¬(h = h ∧ distance h y = k+2) := fun both => by
        change decide (distance h y = k+2) = false at rejected
        rw [decide_eq_true both.2] at rejected
        cases rejected
      rw [show main h y = zero from if_neg absent]
      exact equiv_refl _)
    refine equiv_trans (equiv_symm filtered) ?_
    rw [scoreEq]
    refine equiv_trans (listSum_map_congr (cells.filter chosenDegree) _ (fun y => mul (qreal F) (nats (term y))) (fun y included => ?_)) ?_
    · have degree : distance h y = k+2 := of_decide_eq_true (List.mem_filter.mp included).2
      rw [show main h y = leading y from if_pos (And.intro rfl degree)]
      exact equiv_trans (mul_congr (equiv_symm (mulReal F (monomial w (differences h y)))) (equiv_refl _))
        (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl _) (equiv_symm (natsScale _ _))))
    · have f := mul_listSum (qreal F) ((cells.filter chosenDegree).map (fun y => nats (term y)))
      simp only [List.map_map,Function.comp_def] at f
      exact equiv_trans (equiv_symm f) (mul_congr (equiv_refl _) (equiv_symm (natsSum (cells.filter chosenDegree) term)))
  have rows : Equiv (listSum (cells.map (fun x => listSum (cells.map (main x)))))
      (mul (qreal F) (nats (objective.score w))) := by
    refine equiv_trans (listSum_map_congr cells _ (fun x => if x = h then listSum (cells.map (main h)) else zero)
      (fun x _ => ?_)) (equiv_trans (listSelect cells h hIn code.grid.distinct _) readLead)
    by_cases same : x = h
    · subst x
      change Equiv (listSum (cells.map (main h))) (if h = h then listSum (cells.map (main h)) else zero)
      rw [if_pos rfl]
      exact equiv_refl _
    · change Equiv (listSum (cells.map (main x))) (if x = h then listSum (cells.map (main h)) else zero)
      rw [if_neg same]
      refine equiv_trans (listSum_map_congr cells (main x) (fun _ => zero) (fun y _ => ?_))
        (equiv_trans (EntropyTaylor.listSum_const cells zero) (mul_zero _))
      rw [show main x y = zero from if_neg (fun active => same active.1)]
      exact equiv_refl _
  have matrix : Equiv (listSum (cells.map (fun x => listSum (cells.map (fun y => add (main x y) error)))))
      (add (mul (qreal F) (nats (objective.score w)))
        (qreal (QProb.scale (targetUniqueScoreConstant n D N padding off k) R))) := by
    let eachError := mul (qreal (QProb.ofNat N)) error
    refine equiv_trans (listSum_map_congr cells _ (fun x => add (listSum (cells.map (main x))) eachError)
      (fun x _ => equiv_trans (listSum_map_add cells (main x) (fun _ => error))
        (add_congr (equiv_refl _) (EntropyTaylor.listSum_const cells error)))) ?_
    refine equiv_trans (listSum_map_add cells _ _) (add_congr rows ?_)
    refine equiv_trans (EntropyTaylor.listSum_const cells eachError) ?_
    change Equiv (mul (qreal (QProb.ofNat N)) (mul (qreal (QProb.ofNat N)) error)) _
    refine equiv_trans (mul_congr (equiv_refl _) (mulReal _ _)) (equiv_trans (mulReal _ _) (eqReal ?_))
    simp only [targetUniqueScoreConstant,C₁,C₂,C,S,QProb.Equiv,QProb.mul,QProb.ofNat,QProb.scale,Nat.one_mul]
    ac_rfl
  have supremum := (objective.value_is_supremum pivot).1 w
  have lnSign := le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
  have capped := mul_le_mul_nonnegative (qNonneg F) (mul_le_mul_nonnegative_right lnSign supremum)
  have rearrange : Equiv (mul (qreal F) (mul (objective.value pivot) lnTwo))
      (mul (targetFlipCoefficient code target positive h hIn maximal (k+2) pivot) (qreal (oddsPower r (k+2)))) := by
    let root := oddsPower q.inv.toQProb (k+1)
    let scale := qreal (oddsPower r (k+2))
    let obj := mul (objective.value pivot) lnTwo
    have coeff : Equiv (targetFlipCoefficient code target positive h hIn maximal (k+2) pivot)
        (mul (qreal root) obj) := by
      unfold targetFlipCoefficient
      rw [show k+2-1 = k+1 by omega]
      exact equiv_refl _
    refine equiv_trans (mul_congr (equiv_symm (mulReal root (oddsPower r (k+2)))) (equiv_refl obj)) ?_
    refine equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (mul_comm scale obj)) ?_)
    exact equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (equiv_symm coeff) (equiv_refl _))
  exact le_trans ((le_congr (equiv_refl _) matrix).mp raw)
    (add_le_add ((le_congr (equiv_refl _) rearrange).mp capped) (le_refl _))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
