import Thesis.Causality.ResponseParityCommonScale
import Thesis.Causality.BoundedMonomialEquations

namespace Thesis.Causality.ResponseParityMeasurement.EqualQuotas

open Probability FiniteProbRecord ThreeArmProduct QualitativeTies

/-!
# Fixed report quotas for small response rates

A report row can advertise a prescribed all-pass probability and divide
the remaining mass equally among its failure labels. For three tested
arms with pass probabilities at most one third, the quotas suffice
whenever the product of those rates matches the advertised all-pass
probability. Two arms can each pass with probability up to one half.
That case uses a virtual third arm that always passes
and whose failure label has mass zero.

The proof bounds each forced failure block by the probability of passing
an arm outside that block. Every inequality is on common-denominator counts.
-/

private def slots (thirdActive : Bool) : Nat := if thirdActive then 3 else 2

/-- A sufficient per-arm bound on the pass rate for the equal failure quotas. -/
def passLimit (thirdActive : Bool) : QProb :=
  ⟨1, slots thirdActive, by cases thirdActive <;> decide⟩

/-- All-pass gets its prescribed mass. The other mass is split equally
among two or three failure labels, according to the declared arity. -/
def report (thirdActive : Bool) (pass : BoundedRate) : FiniteProbRecord (Route 3) where
  atoms := [(none, slots thirdActive * pass.val.num),
    (some 0, pass.val.den - pass.val.num), (some 1, pass.val.den - pass.val.num),
    (some 2, if thirdActive then pass.val.den - pass.val.num else 0)]
  den := slots thirdActive * pass.val.den
  den_pos := Nat.mul_pos (by cases thirdActive <;> decide) pass.val.den_pos
  total_mass := by
    have unit : pass.val.num ≤ pass.val.den := by
      simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using pass.property
    cases thirdActive <;> dsimp [slots, totalMass] <;> omega

theorem report_all_pass (thirdActive : Bool) (pass : BoundedRate) :
    ((report thirdActive pass).probVal Option.isNone).Equiv pass.val := by
  change (slots thirdActive * pass.val.num + 0) * pass.val.den =
    pass.val.num * (slots thirdActive * pass.val.den)
  rw [Nat.add_zero]
  ac_rfl

variable (factors : Fin 3 → FiniteProbRecord Bool) (demand : Word 3)

private def panel := FiniteProduct.record 3 (fun _ => Bool) factors

/-- The probability that the named arm meets its demand. -/
def passRate (arm : Fin 3) : QProb := (factors arm).probVal (singletonEvent (demand arm))

private def commonPassing (reports : FiniteProbRecord (Route 3)) (arm : Fin 3) : QProb :=
  ⟨commonAllPass factors demand reports + (commonFailureCells factors demand reports).failuresWhilePassing arm,
    reports.den * (panel factors).den, Nat.mul_pos reports.den_pos (panel factors).den_pos⟩

private theorem common_passing_eq (reports : FiniteProbRecord (Route 3)) (arm : Fin 3) :
    (commonPassing factors demand reports arm).Equiv (passRate factors demand arm) := by
  let event : Event (Word 3) := fun word => word arm == demand arm
  have asProduct : (commonPassing factors demand reports arm).Equiv ((panel factors).probVal event) := by
    simp only [QProb.Equiv, commonPassing, commonAllPass, commonFailureCells,
      ThreeFailureMasses.failuresWhilePassing_scale, ← Nat.mul_add, passing_count, probVal, panel, event]
    ac_rfl
  refine QProb.equiv_trans asProduct ?_
  have event_eq : event = fun word => singletonEvent (demand arm) (word arm) := by
    funext word
    dsimp [event, singletonEvent]
    cases word arm <;> cases demand arm <;> rfl
  rw [event_eq]
  exact FiniteProduct.record_coordinate_probVal 3 Bool factors arm (singletonEvent (demand arm))

private theorem common_passing_bound (reports : FiniteProbRecord (Route 3))
    (thirdActive : Bool) (arm : Fin 3) (small : (passRate factors demand arm).LE (passLimit thirdActive)) :
    slots thirdActive * (commonAllPass factors demand reports + (commonFailureCells factors demand reports).failuresWhilePassing arm) ≤
      reports.den * (panel factors).den := by
  have transferred := QProb.le_congr
    (QProb.equiv_symm (common_passing_eq factors demand reports arm)) (QProb.equiv_refl (passLimit thirdActive)) small
  simpa only [QProb.LE, passLimit, commonPassing, Nat.one_mul, Nat.mul_comm (slots thirdActive)] using transferred

private theorem failure_total (thirdActive : Bool) (pass : BoundedRate)
    (same : (FiniteProduct.qProduct 3 (passRate factors demand)).Equiv pass.val) :
    (commonFailureCells factors demand (report thirdActive pass)).total =
      (commonFailureLabels factors (report thirdActive pass)).first +
        (commonFailureLabels factors (report thirdActive pass)).second +
        (commonFailureLabels factors (report thirdActive pass)).third := by
  apply (common_failure_totals_iff factors demand _).mpr
  apply (common_all_pass_iff factors demand _).mpr
  exact QProb.equiv_trans same (QProb.equiv_symm (report_all_pass thirdActive pass))

private theorem mass_total (reports : FiniteProbRecord (Route 3)) :
    commonAllPass factors demand reports + (commonFailureCells factors demand reports).total =
      reports.den * (panel factors).den := by
  simp only [commonAllPass, commonFailureCells, ThreeFailureMasses.scale_total, ← Nat.mul_add, total_count, panel]

/-- Every rate vector with each pass probability at most one third can use the same thirds report
law whenever it has the declared all-pass probability. -/
theorem three_cuts (pass : BoundedRate)
    (same : (FiniteProduct.qProduct 3 (passRate factors demand)).Equiv pass.val)
    (small : ∀ arm, (passRate factors demand arm).LE (passLimit true)) :
    ThreeFailureCuts (commonFailureCells factors demand (report true pass))
      (commonFailureLabels factors (report true pass)) := by
  let reports := report true pass
  let cells := commonFailureCells factors demand reports
  let quotas := commonFailureLabels factors reports
  let allPass := commonAllPass factors demand reports
  have total : cells.total = quotas.first + quotas.second + quotas.third := failure_total factors demand true pass same
  have mass : allPass + cells.total = reports.den * (panel factors).den := mass_total factors demand reports
  have quotaSecond : quotas.second = quotas.first := rfl
  have quotaThird : quotas.third = quotas.first := rfl
  have first := common_passing_bound factors demand reports true 0 (small 0)
  have second := common_passing_bound factors demand reports true 1 (small 1)
  have third := common_passing_bound factors demand reports true 2 (small 2)
  change 3 * (allPass + (cells.onlySecond + cells.onlyThird + cells.secondThird)) ≤ _ at first
  change 3 * (allPass + (cells.onlyFirst + cells.onlyThird + cells.firstThird)) ≤ _ at second
  change 3 * (allPass + (cells.onlyFirst + cells.onlySecond + cells.firstSecond)) ≤ _ at third
  change ThreeFailureCuts cells quotas
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, total⟩

/-- Equal quotas for the two real failure labels also work uniformly.
The virtual third arm has pass probability one and zero failure quota. -/
theorem padded_pair_cuts (pass : BoundedRate)
    (same : (FiniteProduct.qProduct 3 (passRate factors demand)).Equiv pass.val)
    (firstSmall : (passRate factors demand 0).LE (passLimit false))
    (secondSmall : (passRate factors demand 1).LE (passLimit false))
    (thirdCertain : (passRate factors demand 2).Equiv QProb.one) :
    ThreeFailureCuts (commonFailureCells factors demand (report false pass))
      (commonFailureLabels factors (report false pass)) := by
  let reports := report false pass
  let cells := commonFailureCells factors demand reports
  let quotas := commonFailureLabels factors reports
  let allPass := commonAllPass factors demand reports
  have total : cells.total = quotas.first + quotas.second + quotas.third := failure_total factors demand false pass same
  have mass : allPass + cells.total = reports.den * (panel factors).den := mass_total factors demand reports
  have quotaSecond : quotas.second = quotas.first := rfl
  have quotaThird : quotas.third = 0 := Nat.mul_zero _
  have first := common_passing_bound factors demand reports false 0 firstSmall
  have second := common_passing_bound factors demand reports false 1 secondSmall
  have certain := QProb.equiv_trans (common_passing_eq factors demand reports 2) thirdCertain
  have third : allPass + (cells.onlyFirst + cells.onlySecond + cells.firstSecond) =
      reports.den * (panel factors).den := by
    simpa only [QProb.Equiv, commonPassing, QProb.one, Nat.one_mul, Nat.mul_one] using certain
  change 2 * (allPass + (cells.onlySecond + cells.onlyThird + cells.secondThird)) ≤ _ at first
  change 2 * (allPass + (cells.onlyFirst + cells.onlyThird + cells.firstThird)) ≤ _ at second
  have zeroCells : cells.onlyThird + cells.firstThird + cells.secondThird + cells.allThree = 0 := by
    have split : cells.total =
        cells.onlyFirst + cells.onlySecond + cells.onlyThird +
          cells.firstSecond + cells.firstThird + cells.secondThird + cells.allThree := rfl
    omega
  have pairTotal : cells.onlyFirst + cells.onlySecond + cells.firstSecond = quotas.first + quotas.second := by omega
  change ThreeFailureCuts cells quotas
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, total⟩

/-!
## A fixed split for one larger rate

The first label gets a quarter of the total mass. The other failure
labels split the remaining mass after all-pass. The only cut that
needs the first arm's larger bound is the one forcing the other two
labels, whose combined quota is exactly three quarters minus all-pass.
-/

def quarter : QProb := ⟨1, 4, by decide⟩
def threeQuarters : QProb := ⟨3, 4, by decide⟩

/-- Fixed report quotas for a row with one larger passing rate. -/
def asymmetricReport (pass : BoundedRate) (small : pass.val.LE quarter) : FiniteProbRecord (Route 3) where
  atoms := [(none, 8 * pass.val.num), (some 0, 2 * pass.val.den),
    (some 1, 3 * pass.val.den - 4 * pass.val.num), (some 2, 3 * pass.val.den - 4 * pass.val.num)]
  den := 8 * pass.val.den
  den_pos := Nat.mul_pos (by decide) pass.val.den_pos
  total_mass := by
    change pass.val.num * 4 ≤ 1 * pass.val.den at small
    simp only [totalMass]
    omega

theorem asymmetricReport_all_pass (pass : BoundedRate) (small : pass.val.LE quarter) :
    ((asymmetricReport pass small).probVal Option.isNone).Equiv pass.val := by
  change (8 * pass.val.num + 0) * pass.val.den = pass.val.num * (8 * pass.val.den)
  rw [Nat.add_zero]
  ac_rfl

private theorem passing_bound (reports : FiniteProbRecord (Route 3)) (arm : Fin 3)
    (margin : Nat)
    (small : (passRate factors demand arm).LE ⟨margin, 4, by decide⟩) :
    4 * (commonAllPass factors demand reports + (commonFailureCells factors demand reports).failuresWhilePassing arm) ≤
      margin * (reports.den * (panel factors).den) := by
  have bound := QProb.le_congr
    (QProb.equiv_symm (common_passing_eq factors demand reports arm)) (QProb.equiv_refl _) small
  simpa only [QProb.LE, commonPassing, Nat.mul_comm 4] using bound

/-- These sufficient bounds allow a complementary ratio near one half
in the first slot. All six cut inequalities hold for the same report. -/
theorem asymmetric_cuts (pass : BoundedRate) (smallPass : pass.val.LE quarter)
    (same : (FiniteProduct.qProduct 3 (passRate factors demand)).Equiv pass.val)
    (firstBound : (passRate factors demand 0).LE threeQuarters)
    (secondBound : (passRate factors demand 1).LE quarter)
    (thirdBound : (passRate factors demand 2).LE quarter) :
    ThreeFailureCuts (commonFailureCells factors demand (asymmetricReport pass smallPass))
      (commonFailureLabels factors (asymmetricReport pass smallPass)) := by
  let reports := asymmetricReport pass smallPass
  let cells := commonFailureCells factors demand reports
  let quotas := commonFailureLabels factors reports
  let allPass := commonAllPass factors demand reports
  let scale := reports.den * (panel factors).den
  have total : cells.total = quotas.first + quotas.second + quotas.third := by
    apply (common_failure_totals_iff factors demand _).mpr
    apply (common_all_pass_iff factors demand _).mpr
    exact QProb.equiv_trans same (QProb.equiv_symm (asymmetricReport_all_pass pass smallPass))
  have mass : allPass + cells.total = scale := mass_total factors demand reports
  have firstQuota : 4 * quotas.first = scale := by
    change 4 * ((panel factors).den * (2 * pass.val.den + 0)) = (8 * pass.val.den) * (panel factors).den
    rw [Nat.add_zero]
    ac_rfl
  have secondQuota : quotas.first ≤ quotas.second := by
    change (panel factors).den * (2 * pass.val.den + 0) ≤
      (panel factors).den * (3 * pass.val.den - 4 * pass.val.num + 0)
    apply Nat.mul_le_mul_left
    change pass.val.num * 4 ≤ 1 * pass.val.den at smallPass
    omega
  have thirdQuota : quotas.third = quotas.second := rfl
  have first := passing_bound factors demand reports 0 3 firstBound
  have second := passing_bound factors demand reports 1 1 secondBound
  have third := passing_bound factors demand reports 2 1 thirdBound
  change 4 * (allPass + (cells.onlySecond + cells.onlyThird + cells.secondThird)) ≤ 3 * scale at first
  change 4 * (allPass + (cells.onlyFirst + cells.onlyThird + cells.firstThird)) ≤ 1 * scale at second
  change 4 * (allPass + (cells.onlyFirst + cells.onlySecond + cells.firstSecond)) ≤ 1 * scale at third
  change ThreeFailureCuts cells quotas
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, total⟩

end Thesis.Causality.ResponseParityMeasurement.EqualQuotas
