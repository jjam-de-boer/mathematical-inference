import Thesis.Probability.ConstructiveRealEntropyQuadratic
import Thesis.Probability.Distros.SharedSeedDominantTransfer

/-!
The modal seed readout is close to uniform by a linear probability
estimate. Shannon's entropy deficit around a uniform law is quadratic
in that estimate. For any seed already at or below the cost of the
uniform seed, the conditional entropy of the readout, and hence all
non-dominant seed weight, are controlled by that same quadratic bound.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProduct

local instance quadraticWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

def modalTaylorRadius : QProb :=
  QProb.mul ⟨code.grid.cells.length, 2, by decide⟩ (QProb.scale (n + 2) (code.rejection model))

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} :
    LE (qreal a) (qreal b) ↔ QProb.LE a b :=
  (ofSignedRatio_le_iff _ _).trans (SignedRatio.toSignedRatio_le_iff _ _)

private theorem qreal_mul (a b : QProb) : Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- If the seed already beats the deterministic uniform proposal,
everything lost by keeping only its modal word is bounded by the
difference between that word's entropy and the uniform entropy. -/
theorem modalLoss_le_of_cost_le (competitive : ExactLog.LE model.cost code.logSize) :
    ExactLog.LE (code.modalLoss model) (ExactLog.sub code.logSize (code.modalEntropy model)) := by
  apply (ExactLog.add_le_add_left_iff _ _ _).mp
  exact (ExactLog.le_congr (code.modal_entropy_chain model) (ExactLog.equiv_symm (ExactLog.add_sub_cancel _ _))).mp competitive

/-- The non-dominant seed weight is at most `15 r²`. The factor 15 uses the elementary finite bound `1/ln 2 ≤ 3`
and a natural-unit bound `5 r²`. It is independent of seed support size. -/
theorem outsideMass_le_square {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (small : QProb.LE (code.modalTaylorRadius model) ⟨1, 4, by decide⟩) :
    QProb.LE (code.outsideMass model)
      (QProb.scale 15 (QProb.mul (code.modalTaylorRadius model) (code.modalTaylorRadius model))) := by
  let r := code.modalTaylorRadius model
  let square := mul (qreal r) (qreal r)
  let bits := (ExactLog.sub code.logSize (code.modalEntropy model)).interpret
  let coeff := RationalLogSecant.limit
  have lower : LE (qreal (code.outsideMass model)) bits :=
    le_trans (code.outsideMass_le_modalLoss model)
      (ExactLog.interpret_mono (code.modalLoss_le_of_cost_le model competitive))
  have natural := EntropyTaylor.uniformDeficit_le_radius_square code.grid code.positive
    (model.seed.map (code.modal model)) (code.modalSupport model) (QProb.scale (n + 2) (code.rejection model))
    small (code.modal_pmf_error model fit)
  have coeffPos : LE zero coeff := le_trans ((qreal_le).mpr (QProb.zero_le QProb.one)) RationalLogSecant.one_le_limit
  have estimated := mul_le_mul_nonnegative coeffPos natural
  have canceled : Equiv (mul coeff (mul bits lnTwo)) bits :=
    equiv_trans (mul_congr (equiv_refl _) (mul_comm bits lnTwo))
      (equiv_trans (equiv_symm (mul_assoc _ _ _))
        (equiv_trans (mul_congr coefficient_mul_lnTwo (equiv_refl _)) (one_mul _)))
  have capCoeff : LE (mul coeff (qreal (QProb.ofNat 5))) (qreal (QProb.ofNat 15)) := by
    have order := mul_le_mul_nonnegative_right ((qreal_le).mpr (QProb.zero_le (QProb.ofNat 5)))
      RationalLogSecant.limit_le_three
    exact (le_congr (equiv_refl _) (qreal_mul (QProb.ofNat 3) (QProb.ofNat 5))).mp order
  have limit := le_trans ((le_congr canceled (equiv_symm (mul_assoc _ _ _))).mp estimated)
    (mul_le_mul_nonnegative_right (square_nonnegative (qreal r)) capCoeff)
  have endform : Equiv (mul (qreal (QProb.ofNat 15)) square)
      (qreal (QProb.scale 15 (QProb.mul r r))) := by
    refine equiv_trans (mul_congr (equiv_refl _) (qreal_mul r r)) (equiv_trans
      (qreal_mul (QProb.ofNat 15) _) ((ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr ?_)))
    simp only [QProb.Equiv, QProb.ofNat, QProb.scale, QProb.mul, Nat.one_mul]
  exact qreal_le.mp (le_trans lower ((le_congr (equiv_refl _) endform).mp limit))

/-- A common exact radius, for all seed laws, that gives positive room
in every modal cell. It is intentionally conservative, and depends
only on the number of bits and accepted words. -/
def quadraticRejectionRadius : QProb :=
  let size := code.grid.cells.length
  ⟨1, 60 * size * size * (n + 2),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) code.positive) code.positive) (by omega)⟩

/-- The conservative near-certainty radius gives every dominant
label a positive weight floor and puts its conditional rejection
below the level possible for a rejected mode. -/
theorem quadraticDominant_geometry {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    let floor : QProb := ⟨1,4*code.grid.cells.length,Nat.mul_pos (by decide) code.positive⟩
    (∀ word ∈ code.grid.cells,
      QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model word)) ∧
    QProb.LT (QProb.scale (n+1) (QProb.div (code.rejection model) floor Nat.zero_lt_one)) QProb.one ∧
    QProb.LE (code.outsideMass model)
      (QProb.scale 15 (QProb.mul (code.modalTaylorRadius model) (code.modalTaylorRadius model))) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let e := QProb.scale (n+2) d
  let r := code.modalTaylorRadius model
  let halfCell : QProb := ⟨1, 2*N, Nat.mul_pos (by decide) code.positive⟩
  let floor : QProb := ⟨1, 4*N, Nat.mul_pos (by decide) code.positive⟩
  have floorPos : 0 < floor.num := Nat.zero_lt_one
  have one_le_N : 1 ≤ N := code.positive
  have radiusBudget : e.num * (60 * N * N) ≤ d.den := by
    change d.num * (60 * N * N * (n+2)) ≤ 1 * d.den at near
    simpa only [e, QProb.scale, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using near
  have eSmall : QProb.LE e halfCell := by
    change e.num * (2*N) ≤ 1 * e.den
    rw [Nat.one_mul]
    have factor : 2*N ≤ 60*N*N := by
      have nd := Nat.mul_le_mul_left 60 one_le_N
      exact Nat.mul_le_mul_right N (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left e.num factor) radiusBudget
  have rSmall : QProb.LE r ⟨1, 4, by decide⟩ := by
    change (N * e.num) * 4 ≤ 1 * (2 * e.den)
    have scaled := Nat.mul_le_mul_left 2 eSmall
    simpa only [halfCell, QProb.LE, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      show 4 = 2*2 from rfl] using scaled
  have rTiny : QProb.LE r floor := by
    change (N * e.num) * (4*N) ≤ 1 * (2 * e.den)
    have compare : 4*N*N ≤ 60*N*N :=
      Nat.mul_le_mul_right N (Nat.mul_le_mul_right N (by decide : 4 ≤ 60))
    have bound := Nat.le_trans (Nat.mul_le_mul_left e.num compare) radiusBudget
    exact Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound)
      (by change d.den ≤ 1 * (2 * d.den); omega)
  have scalar : QProb.LE (QProb.scale 15 r) QProb.one := by
    -- Use the stronger radius bound to pay the whole entropy allowance.
    change (15*(N*e.num))*1 ≤ 1*(2*e.den)
    rw [Nat.mul_one, Nat.one_mul]
    have factor : 15*N ≤ 60*N*N := by
      have hn := Nat.mul_le_mul_left 60 one_le_N
      exact Nat.mul_le_mul_right N (by omega)
    have bounded := Nat.le_trans (Nat.mul_le_mul_left e.num factor) radiusBudget
    exact Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bounded) (by change d.den ≤ 2 * d.den; omega)
  let allowance := QProb.scale 15 (QProb.mul r r)
  have allowance_le_floor : QProb.LE allowance floor := by
    have compare := QProb.mul_le_mul scalar rTiny
    refine QProb.le_congr (show QProb.Equiv (QProb.mul (QProb.scale 15 r) r) allowance from ?_)
      (QProb.one_mul _) compare
    simp only [allowance, QProb.Equiv, QProb.mul, QProb.scale, Nat.mul_assoc]
  have outside := code.outsideMass_le_square model fit competitive rSmall
  have room (word : Word n) (listed : word ∈ code.grid.cells) :
      QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model word) := by
    have halfPlus : QProb.Equiv (QProb.add halfCell halfCell) ⟨1, N, code.positive⟩ := by
      simp only [QProb.Equiv, QProb.add, halfCell, Nat.one_mul, ← Nat.add_mul]
      change 4 * N * N = (2*N) * (2*N)
      rw [show 4 = 2*2 from rfl]
      ac_rfl
    have floorPlus : QProb.Equiv (QProb.add floor floor) halfCell := by
      simp only [QProb.Equiv, QProb.add, floor, halfCell, Nat.one_mul, ← Nat.add_mul]
      change 8 * N * (2*N) = (4*N) * (4*N)
      rw [show 8 = 2*4 from rfl, show 4 = 2*2 from rfl]
      ac_rfl
    have halfLe := le_cancel_common (QProb.le_trans (QProb.add_le_add (QProb.le_refl halfCell) eSmall)
      (QProb.le_congr (QProb.equiv_symm halfPlus) (QProb.equiv_refl _) (code.modal_pmf_error model fit word listed).2))
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) floorPlus
      (QProb.add_le_add (QProb.le_refl floor) (QProb.le_trans outside allowance_le_floor))) halfLe
  have small : QProb.LT (QProb.scale (n + 1) (QProb.div d floor floorPos)) QProb.one := by
    change ((n+1)*(d.num*(4*N))) * 1 < 1 * (d.den*1)
    have step := Nat.mul_le_mul_right (d.num * (4*N)) (Nat.le_succ (n+1))
    have factor : (4*N)*2 ≤ 60*N*N := by
      have hn := Nat.mul_le_mul_left 60 one_le_N
      rw [Nat.mul_comm (4*N) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right N (by omega)
    have order := Nat.le_trans (Nat.mul_le_mul_left e.num factor) radiusBudget
    have low : 2 * ((n+1)*(d.num*(4*N))) ≤ d.den := by
      have enlarged := Nat.mul_le_mul_left 2 step
      have matched : 2 * ((n+2)*(d.num*(4*N))) ≤ d.den := by
        simpa only [e, QProb.scale, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using order
      exact Nat.le_trans enlarged matched
    have positiveDen := d.den_pos
    simp only [Nat.mul_one, Nat.one_mul]
    omega
  exact ⟨room, small, outside⟩

/-- A quadratic transfer bound for every protocol competitive with the
uniform deterministic seed. The local component budget is at most
`4 N delta` and the weighted sum of local budgets is exactly `delta`.
The other transfers have total mass at most `15 r²`. -/
theorem transfer_le_quadratic {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let r := code.modalTaylorRadius model
    QProb.LE (code.transfer model) (QProb.add (QProb.scale 15 (QProb.mul r r))
      (QProb.scale (n*n*(4*N)) (QProb.mul d d))) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let floor : QProb := ⟨1,4*N,Nat.mul_pos (by decide) code.positive⟩
  let floorPos : 0 < floor.num := Nat.zero_lt_one
  obtain ⟨room, small, outside⟩ := code.quadraticDominant_geometry model fit competitive near
  have previous := code.transfer_le_of_dominant model floor floorPos room small
  have controlled : QProb.Equiv (QProb.mul (QProb.scale (n*n) (QProb.div d floor floorPos)) d)
      (QProb.scale (n*n*(4*N)) (QProb.mul d d)) := by
    simp only [QProb.Equiv, QProb.mul, QProb.scale, QProb.div, floor, Nat.mul_one]
    ac_rfl
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) controlled)
    (QProb.le_trans previous (QProb.add_le_add outside (QProb.le_refl _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
