import Thesis.Probability.Distros.SharedSeedFrontierPrecision

/-!
# Decoding a maximum clique from one frontier approximation

The hypotheses refer only to a declared tolerance and the meaning of
an approximately optimal value. The executable decoder scans candidate
widths and tests exact rational inequalities. A half-spacing margin
accepts the correct width and excludes every larger one. The argument
still applies to unreduced fractions and to a rational infimum without
an attaining protocol.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision

private def qcube (d : QProb) : QProb := QProb.mul d (QProb.mul d d)

private def widthGap (size low high : Nat) (positive : 0 < low) (order : low ≤ high) : QProb :=
  ⟨size*size*(high-low),2*low*high,Nat.mul_pos (Nat.mul_pos (by decide) positive) (Nat.lt_of_lt_of_le positive order)⟩

private theorem widthGap_lower (n size low high : Nat) (lp : 0 < low) (below : low < high)
    (bounded : high ≤ n) :
    QProb.LE (uniformGap n size (Nat.lt_of_lt_of_le (Nat.lt_trans lp below) bounded))
      (widthGap size low high lp (Nat.le_of_lt below)) := by
  have atLeastOne : 1 ≤ high-low := Nat.sub_pos_of_lt below
  have denominators : 2*low*high ≤ 2*n*n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt below) bounded)) bounded
  change (size*size)*(2*low*high) ≤ (size*size*(high-low))*(2*n*n)
  exact Nat.mul_le_mul (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (size*size) atLeastOne) denominators

private theorem candidate_gap (size low high : Nat) (positive : 0 < low) (order : low ≤ high) (d : QProb) :
    SignedRatio.Equiv (SignedRatio.sub (candidate size high (Nat.lt_of_lt_of_le positive order) d)
      (candidate size low positive d)) (QProb.mul (widthGap size low high positive order) (qcube d)).toSignedRatio := by
  let x := d.toSignedRatio
  let m := SignedRatio.mul x (SignedRatio.mul x x)
  let a := normalizedCubic size high (Nat.lt_of_lt_of_le positive order)
  let b := normalizedCubic size low positive
  let q := SignedRatio.mul (⟨size-1,2,by decide⟩ : QProb).toSignedRatio (SignedRatio.mul x x)
  change SignedRatio.Equiv (SignedRatio.sub (SignedRatio.add q (SignedRatio.mul a m))
    (SignedRatio.add q (SignedRatio.mul b m))) _
  refine SignedRatio.equiv_trans (SignedRatio.sub_add_sub _ _ _ _) ?_
  refine SignedRatio.equiv_trans (SignedRatio.add_congr ((SignedRatio.sub_equiv_zero_iff _ _).mpr
    (SignedRatio.equiv_refl q)) (SignedRatio.equiv_refl _)) ?_
  refine SignedRatio.equiv_trans (SignedRatio.equiv_trans (SignedRatio.add_comm _ _) (SignedRatio.add_zero _)) ?_
  refine SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.sub_mul a b m)) ?_
  have factor : (qcube d).toSignedRatio = m := by simp only [qcube,m,x,QProb.toSignedRatio_mul]
  rw [QProb.toSignedRatio_mul, factor]
  exact SignedRatio.mul_congr (normalizedCubic_gap size low high positive order) (SignedRatio.equiv_refl _)

private theorem scaled_tolerance_gap (n size : Nat) (positive : 0 < n) :
    QProb.Equiv (QProb.scale 8 (tolerance n size positive))
      (QProb.mul (uniformGap n size positive) (qcube (budget n size))) := by
  let d := budgetDenominator n size
  change (8*(size*size))*((2*n*n)*(d*(d*d))) = (size*size*(1*(1*1)))*(16*n*n*(d*(d*d)))
  have timesTwo : 16 = 8*2 := rfl
  rw [timesTwo]
  simp only [Nat.mul_one]
  ac_rfl

/-- The gap theorem at the actual query scale. The displayed `8` is
chosen to leave space for the analytic remainder and the oracle error. -/
theorem candidates_separated (n size low high : Nat) (positive : 0 < low) (below : low < high) (bounded : high ≤ n) :
    let np := Nat.lt_of_lt_of_le (Nat.lt_trans positive below) bounded
    let e := budget n size
    SignedRatio.LE (QProb.scale 8 (tolerance n size np)).toSignedRatio
      (SignedRatio.sub (candidate size high (Nat.lt_trans positive below) e) (candidate size low positive e)) := by
  let np := Nat.lt_of_lt_of_le (Nat.lt_trans positive below) bounded
  have gaps := QProb.mul_le_mul (widthGap_lower n size low high positive below bounded) (QProb.le_refl (qcube (budget n size)))
  exact (SignedRatio.le_congr (QProb.toSignedRatio_congr (QProb.equiv_symm (scaled_tolerance_gap n size np)))
    (SignedRatio.equiv_symm (candidate_gap size low high positive (Nat.le_of_lt below) (budget n size)))).mp
    ((SignedRatio.toSignedRatio_le_iff _ _).mpr gaps)

/-- A direct signed cross multiplication comparison. It has a finite
Boolean result for any answer, including an out-of-tolerance answer. -/
def compareRat (cut reported : SignedRatio) : Bool :=
  decide (cut.num * (reported.den : Int) ≤ reported.num * (cut.den : Int))

theorem compareRat_true (cut reported : SignedRatio) : compareRat cut reported = true ↔ SignedRatio.LE cut reported := by
  simp only [compareRat, decide_eq_true_eq, SignedRatio.le_iff_cross]

private def crosses (n size : Nat) (positive : 0 < n) (reported : SignedRatio) (index : Nat) : Bool :=
  let value := candidate size (index+1) (Nat.zero_lt_succ index) (budget n size)
  compareRat (SignedRatio.sub value (QProb.scale 4 (tolerance n size positive)).toSignedRatio) reported

/-- Search from the largest width down, with `0` the fallback when no
tested width passes. The width iterator has at most `n` iterations. -/
def lastCrossing (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if test k then k+1 else lastCrossing test k

theorem lastCrossing_unique (test : Nat → Bool) (bound index : Nat) (valid : index < bound)
    (yes : test index = true) (no : ∀ later, index < later → later < bound → test later = false) :
    lastCrossing test bound = index+1 := by
  induction bound with
  | zero => omega
  | succ k ih =>
    by_cases same : index = k
    · subst index
      simp [lastCrossing,yes]
    · have failed := no k (by omega) (by omega)
      simp only [lastCrossing,failed,Bool.false_eq_true,if_false]
      exact ih (by omega) (fun later larger before => no later larger (by omega))

/-- The numerical decoder uses the exact half-spacing offsets. -/
def decode (n size : Nat) (positive : 0 < n) (reported : SignedRatio) : Nat :=
  lastCrossing (crosses n size positive reported) n

private theorem scale_order (t : QProb) {a b : Nat} (ordered : a ≤ b) :
    SignedRatio.LE (QProb.scale a t).toSignedRatio (QProb.scale b t).toSignedRatio :=
  (SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.le_of_same_den (p := QProb.scale a t) (q := QProb.scale b t)
    rfl (Nat.mul_le_mul_right _ ordered))

private theorem add_scales (t : QProb) (a b : Nat) :
    SignedRatio.Equiv (SignedRatio.add (QProb.scale a t).toSignedRatio (QProb.scale b t).toSignedRatio)
      (QProb.scale (a+b) t).toSignedRatio := by
  rw [← QProb.toSignedRatio_add]
  exact QProb.toSignedRatio_congr (QProb.equiv_trans (QProb.add_mk_same_den t.den t.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul]))

private theorem scaled_strict (t : QProb) (positive : 0 < t.num) :
    ¬ SignedRatio.LE (QProb.scale 8 t).toSignedRatio (QProb.scale 7 t).toSignedRatio := by
  intro impossible
  have order := (SignedRatio.toSignedRatio_le_iff _ _).mp impossible
  change (8*t.num)*t.den ≤ (7*t.num)*t.den at order
  have less := Nat.le_of_mul_le_mul_right order t.den_pos
  have := Nat.le_of_mul_le_mul_right less positive
  omega

/-- Decode the width from the proved two-sided answer band. The proof
uses a one-sided scan so it never needs to reduce input fractions or
form the real-valued entropy frontier. -/
theorem decode_of_band (n size width : Nat) (positive : 0 < width) (bounded : width ≤ n) (nonempty : 0 < size)
    (reported : SignedRatio)
    (band : let b := candidate size width positive (budget n size)
            let t := tolerance n size (Nat.lt_of_lt_of_le positive bounded)
            SignedRatio.LE b (SignedRatio.add reported (QProb.scale 2 t).toSignedRatio) ∧
              SignedRatio.LE reported (SignedRatio.add b (QProb.scale 3 t).toSignedRatio)) :
    decode n size (Nat.lt_of_lt_of_le positive bounded) reported = width := by
  let np := Nat.lt_of_lt_of_le positive bounded
  let b := candidate size width positive (budget n size)
  let t := tolerance n size np
  obtain ⟨low, high⟩ := band
  have indexWidth : (width-1)+1 = width := Nat.sub_add_cancel positive
  change lastCrossing (crosses n size np reported) n = width
  rw [← indexWidth]
  apply lastCrossing_unique
  · omega
  · unfold crosses
    simp only [compareRat_true, indexWidth]
    apply (SignedRatio.sub_le_iff_le_add b (QProb.scale 4 t).toSignedRatio reported).mpr
    exact SignedRatio.le_trans low (SignedRatio.add_le_add (SignedRatio.le_refl reported)
      (scale_order t (by decide : 2 ≤ 4)))
  · intro j later bound
    unfold crosses
    apply Bool.eq_false_iff.mpr
    intro checked
    let bigger := candidate size (j+1) (Nat.zero_lt_succ j) (budget n size)
    have step : SignedRatio.LE bigger (SignedRatio.add (QProb.scale 4 t).toSignedRatio reported) :=
      (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.add_comm _ _)).mp
        ((SignedRatio.sub_le_iff_le_add bigger (QProb.scale 4 t).toSignedRatio reported).mp
          ((compareRat_true _ _).mp checked))
    have against := SignedRatio.le_trans step (SignedRatio.add_le_add (SignedRatio.le_refl _) high)
    have shifted : SignedRatio.LE bigger (SignedRatio.add (QProb.scale 7 t).toSignedRatio b) := by
      refine (SignedRatio.le_congr (SignedRatio.equiv_refl _) ?_).mp against
      refine SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) (SignedRatio.add_comm _ _)) ?_
      exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.add_assoc _ _ _))
        (SignedRatio.add_congr (add_scales t 4 3) (SignedRatio.equiv_refl _))
    have tooClose := (SignedRatio.sub_le_iff_le_add bigger b (QProb.scale 7 t).toSignedRatio).mpr shifted
    have apart := candidates_separated n size width (j+1) positive (by omega) bound
    exact scaled_strict t (tolerance_pos n size np nonempty) (SignedRatio.le_trans apart tooClose)

open MotzkinStraus

/-- One approximate saving at the emitted rational budget determines
the clique number. The graph supplied here has an edge. On edgeless
inputs the clique number is decidable directly from the vertex count. -/
theorem recover_with_one_answer {n : Nat} (graph : Graph (Fin n)) (largest : graph.LargestClique)
    (a b : Fin n) (edge : graph.edge a b = true) (reported : SignedRatio)
    (fits : let code := GraphCode.code graph
      Answers code (budget n code.grid.cells.length)
        (tolerance n code.grid.cells.length (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)) reported) :
    decode n (GraphCode.code graph).grid.cells.length (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt) reported =
      largest.vertices.length := by
  let code := GraphCode.code graph
  have many := GraphCode.multiple_of_edge graph a b edge
  have positive : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  have bounded : largest.vertices.length ≤ n := by
    have fits := ConstructivePermutation.length_le_of_nodup_subset (right := List.finRange n)
      (graph.clique_nodup largest.clique) (fun i _ => List.mem_finRange i)
    simpa only [List.length_finRange] using fits
  have exactWidth := GraphCode.maxFlipCliqueSize_eq graph largest
  have widthBound : code.maxFlipCliqueSize ≤ n := exactWidth.symm ▸ bounded
  have decoded := decode_of_band n code.grid.cells.length code.maxFlipCliqueSize (code.maxFlipClique_positive many)
    widthBound code.positive reported (answer_band code many positive reported fits)
  exact decoded.trans exactWidth

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision
