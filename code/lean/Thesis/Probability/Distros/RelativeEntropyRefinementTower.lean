import Thesis.Probability.Distros.RelativeEntropyReferenceLift

/-!
# Successive changes of resolution

A reference supplies the conditional law in every live class. If the
intermediate reference is its pushforward, lifting a top law in two
steps agrees with lifting directly. A zero reference mass stays zero
throughout, so the proof never divides by a null class.
-/

namespace Thesis.Probability.Distros.ReferenceRefinement

open FiniteProbRecord

variable {A : Type u} {B : Type v} {C : Type w} [DecidableEq A] [DecidableEq B] [DecidableEq C]

private theorem mul_eq_zero_of_left {a : QProb} (null : a.num = 0) (b : QProb) :
    QProb.Equiv (QProb.mul a b) QProb.zero := by
  simp only [QProb.Equiv, QProb.mul, QProb.zero, null, Nat.zero_mul]

private theorem mul_cancel_right {a b d : QProb} (positive : 0 < d.num)
    (same : QProb.Equiv (QProb.mul a d) (QProb.mul b d)) : QProb.Equiv a b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos positive d.den_pos)
  calc
    _ = (a.num * d.num) * (b.den * d.den) := by ac_rfl
    _ = (b.num * d.num) * (a.den * d.den) := same
    _ = _ := by ac_rfl

private theorem absCont_zero {X : Type x} [DecidableEq X] (p q : Distro X) (grid : EntropyGrid X)
    (supported : p.AlmostSurely (fun cell => cell ∈ grid.cells))
    (absolute : p.GridAbsolutelyContinuous q grid)
    (x : X) (null : (q.pmf x).num = 0) : (p.pmf x).num = 0 := by
  by_cases listed : x ∈ grid.cells
  · apply Nat.eq_zero_of_not_pos
    intro live
    have qLive := absolute x listed live
    rw [null] at qLive
    exact Nat.lt_irrefl _ qLive
  · exact (QProb.equiv_num_zero_iff (p.pmf_zero_of_almostSure_ne x
      (fun atom seen live same => listed (same ▸ supported atom seen live)))).mpr rfl

private theorem singleton_live_fibre {X : Type x} {Y : Type y} [DecidableEq X] [DecidableEq Y]
    (law : Distro X) (f : X → Y) (cell : X) (live : 0 < (law.pmf cell).num) :
    law.record.EventPositive (fibreEvidence f (f cell)) := by
  have monotone := law.record.probVal_mono (singletonEvent cell) (fibreEvidence f (f cell))
    (fun x seen => by
      have atCell : x = cell := of_decide_eq_true seen
      rw [atCell]
      exact decide_eq_true rfl)
  exact Nat.lt_of_lt_of_le live (Nat.le_of_mul_le_mul_right monotone law.record.den_pos)

private theorem pmf_mul_balance {X : Type x} [DecidableEq X] (p q : Distro X)
    (grid : EntropyGrid X) (pSupport : p.AlmostSurely (fun cell => cell ∈ grid.cells))
    (absolute : p.GridAbsolutelyContinuous q grid) (f : X → B) (cell : X)
    (rows : ∀ (pLive : p.record.EventPositive (fibreEvidence f (f cell)))
      (qLive : q.record.EventPositive (fibreEvidence f (f cell))),
      (fibreConditional p f (f cell) pLive).SameLaw (fibreConditional q f (f cell) qLive)) :
    QProb.Equiv (QProb.mul (p.pmf cell) ((q.map f).pmf (f cell)))
      (QProb.mul ((p.map f).pmf (f cell)) (q.pmf cell)) := by
  let event := fibreEvidence f (f cell)
  have pMap : QProb.Equiv ((p.map f).pmf (f cell)) (p.record.probVal event) := p.map_pmf f _
  have qMap : QProb.Equiv ((q.map f).pmf (f cell)) (q.record.probVal event) := q.map_pmf f _
  have pSplit := fibre_mass_split p f (f cell) (singletonEvent cell)
  have qSplit := fibre_mass_split q f (f cell) (singletonEvent cell)
  rw [fibre_event_eq f (f cell) cell rfl] at pSplit qSplit
  apply (fun equivalent => QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) qMap)
    (QProb.equiv_trans equivalent (QProb.mul_congr (QProb.equiv_symm pMap) (QProb.equiv_refl _))))
  by_cases pLive : p.record.EventPositive event
  · by_cases qLive : q.record.EventPositive event
    · rw [dif_pos pLive] at pSplit
      rw [dif_pos qLive] at qSplit
      let pMass := p.record.probVal event
      let qMass := q.record.probVal event
      let row := (fibreConditional q f (f cell) qLive).record.probVal (singletonEvent cell)
      have conditional := rows pLive qLive (singletonEvent cell)
      exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_trans pSplit
        (QProb.mul_congr (QProb.equiv_refl _) conditional)) (QProb.equiv_refl _)) <|
        QProb.equiv_trans (QProb.mul_assoc pMass row qMass) <|
        QProb.mul_congr (QProb.equiv_refl _) <|
          QProb.equiv_trans (QProb.mul_comm _ _) (QProb.equiv_symm qSplit)
    · rw [dif_neg qLive] at qSplit
      have qNull := (QProb.equiv_num_zero_iff qSplit).mpr rfl
      have pNull := absCont_zero p q grid pSupport absolute cell qNull
      exact QProb.equiv_trans (mul_eq_zero_of_left pNull _)
        (QProb.equiv_symm (QProb.equiv_trans (QProb.mul_comm _ _) (mul_eq_zero_of_left qNull _)))
  · rw [dif_neg pLive] at pSplit
    exact QProb.equiv_trans (mul_eq_zero_of_left ((QProb.equiv_num_zero_iff pSplit).mpr rfl) _)
      (QProb.equiv_symm (mul_eq_zero_of_left (Nat.eq_zero_of_not_pos (show ¬ 0 < (p.record.probVal event).num from pLive)) _))

/-- The probability of a fine cell is scaled by the same factor as its
class. The cleared identity holds also when one of the masses vanishes. -/
theorem lift_balance (R : ReferenceRefinement A B) (coarse : R.Coarse) (cell : A) :
    QProb.Equiv (QProb.mul ((R.lift coarse).val.pmf cell) (R.coarseReference.pmf (R.meaning cell)))
      (QProb.mul (coarse.val.pmf (R.meaning cell)) (R.reference.pmf cell)) := by
  let p := R.lift coarse
  have balance := pmf_mul_balance p.val R.reference R.source p.property.1 p.property.2 R.meaning cell
    (by
      intro pLive qLive
      by_cases listed : R.meaning cell ∈ R.target.cells
      · obtain ⟨_, same⟩ := R.lift_retainsReferenceRows coarse (R.meaning cell) listed pLive
        exact same
      · have supported := (R.project p).property.1
        have null := (R.project p).val.pmf_zero_of_almostSure_ne (R.meaning cell)
          (fun atom seen live same => listed (same ▸ supported atom seen live))
        exact False.elim (Nat.lt_irrefl _ ((QProb.equiv_num_pos_iff null).mp
          ((QProb.equiv_num_pos_iff (p.val.map_pmf R.meaning _)).mpr pLive))))
  exact QProb.equiv_trans balance (QProb.mul_congr (R.project_lift coarse (singletonEvent _)) (QProb.equiv_refl _))

/-- The reference on intermediate cells is inherited from the source. -/
def next (R : ReferenceRefinement A B) (grid : EntropyGrid C) (g : B → C)
    (covers : ∀ b ∈ R.target.cells, g b ∈ grid.cells) : ReferenceRefinement B C where
  source := R.target
  target := grid
  meaning := g
  covers := covers
  reference := R.coarseReference
  supported := (R.project ⟨R.reference, R.supported, Distro.GridAbsolutelyContinuous.refl _ _⟩).property.1

def composite (R : ReferenceRefinement A B) (grid : EntropyGrid C) (g : B → C)
    (covers : ∀ b ∈ R.target.cells, g b ∈ grid.cells) : ReferenceRefinement A C where
  source := R.source
  target := grid
  meaning := fun a => g (R.meaning a)
  covers := fun a h => covers (R.meaning a) (R.covers a h)
  reference := R.reference
  supported := R.supported

omit [DecidableEq C] in
theorem next_reference (R : ReferenceRefinement A B) (grid : EntropyGrid C) (g : B → C)
    (covers : ∀ b ∈ R.target.cells, g b ∈ grid.cells) :
    (R.next grid g covers).coarseReference = (R.composite grid g covers).coarseReference :=
  R.reference.map_comp R.meaning g

/-- Two lifts and one direct lift give the same law, including fine cells
whose reference weight is zero. -/
theorem lift_compose (R : ReferenceRefinement A B) (grid : EntropyGrid C) (g : B → C)
    (covers : ∀ b ∈ R.target.cells, g b ∈ grid.cells)
    (staged : (R.next grid g covers).Coarse) (direct : (R.composite grid g covers).Coarse)
    (topLaw : staged.val.SameLaw direct.val) :
    (R.lift ((R.next grid g covers).lift staged)).val.SameLaw ((R.composite grid g covers).lift direct).val := by
  let upper := R.next grid g covers
  let composed := R.composite grid g covers
  let middle := upper.lift staged
  let p := R.lift middle
  let q := composed.lift direct
  apply Distro.sameLaw_of_pmf
  intro a
  by_cases live : 0 < (R.reference.pmf a).num
  · let mid := R.coarseReference.pmf (R.meaning a)
    let top := composed.coarseReference.pmf (g (R.meaning a))
    let source := R.reference.pmf a
    have pBalance := R.lift_balance middle a
    have sameTop : QProb.Equiv (upper.coarseReference.pmf (g (R.meaning a))) top := by
      change QProb.Equiv ((R.next grid g covers).coarseReference.pmf _) _
      rw [R.next_reference grid g covers]
      exact QProb.equiv_refl _
    have midBalance := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm sameTop))
      (upper.lift_balance staged (R.meaning a))
    have qBalance := composed.lift_balance direct a
    have midLive : 0 < mid.num := (QProb.equiv_num_pos_iff (R.reference.map_pmf R.meaning _)).mpr
      (singleton_live_fibre R.reference R.meaning a live)
    have topLive : 0 < top.num := (QProb.equiv_num_pos_iff (R.reference.map_pmf composed.meaning _)).mpr
      (singleton_live_fibre R.reference composed.meaning a live)
    apply mul_cancel_right topLive
    apply mul_cancel_right midLive
    exact QProb.equiv_trans (QProb.mul_assoc _ top mid) <|
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_comm top mid)) <|
      QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ mid top)) <|
      QProb.equiv_trans (QProb.mul_congr pBalance (QProb.equiv_refl _)) <|
      QProb.equiv_trans (QProb.mul_assoc _ source top) <|
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_comm source top)) <|
      QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ top source)) <|
      QProb.equiv_trans (QProb.mul_congr midBalance (QProb.equiv_refl _)) <|
      QProb.equiv_trans (QProb.mul_assoc _ mid source) <|
      QProb.equiv_trans (QProb.mul_congr (topLaw (singletonEvent _)) (QProb.mul_comm mid source)) <|
      QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ source mid)) <|
      QProb.mul_congr (QProb.equiv_symm qBalance) (QProb.equiv_refl _)
  · have zero := Nat.eq_zero_of_not_pos live
    have pNull := absCont_zero p.val R.reference R.source p.property.1 p.property.2 a zero
    have qNull := absCont_zero q.val composed.reference composed.source q.property.1 q.property.2 a zero
    change (p.val.pmf a).num * (q.val.pmf a).den = (q.val.pmf a).num * (p.val.pmf a).den
    rw [pNull, qNull, Nat.zero_mul, Nat.zero_mul]

private theorem relabel_pmf {X : Type x} {Y : Type y} [DecidableEq X] [DecidableEq Y]
    (law : Distro X) (encode : X → Y) (decode : Y → X)
    (inverse : ∀ x, decode (encode x) = x) (x : X) :
    QProb.Equiv ((law.map encode).pmf (encode x)) (law.pmf x) := by
  have preimage : (fun y => singletonEvent (encode x) (encode y)) = singletonEvent x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq]
    exact ⟨fun same => by simpa only [inverse] using congrArg decode same, congrArg encode⟩
  have mapped := law.map_pmf encode (encode x)
  rw [preimage] at mapped
  exact mapped

/-- A compatible change of names preserves the recovered fine law.
The maps must be invertible and commute with the readout, and the
coarse law and reference must be transported with the names. -/
theorem lift_relabel {X : Type x} {Y : Type y} [DecidableEq X] [DecidableEq Y]
    (R : ReferenceRefinement A B) (S : ReferenceRefinement X Y)
    (encode : A → X) (decode : X → A) (coarseEncode : B → Y) (coarseDecode : Y → B)
    (inverse : ∀ a, decode (encode a) = a) (onto : ∀ x, encode (decode x) = x)
    (coarseInverse : ∀ b, coarseDecode (coarseEncode b) = b)
    (commute : ∀ a, S.meaning (encode a) = coarseEncode (R.meaning a))
    (reference : S.reference.SameLaw (R.reference.map encode))
    (left : R.Coarse) (right : S.Coarse) (law : right.val.SameLaw (left.val.map coarseEncode)) :
    ((R.lift left).val.map encode).SameLaw (S.lift right).val := by
  let p := (R.lift left).val
  let q := S.lift right
  have coarseRef : S.coarseReference.SameLaw (R.coarseReference.map coarseEncode) := by
    intro event
    exact QProb.equiv_trans (S.reference.map_probVal S.meaning event) <| QProb.equiv_trans (reference _) <|
      QProb.equiv_trans (R.reference.map_probVal encode _) <|
      QProb.equiv_symm (by
        unfold coarseReference
        rw [Distro.map_comp]
        simpa only [commute] using R.reference.map_probVal (fun a => coarseEncode (R.meaning a)) event)
  apply Distro.sameLaw_of_pmf
  intro x
  let a := decode x
  have label : encode a = x := onto x
  rw [← label]
  have source := QProb.equiv_trans (reference (singletonEvent (encode a)))
    (relabel_pmf R.reference encode decode inverse a)
  by_cases live : 0 < (R.reference.pmf a).num
  · have mass : QProb.Equiv (S.coarseReference.pmf (S.meaning (encode a))) (R.coarseReference.pmf (R.meaning a)) := by
      rw [commute]
      exact QProb.equiv_trans (coarseRef (singletonEvent _))
        (relabel_pmf R.coarseReference coarseEncode coarseDecode coarseInverse _)
    have chosen : QProb.Equiv (right.val.pmf (S.meaning (encode a))) (left.val.pmf (R.meaning a)) := by
      rw [commute]
      exact QProb.equiv_trans (law (singletonEvent _))
        (relabel_pmf left.val coarseEncode coarseDecode coarseInverse _)
    have highLive : 0 < (R.coarseReference.pmf (R.meaning a)).num :=
      (QProb.equiv_num_pos_iff (R.reference.map_pmf R.meaning _)).mpr (singleton_live_fibre R.reference R.meaning a live)
    apply mul_cancel_right highLive
    exact QProb.equiv_trans (QProb.mul_congr (relabel_pmf p encode decode inverse a) (QProb.equiv_refl _)) <|
      QProb.equiv_trans (R.lift_balance left a) <|
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm chosen) (QProb.equiv_symm source)) <|
      QProb.equiv_trans (QProb.equiv_symm (S.lift_balance right (encode a))) <|
      QProb.mul_congr (QProb.equiv_refl _) mass
  · have refNull := Nat.eq_zero_of_not_pos live
    have oldNull := absCont_zero p R.reference R.source (R.lift left).property.1 (R.lift left).property.2 a refNull
    have newNull := absCont_zero q.val S.reference S.source q.property.1 q.property.2 (encode a)
      ((QProb.equiv_num_zero_iff source).mpr refNull)
    refine QProb.equiv_trans (relabel_pmf p encode decode inverse a) ?_
    change (p.pmf a).num * (q.val.pmf (encode a)).den = (q.val.pmf (encode a)).num * (p.pmf a).den
    rw [oldNull, newNull, Nat.zero_mul, Nat.zero_mul]

end Thesis.Probability.Distros.ReferenceRefinement
