import Thesis.Probability.Distros.SharedSeedRejectionPeak
import Thesis.Probability.Distros.SharedSeedDirectedTransfer
import Thesis.Probability.Distros.SharedSeedTripleErrors

/-!
For a seed competitive with the one-flip construction, the outgoing
accepted mass of a modal cell is at most `N L delta² + C delta³`.
Here `L` is the maximum local clique factor. The coefficient uses just
one label: all the other labels within the fibre have combined mass
bounded by the cubic loss estimate. Lower bounding the chosen label
by its uniform weight minus a linear error avoids dividing by any
uncontrolled seed mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance sharpTransferWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def D₂ (p : QProb) := QProb.mul p p
private def D₃ (p : QProb) := QProb.mul p (D₂ p)

private theorem component_weighted_rejection_le (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.LE (QProb.mul (model.seed.pmf z) ((model.component z).probVal (complement code.accept)))
      (code.rejection model) := by
  let row := fun k => QProb.mul (model.seed.pmf k) ((model.component k).probVal (complement code.accept))
  have summed := model.proposal_event (complement code.accept)
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm summed)
    (QProb.le_listSum_of_mem (model.grid.cells.map row) (List.mem_map_of_mem listed))

private theorem scale_oneCell_reference (N : Nat) (positive : 0 < N) (p e : QProb)
    (ordered : QProb.LE ⟨1,N,positive⟩ (QProb.add p e)) :
    QProb.LE QProb.one (QProb.add (QProb.scale N p) (QProb.scale N e)) := by
  have distributed : QProb.Equiv (QProb.scale N (QProb.add p e))
      (QProb.add (QProb.scale N p) (QProb.scale N e)) := by
    simp only [QProb.Equiv, QProb.scale, QProb.add, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have normalize : QProb.Equiv (QProb.scale N ⟨1,N,positive⟩) QProb.one := by
    simp only [QProb.Equiv, QProb.scale, QProb.one, Nat.mul_one, Nat.one_mul]
  exact QProb.le_congr normalize distributed (QProb.scale_le_scale N ordered)

private theorem quadratic_weighted (N : Nat) (p r d cap gap : QProb)
    (budget : QProb.LE (QProb.mul p r) d) (localCap : QProb.LE r cap)
    (weight : QProb.LE QProb.one (QProb.add (QProb.scale N p) gap)) :
    QProb.LE (QProb.mul p (D₂ r))
      (QProb.add (QProb.scale N (D₂ d)) (QProb.mul gap (QProb.mul cap d))) := by
  let x := QProb.mul p (D₂ r)
  have terms := QProb.mul_le_mul weight (QProb.le_refl x)
  have spread : QProb.Equiv (QProb.mul (QProb.add (QProb.scale N p) gap) x)
      (QProb.add (QProb.scale N (D₂ (QProb.mul p r)))
        (QProb.mul gap (QProb.mul r (QProb.mul p r)))) := by
    refine QProb.equiv_trans (QProb.add_mul_distrib _ _ _) (QProb.add_congr ?_ ?_)
    · simp only [x,D₂,QProb.Equiv,QProb.mul,QProb.scale]; ac_rfl
    · simp only [x,D₂,QProb.Equiv,QProb.mul]; ac_rfl
  exact QProb.le_trans (QProb.le_congr (QProb.one_mul _) spread terms)
    (QProb.add_le_add (QProb.scale_le_scale N (QProb.mul_le_mul budget budget))
      (QProb.mul_le_mul (QProb.le_refl _) (QProb.mul_le_mul localCap budget)))

private theorem cubic_weighted (p r d cap : QProb)
    (budget : QProb.LE (QProb.mul p r) d) (localCap : QProb.LE r cap) :
    QProb.LE (QProb.mul p (D₃ r)) (QProb.mul d (D₂ cap)) := by
  have simple : QProb.Equiv (QProb.mul (QProb.mul p r) (D₂ r)) (QProb.mul p (D₃ r)) :=
    QProb.mul_assoc _ _ _
  exact QProb.le_congr simple (QProb.equiv_refl _) (QProb.mul_le_mul budget (QProb.mul_le_mul localCap localCap))

/-- Explicit cubic error in the largest possible outgoing mass. -/
def sharpTransferConstant : Nat :=
  3*code.concentrationCount +
    (code.grid.cells.length*(n+2+3*code.concentrationCount))*(4*code.grid.cells.length) +
    (2*(n*n*n))*(4*code.grid.cells.length)*(4*code.grid.cells.length)

set_option maxHeartbeats 950000 in
/-- The outgoing transfer from every accepted cell is bounded by the
maximal flip-graph coefficient, with a stated cubic error. -/
theorem transferFrom_le_clique {threshold : QProb} (fit : code.Feasible model threshold)
    (many : 2 ≤ code.grid.cells.length) (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model))
    (word : Word n) (member : word ∈ code.grid.cells) :
    let N := code.grid.cells.length
    let d := code.rejection model
    QProb.LE (code.transferFrom model word)
      (QProb.add (QProb.mul (code.maxCliqueFactor many) (QProb.scale N (D₂ d)))
        (QProb.scale code.sharpTransferConstant (D₃ d))) := by
  let N := code.grid.cells.length
  let d := code.rejection model
  let L := code.maxCliqueFactor many
  let floor : QProb := ⟨1,4*N,Nat.mul_pos (by decide) code.positive⟩
  let cap := QProb.scale (4*N) d
  let A := code.outsideMass model
  let C := code.concentrationCount
  let E := QProb.scale (n+2) d
  obtain ⟨room, small, _⟩ := code.quadraticDominant_geometry model fit competitive near
  obtain ⟨z, seedIn, selectedWord, selected, hweight⟩ :=
    code.exists_dominant_of_room model word floor Nat.zero_lt_one (room word member)
  let p := model.seed.pmf z
  let r := (model.component z).probVal (complement code.accept)
  let off := (model.component z).probVal (fun w => code.accept w && decide (w ≠ word))
  let gap := QProb.scale N (QProb.add E A)
  have conditional := code.component_rejection_le model z seedIn floor Nat.zero_lt_one hweight
  have sameCap : QProb.Equiv (QProb.div d floor Nat.zero_lt_one) cap := by
    simp only [floor,cap,QProb.Equiv,QProb.div,QProb.scale,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_one,Nat.one_mul]
  have capHere : QProb.LE r cap := QProb.le_congr (QProb.equiv_refl _) sameCap conditional
  have rawMode : code.accept (model.modalWord z) = true := by
    cases decision : code.accept (model.modalWord z)
    · have impossible := QProb.le_trans (model.one_le_reject_of_mode_reject z code.accept code.flip_rejected decision)
        (QProb.scale_le_scale (n+1) conditional)
      exact False.elim (Nat.not_lt_of_ge impossible small)
    · rfl
  have mode : model.modalWord z = word := by
    have same : code.modal model z = model.modalWord z := by
      simp only [modal, Protocol.acceptedMode, rawMode, if_true]
    exact same.symm.trans selectedWord
  have localTransfer := code.transfer_local_cubic_le model z many rawMode
  change QProb.LE ((model.component z).probVal (fun w => code.accept w && decide (w ≠ model.modalWord z)))
    (QProb.add (QProb.mul L (D₂ r)) (QProb.scale (2*(n*n*n)) (D₃ r))) at localTransfer
  rw [mode] at localTransfer
  have weighs := scale_oneCell_reference N code.positive p (QProb.add E A)
    (code.dominant_mass_linear_lower model fit word member z selected)
  have budget := code.component_weighted_rejection_le model z seedIn
  have bounds := quadratic_weighted N p r d cap gap budget capHere weighs
  have cubes := cubic_weighted p r d cap budget capHere
  have out := code.transferFrom_le_dominant model word z seedIn selected
  have ordered := QProb.le_trans out (QProb.add_le_add (QProb.le_refl A) (QProb.mul_le_mul (QProb.le_refl p) localTransfer))
  have spread : QProb.Equiv
      (QProb.mul p (QProb.add (QProb.mul L (D₂ r)) (QProb.scale (2*(n*n*n)) (D₃ r))))
      (QProb.add (QProb.mul L (QProb.mul p (D₂ r))) (QProb.scale (2*(n*n*n)) (QProb.mul p (D₃ r)))) := by
    refine QProb.equiv_trans (QProb.mul_add_distrib _ _ _) (QProb.add_congr ?_ ?_)
    · simp only [QProb.Equiv,QProb.mul]; ac_rfl
    · simp only [QProb.Equiv,QProb.mul,QProb.scale]; ac_rfl
  have grouped := QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl A) spread) ordered
  have T₀ : QProb.LE A (QProb.scale (3*C) (D₃ d)) :=
    code.outsideMass_le_cubic_rational model fit competitive near oneFlip
  have dunit := model.proposal.probVal_le_one (complement code.accept)
  have dsmall : QProb.LE (D₃ d) d :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
      (QProb.mul_le_mul (QProb.le_refl d)
        (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul dunit dunit)))
  have gapBound : QProb.LE gap (QProb.scale (N*(n+2+3*C)) d) := by
    have factors := QProb.scale_le_scale N (QProb.add_le_add (QProb.le_refl E)
      (QProb.le_trans T₀ (QProb.scale_le_scale (3*C) dsmall)))
    refine QProb.le_congr (QProb.equiv_refl _) ?_ factors
    apply QProb.equiv_trans (QProb.scale_congr N (QProb.add_mk_same_den d.den d.den_pos _ _))
    simp only [E,QProb.Equiv,QProb.scale,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm]
  have Lunit : QProb.LE L QProb.one := by
    change (code.maxFlipCliqueSize-1)*1 ≤ 1*(2*code.maxFlipCliqueSize)
    omega
  have leadingSplit := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
    (QProb.mul_le_mul (QProb.le_refl L) bounds)
  have firstTail : QProb.LE (QProb.mul L (QProb.mul gap (QProb.mul cap d)))
      (QProb.scale ((N*(n+2+3*C))*(4*N)) (D₃ d)) := by
    have compared := QProb.mul_le_mul Lunit
      (QProb.mul_le_mul gapBound (QProb.le_refl (QProb.mul cap d)))
    refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.one_mul _) ?_) compared
    simp only [cap,QProb.Equiv,QProb.mul,QProb.scale,D₂,D₃,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have secondTail : QProb.LE (QProb.scale (2*(n*n*n)) (QProb.mul p (D₃ r)))
      (QProb.scale ((2*(n*n*n))*(4*N)*(4*N)) (D₃ d)) := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.scale_le_scale _ cubes)
    simp only [cap,QProb.Equiv,QProb.mul,QProb.scale,D₂,D₃,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have estimate := QProb.le_trans grouped (QProb.add_le_add T₀ (QProb.add_le_add
    (QProb.le_trans leadingSplit (QProb.add_le_add (QProb.le_refl _) firstTail)) secondTail))
  have collect (p : QProb) : QProb.Equiv
      (QProb.add (QProb.scale (3*C) (D₃ d)) (QProb.add (QProb.add p
        (QProb.scale ((N*(n+2+3*C))*(4*N)) (D₃ d))) (QProb.scale ((2*(n*n*n))*(4*N)*(4*N)) (D₃ d))))
      (QProb.add p (QProb.scale code.sharpTransferConstant (D₃ d))) := by
    let u := QProb.scale (3*C) (D₃ d)
    let v := QProb.scale ((N*(n+2+3*C))*(4*N)) (D₃ d)
    let w := QProb.scale ((2*(n*n*n))*(4*N)*(4*N)) (D₃ d)
    have regroup : QProb.Equiv (QProb.add u (QProb.add (QProb.add p v) w))
        (QProb.add p (QProb.add (QProb.add u v) w)) := by
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl u) (QProb.add_assoc p v w))
        (QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc u p (QProb.add v w)))
          (QProb.equiv_trans (QProb.add_congr (QProb.add_comm u p) (QProb.equiv_refl _))
            (QProb.equiv_trans (QProb.add_assoc p u (QProb.add v w))
              (QProb.add_congr (QProb.equiv_refl p) (QProb.equiv_symm (QProb.add_assoc u v w))))))
    refine QProb.equiv_trans regroup (QProb.add_congr (QProb.equiv_refl _) ?_)
    have balance := QProb.add_mk_same_den (D₃ d).den (D₃ d).den_pos u.num v.num
    refine QProb.equiv_trans (QProb.add_congr balance (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.add_mk_same_den _ _ _ _) (by
      simp only [QProb.Equiv,QProb.scale,sharpTransferConstant,N,C,u,v,w,Nat.add_mul])
  exact QProb.le_congr (QProb.equiv_refl _) (collect _) estimate

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
