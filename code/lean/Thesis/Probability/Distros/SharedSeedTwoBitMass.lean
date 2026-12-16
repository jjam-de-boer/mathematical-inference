import Thesis.Probability.Distros.SharedSeedJoint
import Thesis.Probability.Distros.SharedSeedTwoBitAlgebra
import Thesis.Probability.FiniteRecordSlicing

/-!
# The two-bit mass bound for actual shared-seed protocols

The joint record supplies a common integer denominator for the seed cells
and for the whole acceptance event. Each positive or null seed label gives
a determinant-zero rectangle. Uniformity bounds the two accepted entries,
while the two rejected entries fit inside the total rejection mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

local instance wordDecEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- A named two-coordinate outcome, in left-to-right order. -/
def bitWord (left right : Bool) : Word 2 :=
  Fin.cases left (fun _ => right)

theorem bitWord_eta (word : Word 2) : bitWord (word 0) (word 1) = word := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have last : j = 0 := Fin.ext (by omega)
  subst j
  rfl

theorem bitWord_eq_iff (a b c d : Bool) :
    bitWord a b = bitWord c d ↔ a = c ∧ b = d := by
  constructor
  · intro same
    exact ⟨congrFun same 0, congrFun same 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

abbrev weightOne : Fin 3 := 1

@[simp] theorem slice_bitWord (left right : Bool) :
    sliceEvent 2 weightOne (bitWord left right) = (left != right) := by
  cases left <;> cases right <;> decide

theorem sliceGrid_two_length : (sliceGrid 2 weightOne).cells.length = 2 := by decide

private def wordList : List (Word 2) :=
  [bitWord false true, bitWord true false, bitWord false false, bitWord true true]

private theorem wordList_nodup : wordList.Nodup := by
  simp [wordList, List.nodup_cons, bitWord_eq_iff]

private theorem wordList_complete (word : Word 2) : word ∈ wordList := by
  rw [← bitWord_eta word]
  cases word 0 <;> cases word 1 <;> simp [wordList]

private def seedEvent [DecidableEq Z] (z : Z) (event : Event (Word 2)) : Event (Z × Word 2) :=
  fun pair => singletonEvent z pair.1 && event pair.2

private def cellCount [DecidableEq Z] (record : FiniteProbRecord (Z × Word 2))
    (z : Z) (left right : Bool) : Nat :=
  eventMass record.atoms (seedEvent z (singletonEvent (bitWord left right)))

private theorem split_seed_cells [DecidableEq Z] (record : FiniteProbRecord (Z × Word 2))
    (z : Z) (event : Event (Word 2)) :
    eventMass record.atoms (seedEvent z event) =
      (wordList.map (fun word => if event word then
        eventMass record.atoms (seedEvent z (singletonEvent word)) else 0)).sum := by
  rw [eventMass_eq_listSum_fibres record Prod.snd _ wordList wordList_nodup wordList_complete]
  congr 1
  apply List.map_congr_left
  intro word _
  cases hem : event word
  · simp only [Bool.false_eq_true, if_false, ← eventMass_false record.atoms]
    apply eventMass_congr
    intro pair
    by_cases same : pair.2 = word
    · simp [fibreEvent, seedEvent, singletonEvent, same, hem]
    · simp [fibreEvent, same]
  · simp only [if_true]
    apply eventMass_congr
    intro pair
    by_cases same : pair.2 = word
    · simp [fibreEvent, seedEvent, singletonEvent, same, hem]
    · simp [fibreEvent, seedEvent, singletonEvent, same]

private theorem tagged_cell_factor [DecidableEq Z] (model : Protocol Z 2)
    (z : Z) (listed : z ∈ model.grid.cells) (left right : Bool) :
    let localMass := fun i bit =>
      (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).probVal (singletonEvent bit)
    QProb.Equiv (⟨cellCount model.tagged z left right, model.tagged.den, model.tagged.den_pos⟩ : QProb)
      (QProb.mul (model.seed.pmf z) (QProb.mul (localMass 1 right) (localMass 0 left))) := by
  exact QProb.equiv_trans (model.tagged_seed_event z listed _)
    (QProb.mul_congr (QProb.equiv_refl _) (by
      refine QProb.equiv_trans (model.component_word z (bitWord left right)) ?_
      apply QProb.mul_congr (QProb.equiv_refl _)
      exact QProb.mul_one _))

private theorem rectangle_identity [DecidableEq Z] (model : Protocol Z 2)
    (z : Z) (listed : z ∈ model.grid.cells) :
    cellCount model.tagged z false true * cellCount model.tagged z true false =
      cellCount model.tagged z false false * cellCount model.tagged z true true := by
  have first := QProb.mul_congr (tagged_cell_factor model z listed false true)
    (tagged_cell_factor model z listed true false)
  have last := QProb.mul_congr (tagged_cell_factor model z listed false false)
    (tagged_cell_factor model z listed true true)
  have rearranged : QProb.Equiv _ _ := QProb.equiv_trans first
    (QProb.equiv_trans (by
      unfold QProb.Equiv QProb.mul
      dsimp only
      ac_rfl) (QProb.equiv_symm last))
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos model.tagged.den_pos model.tagged.den_pos) rearranged

/-- Under conditioned uniformity the unconditional seed mass is bounded
by the reciprocal of twice the actual acceptance probability. Using
actual acceptance here also serves the at-least-threshold theorem. -/
theorem Protocol.twoBit_seed_cap [DecidableEq Z] (model : Protocol Z 2)
    (uniform : model.UniformOnAcceptance weightOne) (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.LE (QProb.mul (QProb.ofNat 2) (QProb.mul (model.acceptance weightOne) (model.seed.pmf z)))
      QProb.one := by
  let joint := model.tagged
  let accept : Event (Z × Word 2) := fun pair => sliceEvent 2 weightOne pair.2
  let e := eventMass joint.atoms accept
  let a := cellCount joint z false true
  let b := cellCount joint z true false
  let c := cellCount joint z false false
  let d := cellCount joint z true true
  have acceptSame : QProb.Equiv (joint.probVal accept) (model.acceptance weightOne) :=
    model.tagged_output _
  have taggedUniform (word : Word 2) (selected : sliceEvent 2 weightOne word = true) :
      2 * eventMass joint.atoms (fun pair => singletonEvent word pair.2) = e := by
    have proposed := uniform word ((mem_sliceGrid word weightOne).mpr selected)
    rw [sliceGrid_two_length] at proposed
    have same := QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl (QProb.ofNat 2)) (model.tagged_output (singletonEvent word)))
      (QProb.equiv_trans proposed (QProb.equiv_symm acceptSame))
    change (2 * eventMass joint.atoms (fun pair => singletonEvent word pair.2)) * joint.den =
      e * (1 * joint.den) at same
    rw [Nat.one_mul] at same
    exact Nat.eq_of_mul_eq_mul_right joint.den_pos same
  have below (left right : Bool) :
      cellCount joint z left right ≤ eventMass joint.atoms
        (fun pair => singletonEvent (bitWord left right) pair.2) := by
    apply eventMass_mono
    intro pair included
    exact (Bool.and_eq_true_iff.mp included).2
  have capA : 2 * a ≤ e := Nat.le_trans (Nat.mul_le_mul_left 2 (below false true))
    (Nat.le_of_eq (taggedUniform (bitWord false true) (by decide)))
  have capB : 2 * b ≤ e := Nat.le_trans (Nat.mul_le_mul_left 2 (below true false))
    (Nat.le_of_eq (taggedUniform (bitWord true false) (by decide)))
  have rejectedCount : eventMass joint.atoms (seedEvent z (fun word => !sliceEvent 2 weightOne word)) =
      c + d := by
    rw [split_seed_cells]
    change 0 + (0 + (c + (d + 0))) = c + d
    omega
  have rejectBound : c + d ≤ eventMass joint.atoms (fun pair => !accept pair) := by
    rw [← rejectedCount]
    apply eventMass_mono
    intro pair included
    exact (Bool.and_eq_true_iff.mp included).2
  have partition := eventMass_add_complement joint.atoms accept
  rw [joint.total_mass] at partition
  have totalReject : e + (c + d) ≤ joint.den :=
    Nat.le_trans (Nat.add_le_add_left rejectBound e) (Nat.le_of_eq partition)
  have cells : eventMass joint.atoms (fun pair => singletonEvent z pair.1) = a + b + c + d := by
    have all := split_seed_cells joint z topEvent
    have same : seedEvent z topEvent = (fun pair : Z × Word 2 => singletonEvent z pair.1) := by
      funext pair
      simp only [seedEvent, topEvent, Bool.and_true]
    rw [same] at all
    rw [all]
    change a + (b + (c + (d + 0))) = a + b + c + d
    omega
  have cap := twoBit_seed_cap_counts capA capB (rectangle_identity model z listed) totalReject
  have transported : QProb.LE (QProb.mul (QProb.ofNat 2)
      (QProb.mul (joint.probVal accept) (joint.probVal (fun pair => singletonEvent z pair.1))))
      QProb.one := by
    change 2 * (e * eventMass joint.atoms (fun pair => singletonEvent z pair.1)) * 1 ≤
      1 * (1 * (joint.den * joint.den))
    rw [cells, Nat.mul_one, Nat.one_mul, Nat.one_mul, ← Nat.mul_assoc]
    exact cap
  exact QProb.le_congr
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr acceptSame (model.tagged_seed z listed)))
    (QProb.equiv_refl _) transported

/-- Two-bit seed cap in terms of actual unconditional masses of the
heavier accepted word and the entire rejected event. The expression
expands to `heavy + rejected + rejected²/(4*heavy)`. -/
def twoBitGeometryCap (heavy rejected : QProb) (live : 0 < heavy.num) : QProb :=
  let twice := QProb.add (QProb.scale 2 heavy) rejected
  QProb.div (QProb.mul twice twice) (QProb.scale 4 heavy) (Nat.mul_pos (by decide) live)

theorem twoBitGeometryCap_congr {heavy heavy' rejected rejected' : QProb}
    (heavySame : QProb.Equiv heavy heavy') (rejectSame : QProb.Equiv rejected rejected')
    (live : 0 < heavy.num) (live' : 0 < heavy'.num) :
    QProb.Equiv (twoBitGeometryCap heavy rejected live) (twoBitGeometryCap heavy' rejected' live') := by
  have pair := QProb.add_congr (QProb.scale_congr 2 heavySame) rejectSame
  exact QProb.div_congr (QProb.mul_congr pair pair) (QProb.scale_congr 4 heavySame)
    (Nat.mul_pos (by decide) live) (Nat.mul_pos (by decide) live')

/-- The determinant cap consists of an affine mass term and the
largest possible geometric transfer. This expansion makes monotonic
comparison possible even though the accepted heavy mass and rejection
move in opposite directions. -/
theorem twoBitGeometryCap_expands (heavy rejected : QProb) (live : 0 < heavy.num) :
    QProb.Equiv (twoBitGeometryCap heavy rejected live)
      (QProb.add (QProb.add heavy rejected)
        (QProb.div (QProb.mul rejected rejected) (QProb.scale 4 heavy) (Nat.mul_pos (by decide) live))) := by
  let H := heavy.num*rejected.den
  let R := rejected.num*heavy.den
  have square : (2*H+R)*(2*H+R) = 4*H*(H+R)+R*R := by
    have copy : (2*H)*R+R*(2*H) = (4*H)*R := by
      calc
        _ = 2*((2*H)*R) := by
          rw [Nat.mul_comm R (2*H)]
          exact (Nat.two_mul _).symm
        _ = _ := by change _ = (2*2)*H*R; ac_rfl
    calc
      _ = (2*H)*(2*H)+((2*H)*R+R*(2*H))+R*R := by
        simp only [Nat.mul_add,Nat.add_mul]
        ac_rfl
      _ = _ := by
        rw [copy,Nat.mul_add]
        change (2*H)*(2*H)+((2*2)*H)*R+R*R = ((2*2)*H)*H+((2*2)*H)*R+R*R
        ac_rfl
  simp only [twoBitGeometryCap,QProb.Equiv,QProb.div,QProb.mul,QProb.scale,QProb.add]
  rw [show 2*heavy.num*rejected.den = 2*H by unfold H; ac_rfl]
  change ((2*H+R)*(2*H+R)*heavy.den) * _ = _
  rw [square]
  unfold H R
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

/-- Decreasing the available rejection and increasing the heavy cell
can only decrease the quadratic transfer cap. -/
theorem twoBitGeometryTransfer_mono (heavy heavy' rejected rejected' : QProb)
    (live : 0 < heavy.num) (live' : 0 < heavy'.num)
    (high : QProb.LE heavy heavy') (low : QProb.LE rejected' rejected) :
    QProb.LE
      (QProb.div (QProb.mul rejected' rejected') (QProb.scale 4 heavy') (Nat.mul_pos (by decide) live'))
      (QProb.div (QProb.mul rejected rejected) (QProb.scale 4 heavy) (Nat.mul_pos (by decide) live)) := by
  have reciprocal : QProb.LE
      (⟨heavy'.den,4*heavy'.num,Nat.mul_pos (by decide) live'⟩ : QProb)
      ⟨heavy.den,4*heavy.num,Nat.mul_pos (by decide) live⟩ := by
    change heavy'.den*(4*heavy.num) ≤ heavy.den*(4*heavy'.num)
    calc
      _ = 4*(heavy.num*heavy'.den) := by ac_rfl
      _ ≤ 4*(heavy'.num*heavy.den) := Nat.mul_le_mul_left _ high
      _ = _ := by ac_rfl
  exact QProb.mul_le_mul (QProb.mul_le_mul low low) reciprocal

theorem Protocol.twoBit_nonuniform_seed_cap [DecidableEq Z] (model : Protocol Z 2)
    (heavier : QProb.LE (model.proposal.probVal (singletonEvent (bitWord true false)))
      (model.proposal.probVal (singletonEvent (bitWord false true))))
    (supported : 0 < (model.proposal.probVal (singletonEvent (bitWord false true))).num)
    (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.LE (model.seed.pmf z) (twoBitGeometryCap
      (model.proposal.probVal (singletonEvent (bitWord false true)))
      (model.proposal.probVal (complement (sliceEvent 2 weightOne))) supported) := by
  let joint := model.tagged
  let heavyEvent := fun pair : Z × Word 2 => singletonEvent (bitWord false true) pair.2
  let lightEvent := fun pair : Z × Word 2 => singletonEvent (bitWord true false) pair.2
  let reject := fun pair : Z × Word 2 => !(sliceEvent 2 weightOne pair.2)
  let H := eventMass joint.atoms heavyEvent
  let R := eventMass joint.atoms reject
  let a := cellCount joint z false true
  let b := cellCount joint z true false
  let c := cellCount joint z false false
  let d := cellCount joint z true true
  have heavySame := model.tagged_output (singletonEvent (bitWord false true))
  have rejectSame := model.tagged_output (complement (sliceEvent 2 weightOne))
  have lightSame := model.tagged_output (singletonEvent (bitWord true false))
  have live : 0 < H := (QProb.equiv_num_pos_iff heavySame).mpr supported
  have capS (left right : Bool) :
      cellCount joint z left right ≤ eventMass joint.atoms (fun pair => singletonEvent (bitWord left right) pair.2) :=
    eventMass_mono _ _ _ (fun pair yes => (Bool.and_eq_true_iff.mp yes).2)
  have lightBelow := QProb.le_congr (QProb.equiv_symm lightSame) (QProb.equiv_symm heavySame) heavier
  have lightMass : eventMass joint.atoms lightEvent ≤ H := Nat.le_of_mul_le_mul_right lightBelow joint.den_pos
  have rejectedCount : eventMass joint.atoms (seedEvent z (fun word => !sliceEvent 2 weightOne word)) = c+d := by
    rw [split_seed_cells]
    change 0+(0+(c+(d+0))) = c+d
    omega
  have rejectBound : c+d ≤ R := by
    rw [← rejectedCount]
    exact eventMass_mono _ _ _ (fun pair yes => (Bool.and_eq_true_iff.mp yes).2)
  have cells : eventMass joint.atoms (fun pair => singletonEvent z pair.1) = a+b+c+d := by
    have split := split_seed_cells joint z topEvent
    have same : seedEvent z topEvent = (fun pair : Z × Word 2 => singletonEvent z pair.1) := by
      funext pair
      simp only [seedEvent,topEvent,Bool.and_true]
    rw [same] at split
    rw [split]
    change a+(b+(c+(d+0))) = a+b+c+d
    omega
  have bounded := twoBit_seed_cap_heaviest_counts (capS false true) (Nat.le_trans (capS true false) lightMass)
    (rectangle_identity model z listed) rejectBound
  let cap : QProb := ⟨(2*H+R)*(2*H+R),4*H*joint.den,Nat.mul_pos (Nat.mul_pos (by decide) live) joint.den_pos⟩
  have localBound : QProb.LE (joint.probVal (fun pair => singletonEvent z pair.1)) cap := by
    change eventMass joint.atoms (fun pair => singletonEvent z pair.1)*(4*H*joint.den) ≤ (2*H+R)*(2*H+R)*joint.den
    rw [cells,← Nat.mul_assoc,Nat.mul_comm (a+b+c+d)]
    exact Nat.mul_le_mul_right _ bounded
  have exactCap : QProb.Equiv cap (twoBitGeometryCap (joint.probVal heavyEvent) (joint.probVal reject) live) := by
    change ((2*H+R)*(2*H+R))*((joint.den*joint.den)*(joint.den*joint.den)*(4*H)) =
      (((2*H)*joint.den+R*joint.den)*((2*H)*joint.den+R*joint.den)*joint.den)*(4*H*joint.den)
    rw [← Nat.add_mul]
    ac_rfl
  have transported := twoBitGeometryCap_congr heavySame rejectSame live supported
  exact QProb.le_congr (model.tagged_seed z listed) (QProb.equiv_trans exactCap transported) localBound

end Thesis.Probability.Distros.SharedSeedAcceptance
