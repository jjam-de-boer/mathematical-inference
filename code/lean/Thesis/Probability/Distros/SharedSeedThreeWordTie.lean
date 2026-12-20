import Thesis.Probability.Distros.SharedSeedTargetFlipObjective
import Thesis.Probability.Distros.SharedSeedNonuniformWitness

/-!
# An accepted law with two heaviest words

The codewords in coordinate order are 00000, 11000 and 00111.
The two heavy words have target mass 2/5 each. Their distance is
two, and the light word is at distance three from the first heavy
word and distance five from the second. The one-flip reference
entropy agrees at either heavy word because exchanging their names
exchanges the two repaired masses. This holds at every supported
rational acceptance, before any expansion.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance tieWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- First heavy word, 00000. -/
def first : Word 5 := fun _ => false

/-- Second heavy word, 11000. -/
def second : Word 5 := fun i => decide (i.val < 2)

/-- The lighter word, 00111. -/
def light : Word 5 := fun i => decide (2 ≤ i.val)

def code : Code 5 where
  grid := ⟨[first,second,light],by decide +kernel⟩
  positive := by decide
  separated i word listed := by
    change word ∈ [first,second,light] at listed
    have checks : ∀ j : Fin 5,
        flipAt j first ∉ [first,second,light] ∧ flipAt j second ∉ [first,second,light] ∧
          flipAt j light ∉ [first,second,light] := by decide +kernel
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact (checks i).1
    · exact (checks i).2.1
    · exact (checks i).2.2

def target : Distro (Word 5) :=
  ⟨⟨[(first,2),(second,2),(light,1)],5,by decide,by decide⟩⟩

theorem targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells) := by
  intro entry here _
  change entry ∈ [(first,2),(second,2),(light,1)] at here
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at here
  rcases here with rfl | rfl | rfl
  · exact by decide +kernel
  · exact by decide +kernel
  · exact by decide +kernel

theorem positive : target.GridPositive code.grid := by
  intro word here
  change word ∈ [first,second,light] at here
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at here
  rcases here with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem distances :
    Distance.distance first second = 2 ∧ Distance.distance first light = 3 ∧ Distance.distance second light = 5 := by
  decide +kernel

theorem target_masses :
    QProb.Equiv (target.pmf first) ⟨2,5,by decide⟩ ∧
      QProb.Equiv (target.pmf second) ⟨2,5,by decide⟩ ∧
      QProb.Equiv (target.pmf light) ⟨1,5,by decide⟩ := by
  decide +kernel

private theorem firstIn : first ∈ code.grid.cells := by decide +kernel
private theorem secondIn : second ∈ code.grid.cells := by decide +kernel

/-- The two one-flip costs are identical as exact logarithmic
expressions, at every positive acceptance. -/
theorem one_flip_baselines_equal (a : QProb) (live : 0 < a.num) (unit : QProb.LE a QProb.one) (pivot : Fin 5) :
    ExactLog.Equiv
      (code.nonuniformOneFlip first a live unit target targetSupport (positive first firstIn) firstIn pivot).cost
      (code.nonuniformOneFlip second a live unit target targetSupport (positive second secondIn) secondIn pivot).cost := by
  let heavyMass := QProb.mul a (target.pmf first)
  let lightMass := QProb.mul a (target.pmf light)
  let r := otherMass a
  let H := entropyTerm heavyMass
  let L := entropyTerm lightMass
  let C := entropyTerm (QProb.add heavyMass r)
  have sameMass : QProb.Equiv (target.pmf second) (target.pmf first) := by decide +kernel
  have heavySame := QProb.mul_congr (QProb.equiv_refl a) sameMass
  have firstShape := code.nonuniformOneFlip_cost first a live unit target targetSupport
    (positive first firstIn) firstIn pivot
  have secondShape := code.nonuniformOneFlip_cost second a live unit target targetSupport
    (positive second secondIn) secondIn pivot
  have firstExact : ExactLog.Equiv
      (code.nonuniformOneFlip first a live unit target targetSupport (positive first firstIn) firstIn pivot).cost
      (ExactLog.add C (ExactLog.add H L)) := by
    refine ExactLog.equiv_trans firstShape ?_
    change ExactLog.Equiv (ExactLog.listSum ([first,second,light].map (fun z =>
      entropyTerm (QProb.add (QProb.mul a (target.pmf z)) (if z = first then r else QProb.zero))))) _
    simp only [List.map_cons,List.map_nil,if_neg (show second ≠ first by decide +kernel),
      if_neg (show light ≠ first by decide +kernel),ExactLog.listSum,ExactLog.add_zero]
    exact ExactLog.add_congr (ExactLog.equiv_refl C)
      (ExactLog.add_congr (entropyTerm_congr (QProb.equiv_trans (QProb.add_zero _) heavySame))
        (entropyTerm_congr (QProb.add_zero _)))
  have secondExact : ExactLog.Equiv
      (code.nonuniformOneFlip second a live unit target targetSupport (positive second secondIn) secondIn pivot).cost
      (ExactLog.add H (ExactLog.add C L)) := by
    refine ExactLog.equiv_trans secondShape ?_
    change ExactLog.Equiv (ExactLog.listSum ([first,second,light].map (fun z =>
      entropyTerm (QProb.add (QProb.mul a (target.pmf z)) (if z = second then r else QProb.zero))))) _
    simp only [List.map_cons,List.map_nil,if_neg (show first ≠ second by decide +kernel),
      if_neg (show light ≠ second by decide +kernel),ExactLog.listSum,ExactLog.add_zero]
    exact ExactLog.add_congr (entropyTerm_congr (QProb.add_zero _))
      (ExactLog.add_congr (entropyTerm_congr (QProb.add_congr heavySame (QProb.equiv_refl _)))
        (entropyTerm_congr (QProb.add_zero _)))
  refine ExactLog.equiv_trans firstExact (ExactLog.equiv_trans ?_ (ExactLog.equiv_symm secondExact))
  rw [← ExactLog.add_assoc C H L,← ExactLog.add_assoc H C L]
  exact ExactLog.add_congr (ExactLog.add_comm _ _) (ExactLog.equiv_refl _)

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
