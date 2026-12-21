import Thesis.Probability.Distros.SharedSeedCode
import Thesis.Probability.FiniteSignedProduct
import Thesis.Probability.FiniteProductBlocks
import Thesis.Probability.FiniteLinearResponse
import Thesis.Probability.FiniteEnumerationBounds

/-!
# Independent parity components

A parity check partitions raw proposals into the accepted even sector and
the rejected odd sector. The difference of the two integer counts is a
product of signed one-coordinate counts. This preserves even/odd zero
counts and determinism, and applies before the acceptance conditioning.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

/-- `true` records an odd number of true coordinates. -/
def odd (word : Word n) : Bool :=
  (List.finRange n).foldl (fun total index => Bool.xor total (word index)) false

theorem odd_succ (word : Word (n+1)) :
    odd word = Bool.xor (odd (fun i : Fin n => word i.castSucc)) (word (Fin.last n)) := by
  simp only [odd,List.finRange_succ_last,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]

@[simp] theorem odd_extend (tail : Bool) (initial : Word n) :
    odd (extend (Value := fun _ => Bool) tail initial) = Bool.xor (odd initial) tail := by
  rw [odd_succ]
  simp only [extend_castSucc,extend_last]

/-- Appending the parity of the earlier bits yields the unique even
extension of those bits. -/
def complete (initial : Word n) : Word (n+1) := extend (Value := fun _ => Bool) (odd initial) initial

@[simp] theorem odd_complete (initial : Word n) : odd (complete initial) = false := by
  rw [complete,odd_extend]
  cases odd initial <;> rfl

theorem complete_of_even (word : Word (n+1)) (even : odd word = false) :
    complete (fun i : Fin n => word i.castSucc) = word := by
  have same : odd (fun i : Fin n => word i.castSucc) = word (Fin.last n) := by
    rw [odd_succ] at even
    cases a : odd (fun i : Fin n => word i.castSucc) <;> cases b : word (Fin.last n) <;>
      simp only [a,b] at even ⊢ <;> first | rfl | cases even
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [complete,extend_last] using same
  · simp only [complete,extend_castSucc]

theorem odd_flip (word : Word n) (i : Fin n) : odd (flipAt i word) = !(odd word) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have initial : (fun j : Fin n => flipAt (Fin.last n) word j.castSucc) = (fun j : Fin n => word j.castSucc) :=
        funext (fun j => flipAt_else _ _ word (castSucc_ne_last j))
      rw [odd_succ,odd_succ,flipAt_here,initial]
      cases odd (fun j : Fin n => word j.castSucc) <;> cases word (Fin.last n) <;> rfl
    · have initial : (fun i : Fin n => flipAt j.castSucc word i.castSucc) = flipAt j (fun i : Fin n => word i.castSucc) := by
        funext i
        by_cases same : i = j
        · subst i; simp only [flipAt_here]
        · have aside : i.castSucc ≠ j.castSucc := fun h => same (Fin.ext (congrArg (fun k : Fin (n+1) => k.val) h))
          rw [flipAt_else _ _ _ aside, flipAt_else _ _ _ same]
      rw [odd_succ,odd_succ,flipAt_else _ _ _ (last_ne_castSucc j),initial,ih _ j]
      cases odd (fun j : Fin n => word j.castSucc) <;> cases word (Fin.last n) <;> rfl

private instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Enumerate exactly one even word for each initial. -/
def cells (n : Nat) : List (Word (n+1)) := (ExchangeableCountEntropy.binaryGrid n).cells.map complete

theorem mem_cells (word : Word (n+1)) : word ∈ cells n ↔ odd word = false := by
  constructor
  · intro present
    obtain ⟨initial,_,rfl⟩ := List.mem_map.mp present
    exact odd_complete initial
  · intro even
    exact List.mem_map.mpr ⟨_,ExchangeableCountEntropy.binaryGrid_complete _ _,complete_of_even word even⟩

/-- Even parity on at least one bit is a separated code. Extensions
cover the entire accepted sector and single flips always leave it. -/
def code (n : Nat) : Code (n+1) where
  grid := ⟨cells n,ConstructivePermutation.nodup_map_of_injective_on _ _ (fun x _ y _ same =>
    funext (fun i => by simpa only [complete,extend_castSucc] using congrFun same i.castSucc))
    (ExchangeableCountEntropy.binaryGrid n).distinct⟩
  positive := List.length_pos_of_mem ((mem_cells (complete (fun _ : Fin n => false))).mpr (odd_complete _))
  separated i word present flipped := by
    have no := (mem_cells word).mp present
    have yes := (mem_cells (flipAt i word)).mp flipped
    rw [odd_flip,no] at yes
    cases yes

/-- The parity sector on `n+1` bits has one member per `n`-bit
assignment, hence exactly `2^n` members. -/
theorem code_size (n : Nat) : (code n).grid.cells.length = 2^n := by
  change (cells n).length = _
  rw [cells,List.length_map]
  change (enumeration n (fun _ => Bool) (fun _ => [false,true])).length = _
  rw [enumeration_length]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natProduct,ih,Nat.pow_succ,Nat.mul_comm]
    rfl

theorem code_accept (word : Word (n+1)) : (code n).accept word = !(odd word) := by
  apply Bool.eq_iff_iff.mpr
  rw [(code n).accepts_iff]
  change word ∈ cells n ↔ (!odd word) = true
  rw [mem_cells]
  cases odd word <;> simp

/-- The parity character of a Bernoulli coordinate has weight
`denominator − 2 * true numerator`. This can be negative even though
the underlying finite law has only natural weights. -/
theorem bernoulli_sign (p : QProb) (bounded : QProb.LE p QProb.one) :
    (QProb.bernoulliRecord p bounded).signedMass characterSign = (p.den : Int)-2*(p.num : Int) := by
  have le : p.num ≤ p.den := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  change (QProb.bernoulliRecord p bounded).signedMass (fun bit => characterSign (id bit)) = _
  rw [signedMass_character _ id]
  change ((p.den-p.num : Nat) : Int) - (p.num : Int) = _
  rw [Int.natCast_sub le]
  omega

/-- Exact parity product identity on the actual independent component.
The numerator is even count minus odd count, with the original common
product denominator. -/
theorem component_counts [DecidableEq Z] (model : Protocol Z n) (seed : Z) :
    (eventMass (model.component seed).atoms (fun word => !odd word) : Int)-
      (eventMass (model.component seed).atoms odd : Int) =
      iProduct n (fun i => (model.chance seed i).den - (2 : Int)*(model.chance seed i).num) := by
  rw [← signedMass_character]
  have factor : (fun word : Word n => characterSign (odd word)) =
      (fun word => iProduct n (fun i => characterSign (word i))) :=
    funext (fun word => (iProduct_characterSign n word).symm)
  rw [factor]
  exact (record_signedMass_rectangular n (fun _ => Bool) (fun i => QProb.bernoulliRecord (model.chance seed i)
    (model.bounded seed i)) (fun _ => characterSign)).trans
    (iProduct_congr _ _ _ (fun i => bernoulli_sign (model.chance seed i) (model.bounded seed i)))


private def minorWeight (p : QProb) : Nat := min p.num (p.den-p.num)

private theorem modal_weight (p : QProb) (bounded : QProb.LE p QProb.one) :
    eventMass (QProb.bernoulliRecord p bounded).atoms (singletonEvent (modalBit p)) = p.den-minorWeight p := by
  have le : p.num ≤ p.den := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  by_cases high : p.den-p.num ≤ p.num
  · rw [show modalBit p = true from decide_eq_true high]
    change p.num = p.den-minorWeight p
    rw [minorWeight,Nat.min_eq_right high]
    omega
  · rw [show modalBit p = false from decide_eq_false high]
    change p.den-p.num = p.den-minorWeight p
    rw [minorWeight,Nat.min_eq_left (by omega)]

private theorem character_modal (p : QProb) (bounded : QProb.LE p QProb.one) :
    (p.den : Int)-2*(p.num : Int) = characterSign (modalBit p) * ((p.den-2*minorWeight p : Nat) : Int) := by
  have le : p.num ≤ p.den := by simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  by_cases high : p.den-p.num ≤ p.num
  · rw [show modalBit p = true from decide_eq_true high]
    rw [minorWeight,Nat.min_eq_right high,Int.natCast_sub (by omega : 2*(p.den-p.num) ≤ p.den),Int.natCast_mul,
      Int.natCast_sub le]
    change (p.den : Int)-2*(p.num : Int) = (-1 : Int)*((p.den : Int)-2*((p.den : Int)-(p.num : Int)))
    omega
  · rw [show modalBit p = false from decide_eq_false high]
    rw [minorWeight,Nat.min_eq_left (by omega),Int.natCast_sub (by omega : 2*p.num ≤ p.den),Int.natCast_mul]
    change (p.den : Int)-2*(p.num : Int) = (1 : Int)*((p.den : Int)-2*(p.num : Int))
    omega

private theorem natProduct_mono (n : Nat) (a b : Fin n → Nat) (le : ∀ i, a i ≤ b i) :
    natProduct n a ≤ natProduct n b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.mul_le_mul (le _) (ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => le i.castSucc))

private theorem natProduct_equal (n : Nat) (a b : Fin n → Nat) (equal : ∀ i, a i = b i) :
    natProduct n a = natProduct n b := congrArg (natProduct n) (funext equal)

/-- The probability of the chosen modal word uses the larger of the two
coordinate masses at every coordinate. -/
theorem component_mode_count [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    eventMass (model.component z).atoms (singletonEvent (model.modalWord z)) =
      natProduct n (fun i => (model.chance z i).den-minorWeight (model.chance z i)) := by
  let d (_ : Fin n) : DecidableEq Bool := inferInstance
  have factor := eventMass_atoms n (fun _ => Bool)
    (fun i => QProb.bernoulliRecord (model.chance z i) (model.bounded z i))
    (fun i b => @decide (b = model.modalWord z i) (d i _ _))
  rw [rectangularEvent_assignment_singleton d (model.modalWord z)] at factor
  exact factor.trans (natProduct_equal _ _ _ (fun i => modal_weight (model.chance z i) (model.bounded z i)))

/-- The nonnegative factors in the parity character measure the
deterministic part of each Bernoulli coordinate. A fair coordinate
contributes zero, and a deterministic bit contributes its whole row. -/
private theorem component_modal_character [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    (eventMass (model.component z).atoms (fun w => !odd w) : Int)-
      (eventMass (model.component z).atoms odd : Int) =
      characterSign (odd (model.modalWord z)) *
        (natProduct n (fun i => (model.chance z i).den-2*minorWeight (model.chance z i)) : Int) := by
  let weights := fun i => (model.chance z i).den-2*minorWeight (model.chance z i)
  change _ = _ * (natProduct n weights : Int)
  rw [component_counts]
  refine (iProduct_congr _ _ (fun i => characterSign (model.modalWord z i) * (weights i : Int))
    (fun i => character_modal (model.chance z i) (model.bounded z i))).trans ?_
  rw [iProduct_mul,iProduct_characterSign,iProduct_nat]
  rfl

/-- The signed parity difference has the sign of the modal word, with
absolute value at most the mass of that word. This remains true when a
coordinate is fair and the parity difference is zero. -/
theorem parity_mode_count [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    let r := model.component z
    let even := eventMass r.atoms (fun w => !odd w)
    let rejected := eventMass r.atoms odd
    let m := eventMass r.atoms (singletonEvent (model.modalWord z))
    (if odd (model.modalWord z) then even ≤ rejected else even ≤ rejected+m) := by
  let weights := fun i => (model.chance z i).den-2*minorWeight (model.chance z i)
  have factor := component_modal_character model z
  change _ = _ * (natProduct n weights : Int) at factor
  have bound := natProduct_mono n weights (fun i => (model.chance z i).den-minorWeight (model.chance z i)) (fun i => by
    dsimp only [weights]
    omega)
  rw [← component_mode_count model z] at bound
  cases parity : odd (model.modalWord z) <;> simp only [parity,characterSign,if_true,if_false,Bool.false_eq_true] at factor ⊢ <;>
    omega

/-- The normalized parity bias is bounded by the square of the raw
modal-cell probability. Coordinatewise this is
`d * (d - 2p) ≤ (d - p)^2` for the minor weight `p`. The bound
remains valid at fair or deterministic coordinates and requires no
division by the bias or by a singleton count. -/
theorem parity_mode_count_squared [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    let r := model.component z
    let even := eventMass r.atoms (fun w => !odd w)
    let rejected := eventMass r.atoms odd
    let m := eventMass r.atoms (singletonEvent (model.modalWord z))
    r.den * even ≤ r.den * rejected + m*m := by
  let d := fun i => (model.chance z i).den
  let p := fun i => minorWeight (model.chance z i)
  let r := model.component z
  have point : ∀ i, d i * (d i - 2*p i) ≤ (d i-p i)*(d i-p i) := by
    intro i
    have le : 2*p i ≤ d i := by
      dsimp only [p,minorWeight,d]
      omega
    let a := d i - 2*p i
    have first : d i = a+2*p i := by dsimp only [a]; omega
    have second : d i-p i = a+p i := by dsimp only [a]; omega
    calc
      d i * (d i - 2*p i) = (a+2*p i)*a := congrArg (fun x => x*a) first
      _ ≤ (a+p i)*(a+p i) := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (p i) a,
          Nat.two_mul,Nat.add_assoc]
        omega
      _ = (d i-p i)*(d i-p i) := by rw [second]
  have products (k : Nat) (a b : Fin k → Nat) :
      natProduct k (fun i => a i*b i) = natProduct k a*natProduct k b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [natProduct,natProduct,natProduct,ih]
      ac_rfl
  have compared := natProduct_mono n _ _ point
  rw [products,products] at compared
  change natProduct n d * natProduct n (fun i => d i-2*p i) ≤ _ at compared
  have den : natProduct n d = r.den := by
    refine (natProduct_congr n d _ (fun i => ?_)).trans
      (record_den_eq_natProduct n (fun _ => Bool) (fun i =>
        QProb.bernoulliRecord (model.chance z i) (model.bounded z i))).symm
    change d i = d i-(model.chance z i).num+(model.chance z i).num
    have bounded := model.bounded z i
    change (model.chance z i).num*1 ≤ 1*(d i) at bounded
    exact (Nat.sub_add_cancel (by simpa only [Nat.mul_one,Nat.one_mul] using bounded)).symm
  have mode : natProduct n (fun i => d i-p i) =
      eventMass r.atoms (singletonEvent (model.modalWord z)) := (component_mode_count model z).symm
  rw [den,mode] at compared
  have character := component_modal_character model z
  change _ = _ * (natProduct n (fun i => d i-2*p i) : Int) at character
  let e := eventMass r.atoms (fun w => !odd w)
  let o := eventMass r.atoms odd
  let t := natProduct n (fun i => d i-2*p i)
  let m := eventMass r.atoms (singletonEvent (model.modalWord z))
  change r.den*t ≤ m*m at compared
  change r.den*e ≤ r.den*o+m*m
  change (e : Int)-(o : Int) = _*(t : Int) at character
  cases modeOdd : odd (model.modalWord z)
  · simp only [modeOdd,characterSign,Bool.false_eq_true,if_false,Int.one_mul] at character
    have mass : e = o+t := by omega
    rw [mass,Nat.mul_add]
    exact Nat.add_le_add_left compared _
  · simp only [modeOdd,characterSign,if_true,Int.neg_mul,Int.one_mul] at character
    have order : e ≤ o := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ order) (Nat.le_add_right _ _)

/-- Departure from the modal word costs at most twice the rejection.
When the modal word is itself odd, rejection is at least one half.
The even-mode case is the sharper signed-product inequality above. -/
theorem mismatch_count [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    eventMass (model.component z).atoms (fun w => !singletonEvent (model.modalWord z) w) ≤
      2*eventMass (model.component z).atoms odd := by
  have split := eventMass_add_complement (model.component z).atoms odd
  have splitMode := eventMass_add_complement (model.component z).atoms (singletonEvent (model.modalWord z))
  have compared := parity_mode_count model z
  cases parity : odd (model.modalWord z) <;> simp only [parity,if_true,if_false,Bool.false_eq_true] at compared <;> omega


/-- The selected proposal must be both accepted and equal to the raw
component's modal word. An odd mode gives no selected mass. -/
def acceptedMatch [DecidableEq Z] (model : Protocol Z n) : Event (Z × Word n) :=
  fun pair => (!odd pair.2) && singletonEvent (model.modalWord pair.1) pair.2

/-- One component places at least its even count minus its odd count
on the accepted modal match. This untruncated form combines linearly
under mixtures, and the left side is always nonnegative. -/
theorem match_count [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    let r := model.component z
    eventMass r.atoms (fun w => !odd w) ≤
      eventMass r.atoms (fun w => acceptedMatch model (z,w))+eventMass r.atoms odd := by
  have compared := parity_mode_count model z
  cases parity : odd (model.modalWord z)
  · have equal : (fun w => acceptedMatch model (z,w)) = singletonEvent (model.modalWord z) := by
      funext w
      by_cases same : w = model.modalWord z
      · subst w; simp [acceptedMatch,parity,singletonEvent]
      · simp [acceptedMatch,singletonEvent,same]
    rw [equal]
    simp only [parity,Bool.false_eq_true,if_false] at compared
    omega
  · simp only [parity,if_true] at compared
    omega

private theorem probability_match [DecidableEq Z] (model : Protocol Z n) (z : Z) :
    let r := model.component z
    QProb.LE (r.probVal (fun w => !odd w))
      (QProb.add (r.probVal (fun w => acceptedMatch model (z,w))) (r.probVal odd)) := by
  let r := model.component z
  refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_mk_same_den r.den r.den_pos _ _)) ?_
  exact QProb.le_of_same_den rfl (match_count model z)

/-- Integrating the signed component bound yields the actual mixture
bound. In particular the selected mass is at least twice the even
acceptance minus one. The tagged event retains split seed tickets. -/
theorem proposal_match [DecidableEq Z] (model : Protocol Z n) :
    QProb.LE (model.proposal.probVal (fun w => !odd w))
      (QProb.add (model.tagged.probVal (acceptedMatch model)) (model.proposal.probVal odd)) := by
  let p := model.seed.pmf
  let yes := fun z => (model.component z).probVal (fun w => !odd w)
  let reject := fun z => (model.component z).probVal odd
  let selected := fun z => (model.component z).probVal (fun w => acceptedMatch model (z,w))
  have arithmetic (z : Z) : QProb.LE (QProb.mul (p z) (yes z))
      (QProb.add (QProb.mul (p z) (selected z)) (QProb.mul (p z) (reject z))) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
      (QProb.mul_le_mul (QProb.le_refl _) (probability_match model z))
  have total := QProb.listSum_map_mono model.grid.cells _ _ (fun z _ => arithmetic z)
  have e := model.proposal_event (fun w => !odd w)
  have r := model.proposal_event odd
  have m := model.tagged_event (acceptedMatch model)
  refine QProb.le_congr (QProb.equiv_symm e) ?_ total
  exact QProb.equiv_trans (QProb.listSum_map_add _ _ _)
    (QProb.add_congr (QProb.equiv_symm m) (QProb.equiv_symm r))

/-- Lift the dimension-independent probability of a disagreement to the
joint seed and proposal record. This bound applies also when both
settings give the same marginal on a restricted coordinate. -/
theorem tagged_mismatch [DecidableEq Z] (model : Protocol Z n) :
    QProb.LE (model.tagged.probVal (fun pair => !singletonEvent (model.modalWord pair.1) pair.2))
      (QProb.scale 2 (model.proposal.probVal odd)) := by
  let failed : Event (Z × Word n) := fun pair => !singletonEvent (model.modalWord pair.1) pair.2
  let minor := fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal odd)
  have step (z : Z) :
      QProb.LE (QProb.mul (model.seed.pmf z) ((model.component z).probVal (fun w => failed (z,w))))
        (QProb.scale 2 (minor z)) := by
    have bound : QProb.LE ((model.component z).probVal (fun w => failed (z,w)))
        (QProb.scale 2 ((model.component z).probVal odd)) := QProb.le_of_same_den rfl (mismatch_count model z)
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.mul_le_mul (QProb.le_refl (model.seed.pmf z)) bound)
    simp only [QProb.Equiv,QProb.mul,QProb.scale,minor]
    ac_rfl
  have sums := QProb.listSum_map_mono model.grid.cells _ _ (fun z _ => step z)
  have scaled := QProb.listSum_scale (model.grid.cells.map minor) 2
  rw [List.map_map] at scaled
  exact QProb.le_congr (QProb.equiv_symm (model.tagged_event failed))
    (QProb.equiv_trans scaled (QProb.scale_congr 2 (QProb.equiv_symm (model.proposal_event odd)))) sums


/-- A component with zero rejected mass is concentrated at its modal
word. This is a law-level statement, so represented zero-weight proposals
outside that singleton do not cause any exception. -/
theorem certain_mode [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (certain : eventMass (model.component z).atoms odd = 0) :
    QProb.Equiv ((model.component z).probVal (singletonEvent (model.modalWord z))) QProb.one := by
  have miss := mismatch_count model z
  have all := (eventMass_add_complement (model.component z).atoms (singletonEvent (model.modalWord z))).trans
    (model.component z).total_mass
  change eventMass (model.component z).atoms (singletonEvent (model.modalWord z)) * 1 =
    1 * (model.component z).den
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
