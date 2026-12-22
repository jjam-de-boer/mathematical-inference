import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.FiniteProductBlocks
import Thesis.Probability.FiniteProductResponse

/-!
# A Bernoulli product is a mixture of subcubes through its mode

At one coordinate a fair draw uses twice the smaller ticket count.
The rest of the tickets draw the chosen mode. Independent choices of
which coordinates use the fair part give the finite subcube mixture.
The expansion is proof-side and does not enumerate subcubes in the
reduction's encoder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Parity

open FiniteProbRecord FiniteProduct

local instance subcubeWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def minorTickets (p : QProb) : Nat := min p.num (p.den-p.num)

private def modalTickets (p : QProb) : Nat := p.den - 2*minorTickets p

/-- Tickets belonging to the selected subcube and producing the given
word. Every compatible word gets the same product count, as each free
coordinate has the same positive and negative ticket counts. -/
def subcubeTickets {n : Nat} (bias : Fin n → QProb) (mask word : Word n) : Nat :=
  natProduct n (fun i => if mask i then minorTickets (bias i)
    else if word i = modalBit (bias i) then modalTickets (bias i) else 0)

private theorem local_mask_expansion (p : QProb) (bounded : QProb.LE p QProb.one) (value : Bool) :
    eventMass (QProb.bernoulliRecord p bounded).atoms (singletonEvent value) =
      (if value = modalBit p then modalTickets p else 0) + minorTickets p := by
  have fit : p.num ≤ p.den := by
    simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  by_cases high : p.den-p.num ≤ p.num
  · have mode : modalBit p = true := decide_eq_true high
    rw [mode]
    unfold modalTickets minorTickets
    rw [Nat.min_eq_right high]
    cases value
    · change p.den-p.num = 0 + (p.den-p.num)
      omega
    · change p.num = (p.den-2*(p.den-p.num)) + (p.den-p.num)
      omega
  · have mode : modalBit p = false := decide_eq_false high
    have low : p.num ≤ p.den-p.num := by omega
    rw [mode]
    unfold modalTickets minorTickets
    rw [Nat.min_eq_left low]
    cases value
    · change p.den-p.num = (p.den-2*p.num) + p.num
      omega
    · change p.num = 0 + p.num
      omega

private theorem sum_scale {A : Type u} (items : List A) (f : A → Nat) (k : Nat) :
    (items.map (fun x => k*f x)).sum = k*(items.map f).sum := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.mul_zero]
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_product_masks (n : Nat) (f : Fin n → Bool → Nat) :
    (((ExchangeableCountEntropy.binaryGrid n).cells).map
      (fun mask => natProduct n (fun i => f i (mask i)))).sum =
      natProduct n (fun i => f i false + f i true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let rows := (ExchangeableCountEntropy.binaryGrid n).cells
    change (((rows.map (extend (Value := fun _ => Bool) false)) ++
      ((rows.map (extend (Value := fun _ => Bool) true)) ++ [])).map
        (fun mask : Word (n+1) => natProduct (n+1) (fun i => f i (mask i)))).sum =
      natProduct (n+1) (fun i => f i false + f i true)
    simp only [List.append_nil,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      natProduct,extend_last,extend_castSucc]
    rw [sum_scale, sum_scale, ih]
    exact (Nat.add_mul _ _ _).symm

/-- Exact expansion of the singleton law of an independent product on
its original denominator. For each mask the contribution is uniform
over the words compatible with the original mode. Summing over all
masks, including null masks and null contributions, recovers the
original singleton mass. -/
theorem component_subcube_expansion [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (word : Word n) :
    eventMass (model.component z).atoms (singletonEvent word) =
      (((ExchangeableCountEntropy.binaryGrid n).cells).map
        (fun mask => subcubeTickets (model.chance z) mask word)).sum := by
  let d (_ : Fin n) : DecidableEq Bool := inferInstance
  have product := eventMass_atoms n (fun _ => Bool)
    (fun i => QProb.bernoulliRecord (model.chance z i) (model.bounded z i))
    (fun i b => @decide (b = word i) (d i _ _))
  rw [rectangularEvent_assignment_singleton d word] at product
  refine product.trans ?_
  let f := fun (i : Fin n) (active : Bool) =>
    if active then minorTickets (model.chance z i)
    else if word i = modalBit (model.chance z i) then modalTickets (model.chance z i) else 0
  change natProduct n (fun i =>
    eventMass (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).atoms
      (singletonEvent (word i))) = _
  refine (natProduct_congr _ _ _ (fun i => local_mask_expansion (model.chance z i)
    (model.bounded z i) (word i))).trans ?_
  exact (sum_product_masks n f).symm

/-- A mask contains the modal word when its fixed coordinates agree.
Any two compatible words have identical subcube ticket counts. -/
theorem subcubeTickets_uniform {n : Nat} (bias : Fin n → QProb) (mask word : Word n)
    (compatible : ∀ i, mask i = false → word i = modalBit (bias i)) :
    subcubeTickets bias mask word = subcubeTickets bias mask (fun i => modalBit (bias i)) := by
  apply natProduct_congr
  intro i
  cases h : mask i
  · simp only [Bool.false_eq_true, if_false, compatible i h, if_true]
  · simp only [if_true]

private theorem product_zero_of_factor (n : Nat) (values : Fin n → Nat)
    (i : Fin n) (null : values i = 0) : natProduct n values = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i null
    · intro h
      rw [natProduct,h,Nat.zero_mul]
    · intro h
      rw [natProduct,ih _ _ h,Nat.mul_zero]

/-- Words disagreeing with a fixed coordinate carry no subcube tickets. -/
theorem subcubeTickets_off {n : Nat} (bias : Fin n → QProb) (mask word : Word n)
    (i : Fin n) (fixed : mask i = false) (different : word i ≠ modalBit (bias i)) :
    subcubeTickets bias mask word = 0 := by
  apply product_zero_of_factor _ _ i
  simp only [fixed, Bool.false_eq_true, if_false, if_neg different]

/-- Set the active coordinates to fair draws, and fix every other bit
to the original component's mode. The seed law is reused only to supply
the type and grid of the resulting protocol. -/
def uniformMaskedProtocol [DecidableEq Z] (model : Protocol Z n) (mask : Word n) : Protocol Z n :=
  { model with
    chance := fun z i => if mask i then ⟨1,2,by decide⟩
      else if model.modalWord z i then QProb.one else QProb.zero
    bounded := fun z i => by
      cases mask i
      · cases model.modalWord z i <;>
          simp only [Bool.false_eq_true,if_false,if_true] <;> decide
      · simp only [if_true]
        decide }

/-- A subcube with at least one free coordinate divides its uniform
mass equally between the two parities. The fair coordinate makes the
signed parity product zero independently of all other coordinates. -/
theorem uniformMasked_parity [DecidableEq Z] (model : Protocol Z n) (mask : Word n)
    (z : Z) (i : Fin n) (free : mask i = true) :
    let r := (uniformMaskedProtocol model mask).component z
    eventMass r.atoms (fun w => !odd w) = eventMass r.atoms odd := by
  intro r
  have signed := component_counts (uniformMaskedProtocol model mask) z
  have zeroFactor : iProduct n (fun j => ((uniformMaskedProtocol model mask).chance z j).den -
      (2 : Int)*((uniformMaskedProtocol model mask).chance z j).num) = 0 := by
    refine iProduct_eq_zero _ _ i ?_
    simp only [uniformMaskedProtocol, free, if_true]
    rfl
  change (eventMass r.atoms (fun w => !odd w) : Int) - (eventMass r.atoms odd : Int) = _ at signed
  rw [zeroFactor] at signed
  omega

/-- The probability of choosing a mask is a product of the probabilities
of selecting the fair and deterministic parts at each coordinate. -/
def subcubeWeight {n : Nat} (bias : Fin n → QProb) (mask : Word n) : QProb :=
  qProduct n (fun i =>
    ⟨if mask i then 2*minorTickets (bias i) else modalTickets (bias i),
      (bias i).den, (bias i).den_pos⟩)

private theorem qProduct_num_den (n : Nat) (f : Fin n → QProb) :
    (qProduct n f).num = natProduct n (fun i => (f i).num) ∧
      (qProduct n f).den = natProduct n (fun i => (f i).den) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨num,den⟩ := ih (fun i => f i.castSucc)
    exact ⟨congrArg (fun x => (f (Fin.last n)).num*x) num,
      congrArg (fun x => (f (Fin.last n)).den*x) den⟩

private theorem local_mask_weights (p : QProb) (bounded : QProb.LE p QProb.one) :
    modalTickets p + 2*minorTickets p = p.den := by
  have fit : p.num ≤ p.den := by
    simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using bounded
  by_cases high : p.den-p.num ≤ p.num
  · have half : 2*(p.den-p.num) ≤ p.den := by omega
    simpa only [modalTickets,minorTickets,Nat.min_eq_right high] using Nat.sub_add_cancel half
  · have low : p.num ≤ p.den-p.num := by omega
    have half : 2*p.num ≤ p.den := by omega
    simpa only [modalTickets,minorTickets,Nat.min_eq_left low] using Nat.sub_add_cancel half

/-- All mask weights sum to one on the component's common denominator.
This includes masks whose selection probability is zero. -/
theorem subcubeWeights_normalized {n : Nat} (bias : Fin n → QProb)
    (bounded : ∀ i, QProb.LE (bias i) QProb.one) :
    QProb.Equiv (QProb.listSum ((ExchangeableCountEntropy.binaryGrid n).cells.map
      (subcubeWeight bias))) QProb.one := by
  let den := natProduct n (fun i => (bias i).den)
  have denPos := natProduct_positive _ _ (fun i => (bias i).den_pos)
  let rows := (ExchangeableCountEntropy.binaryGrid n).cells
  let f := fun (i : Fin n) (b : Bool) =>
    if b then 2*minorTickets (bias i) else modalTickets (bias i)
  let integerWeights := fun mask : Word n => natProduct n (fun i => f i (mask i))
  have same : QProb.Equiv (QProb.listSum (rows.map (subcubeWeight bias)))
      (QProb.listSum (rows.map (fun x => ⟨integerWeights x, den, denPos⟩))) := by
    apply QProb.listSum_map_congr
    intro x
    obtain ⟨num,denom⟩ := qProduct_num_den n
      (fun i => ⟨f i (x i),(bias i).den,(bias i).den_pos⟩)
    change (subcubeWeight bias x).num*den = integerWeights x*(subcubeWeight bias x).den
    rw [show (subcubeWeight bias x).num = integerWeights x from num,
      show (subcubeWeight bias x).den = den from denom]
  have sum : (rows.map integerWeights).sum = den :=
    (sum_product_masks n f).trans (natProduct_congr _ _ _ (fun i => local_mask_weights (bias i) (bounded i)))
  have clear := QProb.listSum_mk_same_den den denPos (rows.map integerWeights)
  rw [List.map_map] at clear
  exact QProb.equiv_trans same (QProb.equiv_trans clear
    (by change (rows.map integerWeights).sum*1 = 1*den; rw [sum, Nat.mul_one,Nat.one_mul]))

end Thesis.Probability.Distros.SharedSeedAcceptance.Parity
