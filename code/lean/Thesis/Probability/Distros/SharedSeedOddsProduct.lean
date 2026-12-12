import Thesis.Probability.Distros.SharedSeedCorrectedProduct
import Thesis.Probability.Distros.SharedSeedModalOdds

/-!
Prescribe a centre and rational off-centre odds. A local private
Bernoulli draw flips its centre bit with probability `odds/(1+odds)`.
At odds strictly below one the declared centre is the actual mode.
The same odds can therefore be used in the likelihood formula and in
the corrected product's exact uniformity certificate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance oddsProductWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def oddsDenom (o : QProb) : Nat := o.num + o.den

private theorem oddsDenom_pos (o : QProb) : 0 < oddsDenom o :=
  Nat.lt_of_lt_of_le o.den_pos (Nat.le_add_left _ _)

/-- Probability of the value true when the designated bit is `bit`
and its opposite is given the supplied odds. -/
def oddsBias (bit : Bool) (o : QProb) : QProb :=
  ⟨if bit then o.den else o.num, oddsDenom o, oddsDenom_pos o⟩

theorem oddsBias_bounded (bit : Bool) (o : QProb) : QProb.LE (oddsBias bit o) QProb.one := by
  cases bit
  · change o.num * 1 ≤ 1 * (o.num + o.den)
    simp only [Nat.mul_one,Nat.one_mul]
    exact Nat.le_add_right _ _
  · change o.den * 1 ≤ 1 * (o.num + o.den)
    simp only [Nat.mul_one,Nat.one_mul]
    exact Nat.le_add_left _ _

private theorem oddsBias_modalBit (bit : Bool) (o : QProb) (small : QProb.LT o QProb.one) :
    modalBit (oddsBias bit o) = bit := by
  have within : o.num < o.den := by
    simpa only [QProb.LT,QProb.one,Nat.mul_one,Nat.one_mul] using small
  cases bit
  · have below : ¬ (oddsBias false o).den - (oddsBias false o).num ≤ (oddsBias false o).num := by
      change ¬ o.num + o.den - o.num ≤ o.num
      omega
    exact decide_eq_false below
  · have above : (oddsBias true o).den - (oddsBias true o).num ≤ (oddsBias true o).num := by
      change o.num + o.den - o.den ≤ o.den
      omega
    exact decide_eq_true above

private theorem oddsBias_minor (bit : Bool) (o : QProb) (small : QProb.LT o QProb.one) :
    minorMass (oddsBias bit o) = ⟨o.num, oddsDenom o, oddsDenom_pos o⟩ := by
  have within : o.num ≤ o.den := by
    apply Nat.le_of_lt
    simpa only [QProb.LT,QProb.one,Nat.mul_one,Nat.one_mul] using small
  cases bit
  · have eq : o.num + o.den - o.num = o.den := by omega
    simp only [minorMass, oddsBias, Bool.false_eq_true, if_false, oddsDenom, eq, Nat.min_eq_left within]
  · have eq : o.num + o.den - o.den = o.num := by omega
    simp only [minorMass, oddsBias, if_true, oddsDenom, eq, Nat.min_eq_right within]

variable {n : Nat} (code : Code n) (center : Word n) (odds : Fin n → QProb)

private def biases (i : Fin n) : QProb := oddsBias (center i) (odds i)

private theorem biases_bounded (i : Fin n) : QProb.LE (biases center odds i) QProb.one :=
  oddsBias_bounded (center i) (odds i)

/-- The corrected independent-product protocol at prescribed odds.
The deterministic correction is computed by the same uniform-cell
ledger used for arbitrary product proposals. -/
def oddsProduct (listed : center ∈ code.grid.cells) : Protocol (Word n) n :=
  code.correctedProduct center (biases center odds) (biases_bounded center odds) listed

private theorem oddsProduct_chance (listed : center ∈ code.grid.cells) (i : Fin n) :
    (code.oddsProduct center odds listed).chance center i = biases center odds i := by
  simp only [oddsProduct, correctedProduct, if_true]

theorem oddsProduct_mode (listed : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one) :
    (code.oddsProduct center odds listed).modalWord center = center := by
  funext i
  unfold Protocol.modalWord
  rw [code.oddsProduct_chance center odds listed i]
  exact oddsBias_modalBit (center i) (odds i) (small i)

theorem oddsProduct_flipOdds (listed : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one)
    (i : Fin n) : QProb.Equiv ((code.oddsProduct center odds listed).flipOdds center i) (odds i) := by
  let W := code.oddsProduct center odds listed
  let o := odds i
  let q := minorMass (W.chance center i)
  have reduced : q = ⟨o.num, oddsDenom o, oddsDenom_pos o⟩ := by
    unfold q W
    rw [code.oddsProduct_chance center odds listed i]
    exact oddsBias_minor (center i) o (small i)
  have extra : oddsDenom o - o.num = o.den := by unfold oddsDenom; omega
  change (q.num*(otherMass q).den)*o.den = o.num*(q.den*(otherMass q).num)
  rw [reduced]
  simp only [otherMass, extra, Nat.mul_assoc]

/-- A product of masses bounded by one remains bounded by one. -/
theorem qProduct_le_one (count : Nat) (mass : Fin count → QProb)
    (bounded : ∀ i, QProb.LE (mass i) QProb.one) : QProb.LE (qProduct count mass) QProb.one := by
  induction count with
  | zero => exact QProb.le_refl _
  | succ count ih =>
    change QProb.LE (QProb.mul (mass (Fin.last count)) (qProduct count fun i => mass i.castSucc)) QProb.one
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one QProb.one)
      (QProb.mul_le_mul (bounded _) (ih _ (fun i => bounded i.castSucc)))

/-- The probability of a word in the chosen product component is the
modal probability times its monomial in the prescribed odds. -/
theorem oddsProduct_word_likelihood (listed : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one)
    (word : Word n) :
    let R := (code.oddsProduct center odds listed).component center
    QProb.Equiv (R.probVal (singletonEvent word))
      (QProb.mul (R.probVal (singletonEvent center))
        (qProduct n (fun i => if word i = center i then QProb.one else odds i))) := by
  let W := code.oddsProduct center odds listed
  have assigned := W.mode_likelihood center word
  rw [code.oddsProduct_mode center odds listed small] at assigned
  apply QProb.equiv_trans assigned
  apply QProb.mul_congr (QProb.equiv_refl _)
  apply qProduct_congr
  intro i
  by_cases same : word i = center i
  · simp only [if_pos same]
    exact QProb.equiv_refl _
  · simp only [if_neg same]
    exact code.oddsProduct_flipOdds center odds listed small i

private theorem oddsProduct_count_maximal (listed : center ∈ code.grid.cells)
    (small : ∀ i, QProb.LT (odds i) QProb.one) (word : Word n) :
    productCount (biases center odds) (biases_bounded center odds) word ≤
      productCount (biases center odds) (biases_bounded center odds) center := by
  let W := code.oddsProduct center odds listed
  let R := W.component center
  let m := R.probVal (singletonEvent center)
  let w := R.probVal (singletonEvent word)
  have product := code.oddsProduct_word_likelihood center odds listed small word
  have bounded : QProb.LE (qProduct n (fun i => if word i = center i then QProb.one else odds i)) QProb.one := by
    apply qProduct_le_one
    intro i
    by_cases same : word i = center i
    · simp only [if_pos same]
      exact QProb.le_refl _
    · simp only [if_neg same]
      exact Nat.le_of_lt (small i)
  have ordered : QProb.LE w m :=
    QProb.le_congr (QProb.equiv_symm product) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl m) bounded)
  have Rvalue : R = productProposal (biases center odds) (biases_bounded center odds) :=
    code.correctedProduct_component center (biases center odds) (biases_bounded center odds) listed
  change QProb.LE (R.probVal (singletonEvent word)) (R.probVal (singletonEvent center)) at ordered
  rw [Rvalue] at ordered
  exact Nat.le_of_mul_le_mul_right ordered (productProposal (biases center odds) (biases_bounded center odds)).den_pos

private theorem oddsProduct_center_positive (listed : center ∈ code.grid.cells)
    (small : ∀ i, QProb.LT (odds i) QProb.one) :
    0 < productCount (biases center odds) (biases_bounded center odds) center := by
  let W := code.oddsProduct center odds listed
  have supported : (W.component center).EventPositive (singletonEvent center) := by
    apply (W.component_word_positive center center).mpr
    intro i
    have readout : W.modalWord center i = center i := congrFun (code.oddsProduct_mode center odds listed small) i
    rw [← readout]
    let p := W.chance center i
    have minor := minorMass_le_half p (W.bounded center i)
    have denPositive := p.den_pos
    have enough : 0 < (otherMass (minorMass p)).num := by
      change min p.num (p.den - p.num) * 2 ≤ 1 * p.den at minor
      change 0 < p.den - min p.num (p.den - p.num)
      omega
    exact (QProb.equiv_num_pos_iff (modalBit_mass p (W.bounded center i))).mpr enough
  change 0 < eventMass (W.component center).atoms (singletonEvent center) at supported
  rw [show W.component center = productProposal (biases center odds) (biases_bounded center odds) from
    code.correctedProduct_component center (biases center odds) (biases_bounded center odds) listed] at supported
  exact supported

/-- The nonnegative monomial in odds that compares this word to the
designated centre. Its nonunit factors are exactly the flipped bits. -/
def oddsMonomial (word : Word n) : QProb :=
  qProduct n (fun i => if word i = center i then QProb.one else odds i)

/-- The unnormalized odds sum on an event. No rounded probabilities
or density normalizations enter this finite polynomial. -/
def oddsEventSum (event : Event (Word n)) : QProb :=
  QProb.listSum (((ExchangeableCountEntropy.binaryGrid n).cells.filter event).map (oddsMonomial center odds))

/-- The chosen product's event mass is its centre probability times
the corresponding odds sum. -/
theorem oddsProduct_event_likelihood (listed : center ∈ code.grid.cells)
    (small : ∀ i, QProb.LT (odds i) QProb.one) (event : Event (Word n)) :
    let R := (code.oddsProduct center odds listed).component center
    QProb.Equiv (R.probVal event) (QProb.mul (R.probVal (singletonEvent center)) (oddsEventSum center odds event)) := by
  let R := (code.oddsProduct center odds listed).component center
  let positive := R.probVal (singletonEvent center)
  let terms := (ExchangeableCountEntropy.binaryGrid n).cells.filter event
  have eventSum := R.probVal_equiv_listSum_singletons (ExchangeableCountEntropy.binaryGrid n).cells
    (ExchangeableCountEntropy.binaryGrid n).distinct (ExchangeableCountEntropy.binaryGrid_complete n) event
  refine QProb.equiv_trans eventSum (QProb.equiv_trans (QProb.listSum_map_congr terms _ _
    (fun word => code.oddsProduct_word_likelihood center odds listed small word)) ?_)
  have factored := QProb.mul_listSum positive (terms.map (oddsMonomial center odds))
  rw [List.map_map] at factored
  exact QProb.equiv_symm factored

/-- Acceptance and rejection share the same exact rational denominator
`N + B`, where `B` is the odds sum on the rejected words. -/
def oddsMixtureDenominator (B : QProb) : Nat := code.grid.cells.length * B.den + B.num

private theorem oddsMixtureDenominator_pos (B : QProb) : 0 < code.oddsMixtureDenominator B :=
  Nat.lt_of_lt_of_le (Nat.mul_pos code.positive B.den_pos) (Nat.le_add_right _ _)

def oddsMixtureRate (B : QProb) : QProb :=
  ⟨code.grid.cells.length*B.den,code.oddsMixtureDenominator B,code.oddsMixtureDenominator_pos B⟩

def oddsMixtureRejection (B : QProb) : QProb :=
  ⟨B.num,code.oddsMixtureDenominator B,code.oddsMixtureDenominator_pos B⟩

/-- The corrected odds protocol gives the uniform law at rate
`N/(N+B)`. The rejected count of the original product becomes
`B/(N+B)` after the deterministic corrections. -/
theorem oddsProduct_rate_rejection (listed : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one) :
    let W := code.oddsProduct center odds listed
    let B := oddsEventSum center odds (complement code.accept)
    QProb.Equiv (W.proposal.probVal code.accept) (code.oddsMixtureRate B) ∧
      QProb.Equiv (W.proposal.probVal (complement code.accept)) (code.oddsMixtureRejection B) := by
  let bias := biases center odds
  let unit := biases_bounded center odds
  let W := code.oddsProduct center odds listed
  let R := W.component center
  let B := oddsEventSum center odds (complement code.accept)
  let pos := productCount bias unit center
  let rej := code.productRejected bias unit
  let den := correctedDen code center bias unit
  let N := code.grid.cells.length
  have mode : R = productProposal bias unit := code.correctedProduct_component center bias unit listed
  have largest := fun word (_ : word ∈ code.grid.cells) => code.oddsProduct_count_maximal center odds listed small word
  have raw := code.oddsProduct_event_likelihood center odds listed small (complement code.accept)
  change QProb.Equiv (R.probVal (complement code.accept)) (QProb.mul (R.probVal (singletonEvent center)) B) at raw
  rw [mode] at raw
  change rej * ((productProposal bias unit).den * B.den) =
    (pos * B.num) * (productProposal bias unit).den at raw
  have count : rej * B.den = pos * B.num := by
    apply Nat.eq_of_mul_eq_mul_right (productProposal bias unit).den_pos
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using raw
  have corrected : den = N*pos+rej := code.correctedDen_closed center bias unit largest
  have rate := code.correctedProduct_rate center bias unit listed largest
  have rest := code.correctedProduct_rejection center bias unit listed largest
  refine ⟨QProb.equiv_trans rate ?_, QProb.equiv_trans rest ?_⟩
  · change (N*pos)*(N*B.den+B.num) = (N*B.den)*den
    rw [corrected]
    simp only [Nat.mul_add, Nat.add_mul]
    have right : (N*B.den)*rej = (N*pos)*B.num := by
      rw [Nat.mul_assoc, Nat.mul_comm B.den rej, count, ← Nat.mul_assoc]
    rw [right]
    congr 1
    ac_rfl
  · change rej*(N*B.den+B.num) = B.num*den
    rw [corrected]
    simp only [Nat.mul_add, Nat.add_mul]
    have left : rej*(N*B.den) = B.num*(N*pos) := by
      rw [← Nat.mul_assoc, Nat.mul_comm rej N, Nat.mul_assoc, count]
      ac_rfl
    rw [left, Nat.mul_comm rej B.num]

/-- Every checked odds parameter produces an actual rational feasible
protocol at its computed acceptance. -/
theorem oddsProduct_feasible (listed : center ∈ code.grid.cells) (small : ∀ i, QProb.LT (odds i) QProb.one) :
    code.Feasible (code.oddsProduct center odds listed)
      (code.oddsMixtureRate (oddsEventSum center odds (complement code.accept))) := by
  let bias := biases center odds
  let unit := biases_bounded center odds
  let B := oddsEventSum center odds (complement code.accept)
  let W := code.oddsProduct center odds listed
  have largest := fun word (_ : word ∈ code.grid.cells) => code.oddsProduct_count_maximal center odds listed small word
  have proper := code.correctedProduct_feasible center bias unit listed largest
    (code.oddsProduct_center_positive center odds listed small)
  have rate := (code.oddsProduct_rate_rejection center odds listed small).1
  exact ⟨proper.supported, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm rate) (QProb.le_refl _), proper.uniform⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
