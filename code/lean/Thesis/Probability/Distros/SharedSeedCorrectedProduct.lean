import Thesis.Probability.Distros.SharedSeedTransferLedger
import Thesis.Probability.FiniteRecordCatalogue
import Thesis.Probability.FiniteLinearResponse

/-!
# Exact uniformity from a corrected product component

Start with any rational product proposal whose chosen accepted cell is
at least as heavy as every other accepted cell. Use it at the favoured
seed label. Add deterministic components at other accepted cells with
exactly their deficits from the chosen cell. The correction weights
are nonnegative integers in the proposal record's original denominator.
After normalization every accepted cell has the same mass, including
the ones that receive no correction. This construction will be used
with a product whose odds are supported on a clique.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance correctedProductWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (favoured : Word n)
  (bias : Fin n → QProb) (bounded : ∀ i, QProb.LE (bias i) QProb.one)

def productProposal : FiniteProbRecord (Word n) :=
  FiniteProduct.record n (fun _ => Bool) (fun i => QProb.bernoulliRecord (bias i) (bounded i))

def productCount (word : Word n) : Nat :=
  eventMass (productProposal bias bounded).atoms (singletonEvent word)

private def patch (word : Word n) : Nat :=
  productCount bias bounded favoured - productCount bias bounded word

private def correctedAtoms : List (Word n × Nat) :=
  (favoured, (productProposal bias bounded).den) ::
    FiniteRecordCatalogue.weightedAtoms code.grid.cells (patch favoured bias bounded)

def correctedDen : Nat := totalMass (correctedAtoms code favoured bias bounded)

private theorem correctedDen_pos : 0 < correctedDen code favoured bias bounded :=
  Nat.lt_of_lt_of_le (productProposal bias bounded).den_pos (Nat.le_add_right _ _)

private def correctedSeed : Distro (Word n) := ⟨{
  atoms := correctedAtoms code favoured bias bounded
  den := correctedDen code favoured bias bounded
  den_pos := correctedDen_pos code favoured bias bounded
  total_mass := rfl
}⟩

private theorem correctedSeed_support (listed : favoured ∈ code.grid.cells) :
    (correctedSeed code favoured bias bounded).AlmostSurely (fun z => z ∈ code.grid.cells) := by
  intro atom found _
  rcases List.mem_cons.mp found with rfl | inPatches
  · exact listed
  · obtain ⟨z, inside, rfl⟩ := List.mem_map.mp inPatches
    exact inside

/-- Select the given product at a favoured seed, and copy every other
seed word deterministically. All labels, including zero-weight ones,
receive well-defined local Bernoulli instructions. -/
def correctedProduct (listed : favoured ∈ code.grid.cells) : Protocol (Word n) n where
  seed := correctedSeed code favoured bias bounded
  grid := code.grid
  support := correctedSeed_support code favoured bias bounded listed
  chance := fun z i => if z = favoured then bias i else if z i then QProb.one else QProb.zero
  bounded := by
    intro z i
    by_cases same : z = favoured
    · simp [same, bounded]
    · cases z i <;> simp only [if_neg same, Bool.false_eq_true, if_false, if_true]
      · exact QProb.zero_le _
      · exact QProb.le_refl _

/-- The preferred label uses exactly the declared independent product. -/
theorem correctedProduct_component (listed : favoured ∈ code.grid.cells) :
    (correctedProduct code favoured bias bounded listed).component favoured = productProposal bias bounded := by
  unfold Protocol.component productProposal
  apply congrArg (FiniteProduct.record n (fun _ => Bool))
  funext i
  have selected : (correctedProduct code favoured bias bounded listed).chance favoured i = bias i := by
    simp [correctedProduct]
  simp only [selected]

/-- At every other label the component copies the label with certainty. -/
theorem correctedProduct_copy_event (listed : favoured ∈ code.grid.cells)
    (z : Word n) (unlike : z ≠ favoured) (event : Event (Word n)) :
    QProb.Equiv (((correctedProduct code favoured bias bounded listed).component z).probVal
        event) (if event z then QProb.one else QProb.zero) := by
  let model := correctedProduct code favoured bias bounded listed
  let deterministic := Protocol.deterministic model.seed model.grid model.support id
  have identical : model.component z = deterministic.component z := by
    unfold Protocol.component
    apply congrArg (FiniteProduct.record n (fun _ => Bool))
    funext i
    have same : model.chance z i = deterministic.chance z i := by simp [model, deterministic, correctedProduct, unlike, Protocol.deterministic]
    simp only [same]
  rw [show (correctedProduct code favoured bias bounded listed).component z = deterministic.component z from identical]
  exact Protocol.deterministic_component model.seed model.grid model.support id z event

private theorem correctedComponent_other (listed : favoured ∈ code.grid.cells)
    (z : Word n) (unlike : z ≠ favoured) (word : Word n) :
    QProb.Equiv (((correctedProduct code favoured bias bounded listed).component z).probVal
        (singletonEvent word)) (if z = word then QProb.one else QProb.zero) := by
  simpa only [singletonEvent, decide_eq_true_eq] using
    correctedProduct_copy_event code favoured bias bounded listed z unlike (singletonEvent word)

/-- PMF of the corrected seed. Declared seed labels include the
favoured label occurrence and its zero correction occurrence. -/
theorem correctedProduct_seed_pmf (listed : favoured ∈ code.grid.cells)
    (word : Word n) (member : word ∈ code.grid.cells) :
    (correctedProduct code favoured bias bounded listed).seed.pmf word =
      ⟨(if word = favoured then (productProposal bias bounded).den else 0) +
        patch favoured bias bounded word, correctedDen code favoured bias bounded,
        correctedDen_pos code favoured bias bounded⟩ := by
  have raw := FiniteRecordCatalogue.eventMass_weightedAtoms_singleton code.grid.cells
    code.grid.distinct (patch favoured bias bounded) word
  rw [if_pos member] at raw
  unfold correctedProduct correctedSeed correctedAtoms Distro.pmf
  change (⟨eventMass ((favoured, (productProposal bias bounded).den) ::
    FiniteRecordCatalogue.weightedAtoms code.grid.cells (patch favoured bias bounded))
    (singletonEvent word), _, _⟩ : QProb) = _
  rw [eventMass, raw]
  by_cases same : word = favoured
  · subst word
    simp only [singletonEvent, decide_true, if_true]
  · simp only [singletonEvent, decide_eq_false (Ne.symm same), Bool.false_eq_true, if_false, if_neg same, Nat.zero_add]

private theorem sum_one_cell (value : Word n) (listed : value ∈ code.grid.cells) (q : QProb) :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (fun x => if x = value then q else QProb.zero))) q := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum, List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr code.grid.cells _
    (fun x => if x = value then q.toSignedRatio else SignedRatio.zero) (fun x => ?_))
    (SignedRatio.listSum_list_select code.grid.cells value (fun _ => q.toSignedRatio) code.grid.distinct listed)
  by_cases same : x = value
  · simp only [Function.comp_apply, if_pos same]; exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply, if_neg same, QProb.toSignedRatio_zero]; exact SignedRatio.equiv_refl _

/-- Each accepted word's mass is its raw mass in the favoured
proposal plus exactly the correction at its own deterministic label,
on the joint normalization scale. -/
theorem correctedProduct_accepted_cell (listed : favoured ∈ code.grid.cells)
    (largest : ∀ word ∈ code.grid.cells, productCount bias bounded word ≤ productCount bias bounded favoured)
    (word : Word n) (member : word ∈ code.grid.cells) :
    QProb.Equiv ((correctedProduct code favoured bias bounded listed).proposal.probVal (singletonEvent word))
      ⟨productCount bias bounded favoured, correctedDen code favoured bias bounded,
        correctedDen_pos code favoured bias bounded⟩ := by
  let model := correctedProduct code favoured bias bounded listed
  let den := correctedDen code favoured bias bounded
  let denPos := correctedDen_pos code favoured bias bounded
  let R := productProposal bias bounded
  let raw := productCount bias bounded word
  let dif := patch favoured bias bounded word
  let rawProb : QProb := ⟨raw,den,denPos⟩
  let difProb : QProb := ⟨dif,den,denPos⟩
  let fromProduct := fun z => if z = favoured then rawProb else QProb.zero
  let fromPatch := fun z => if z = word then difProb else QProb.zero
  have point (z : Word n) (included : z ∈ code.grid.cells) :
      QProb.Equiv (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent word)))
        (QProb.add (fromProduct z) (fromPatch z)) := by
    have weight : model.seed.pmf z = _ := correctedProduct_seed_pmf code favoured bias bounded listed z included
    rw [weight]
    by_cases active : z = favoured
    · subst z
      have correction : QProb.Equiv (fromPatch favoured) QProb.zero := by
        by_cases same : favoured = word
        · subst word
          simp [fromPatch, difProb, dif, patch, QProb.zero, QProb.Equiv]
        · simpa only [fromPatch, if_neg same] using QProb.equiv_refl QProb.zero
      rw [show model.component favoured = R from correctedProduct_component code favoured bias bounded listed]
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) correction)
        (QProb.add_zero _)))
      simp only [if_true, patch, Nat.sub_self, Nat.add_zero, fromProduct]
      change (R.den*raw)*den = raw*(den*R.den)
      ac_rfl
    · refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
        (correctedComponent_other code favoured bias bounded listed z active word)) ?_
      have zeroLeft : fromProduct z = QProb.zero := if_neg active
      rw [zeroLeft]
      refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
      by_cases copied : z = word
      · subst z
        simp only [fromPatch, if_neg active, if_true, Nat.zero_add]
        exact QProb.mul_one _
      · simp only [fromPatch, if_neg copied, QProb.Equiv, QProb.mul, QProb.zero, Nat.mul_zero, Nat.zero_mul]
  have sum := QProb.equiv_trans (model.proposal_event (singletonEvent word))
    (qprob_listSum_map_congr_on_mem code.grid.cells _ _ point)
  have both := QProb.equiv_trans (QProb.listSum_map_add code.grid.cells fromProduct fromPatch)
    (QProb.add_congr (code.sum_one_cell favoured listed rawProb) (code.sum_one_cell word member difProb))
  have finished : raw + dif = productCount bias bounded favoured :=
    (Nat.add_comm raw dif).trans (Nat.sub_add_cancel (largest word member))
  exact QProb.equiv_trans sum (QProb.equiv_trans both (by
    change (raw*den + dif*den)*den = productCount bias bounded favoured * (den*den)
    rw [← Nat.add_mul, finished, Nat.mul_assoc]))

private theorem accepted_product_count :
    eventMass (productProposal bias bounded).atoms code.accept =
      (code.grid.cells.map (productCount bias bounded)).sum := by
  let R := productProposal bias bounded
  have sliced := R.probVal_membership_equiv_listSum code.grid.cells code.grid.distinct
  have recorded := QProb.listSum_mk_same_den R.den R.den_pos (code.grid.cells.map (productCount bias bounded))
  rw [List.map_map] at recorded
  have raw : QProb.Equiv (R.probVal code.accept)
      ⟨(code.grid.cells.map (productCount bias bounded)).sum, R.den, R.den_pos⟩ :=
    QProb.equiv_trans sliced recorded
  exact Nat.eq_of_mul_eq_mul_right R.den_pos raw

/-- Raw rejected count of the original product, before adding any
deterministic components. -/
def productRejected : Nat :=
  eventMass (productProposal bias bounded).atoms (complement code.accept)

/-- The corrected denominator is the uniform accepted count plus
the existing rejected product count. The correction never adds
new rejection. -/
theorem correctedDen_closed
    (largest : ∀ word ∈ code.grid.cells, productCount bias bounded word ≤ productCount bias bounded favoured) :
    correctedDen code favoured bias bounded =
      code.grid.cells.length * productCount bias bounded favoured + code.productRejected bias bounded := by
  let R := productProposal bias bounded
  let cap := productCount bias bounded favoured
  let mass := productCount bias bounded
  let fill := patch favoured bias bounded
  have tally (cells : List (Word n)) (boundedCells : ∀ word ∈ cells, mass word ≤ cap) :
      (cells.map fill).sum + (cells.map mass).sum = cells.length * cap := by
    induction cells with
    | nil => simp
    | cons word rest ih =>
      have first : fill word + mass word = cap := Nat.sub_add_cancel (boundedCells word (.head _))
      have later := ih (fun word found => boundedCells word (.tail _ found))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have fills := tally code.grid.cells largest
  have split := eventMass_add_complement R.atoms code.accept
  rw [R.total_mass, code.accepted_product_count] at split
  change R.den + totalMass (FiniteRecordCatalogue.weightedAtoms code.grid.cells fill) = _
  rw [FiniteRecordCatalogue.totalMass_weightedAtoms]
  change R.den + (code.grid.cells.map fill).sum =
    code.grid.cells.length * cap + code.productRejected bias bounded
  change (code.grid.cells.map mass).sum + code.productRejected bias bounded = R.den at split
  omega

/-- The corrected protocol's exact unconditional acceptance rate. -/
def correctedRate : QProb :=
  ⟨code.grid.cells.length * productCount bias bounded favoured,
    correctedDen code favoured bias bounded, correctedDen_pos code favoured bias bounded⟩

theorem correctedProduct_rate (listed : favoured ∈ code.grid.cells)
    (largest : ∀ word ∈ code.grid.cells, productCount bias bounded word ≤ productCount bias bounded favoured) :
    QProb.Equiv ((correctedProduct code favoured bias bounded listed).proposal.probVal code.accept)
      (code.correctedRate favoured bias bounded) := by
  let W := (correctedProduct code favoured bias bounded listed).proposal
  let m := productCount bias bounded favoured
  let den := correctedDen code favoured bias bounded
  let positive := correctedDen_pos code favoured bias bounded
  have masses := W.probVal_membership_equiv_listSum code.grid.cells code.grid.distinct
  have same := qprob_listSum_map_congr_on_mem code.grid.cells
    (fun word => W.probVal (singletonEvent word)) (fun _ => (⟨m,den,positive⟩ : QProb))
    (correctedProduct_accepted_cell code favoured bias bounded listed largest)
  have counts := QProb.listSum_mk_same_den den positive (code.grid.cells.map (fun _ => m))
  rw [List.map_map, List.map_const', List.sum_replicate_nat] at counts
  exact QProb.equiv_trans masses (QProb.equiv_trans same counts)

/-- The rejection probability retains the original product's rejected
count, measured on the exact corrected mixture scale. -/
theorem correctedProduct_rejection (listed : favoured ∈ code.grid.cells)
    (largest : ∀ word ∈ code.grid.cells, productCount bias bounded word ≤ productCount bias bounded favoured) :
    QProb.Equiv ((correctedProduct code favoured bias bounded listed).proposal.probVal (complement code.accept))
      ⟨code.productRejected bias bounded, correctedDen code favoured bias bounded,
        correctedDen_pos code favoured bias bounded⟩ := by
  let R := (correctedProduct code favoured bias bounded listed).proposal
  let den := correctedDen code favoured bias bounded
  have norm := code.correctedDen_closed favoured bias bounded largest
  have split := eventMass_add_complement R.atoms code.accept
  rw [R.total_mass] at split
  have scaled := congrArg (· * den) split
  have equal := code.correctedProduct_rate favoured bias bounded listed largest
  change eventMass R.atoms code.accept * den = (code.grid.cells.length * productCount bias bounded favoured)*R.den at equal
  change (eventMass R.atoms code.accept + eventMass R.atoms (complement code.accept)) * den = R.den*den at scaled
  have denominator : R.den*den = (code.grid.cells.length * productCount bias bounded favoured)*R.den +
      code.productRejected bias bounded * R.den := by
    rw [show den = _ from norm, Nat.mul_add, Nat.mul_comm R.den (code.grid.cells.length * productCount bias bounded favoured),
      Nat.mul_comm R.den (code.productRejected bias bounded)]
  rw [Nat.add_mul, equal, denominator] at scaled
  exact Nat.add_left_cancel scaled

/-- Whenever the designated product cell is positive, the rational
corrected proposal has supported acceptance and its conditioned
law is exactly uniform. Its rejection rate need not be prescribed
in advance. -/
theorem correctedProduct_feasible (listed : favoured ∈ code.grid.cells)
    (largest : ∀ word ∈ code.grid.cells, productCount bias bounded word ≤ productCount bias bounded favoured)
    (positive : 0 < productCount bias bounded favoured) :
    code.Feasible (correctedProduct code favoured bias bounded listed) (code.correctedRate favoured bias bounded) := by
  let witness := correctedProduct code favoured bias bounded listed
  have rate := code.correctedProduct_rate favoured bias bounded listed largest
  have supported : witness.proposal.EventPositive code.accept :=
    (QProb.equiv_num_pos_iff rate).mpr (Nat.mul_pos code.positive positive)
  refine ⟨supported, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm rate) (QProb.le_refl _),
    (code.conditionOn_uniform witness supported).mp ?_⟩
  intro word member
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
    (code.correctedProduct_accepted_cell favoured bias bounded listed largest word member)) ?_
  exact QProb.equiv_trans (by simp only [correctedRate, QProb.Equiv, QProb.mul, QProb.ofNat, Nat.one_mul])
    (QProb.equiv_symm rate)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
