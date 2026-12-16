import Thesis.Probability.Distros.SharedSeedLagrangianGrid
import Thesis.Probability.Distros.SharedSeedOddsProduct

/-!
# Local transfer odds at higher distance

An independent component contributes to a target by multiplying the odds
on the coordinates it must flip. Compared with the probability of its
center, the leading transfers to distinct accepted words are homogeneous
of degree equal to the code's minimum distance.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProduct

local instance transferWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Product of supplied odds on exactly the coordinates in a support. -/
def oddsOn (odds : Fin n → QProb) : List (Fin n) → QProb
  | [] => QProb.one
  | i::rest => QProb.mul (odds i) (oddsOn odds rest)

private theorem oddsOn_append (odds : Fin n → QProb) (first last : List (Fin n)) :
    QProb.Equiv (oddsOn odds (first++last)) (QProb.mul (oddsOn odds first) (oddsOn odds last)) := by
  induction first with
  | nil => exact QProb.equiv_symm (QProb.one_mul _)
  | cons i rest ih =>
    exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih)
      (QProb.equiv_symm (QProb.mul_assoc _ _ _))

private theorem oddsOn_map (odds : Fin n → QProb) (f : Fin m → Fin n) (indices : List (Fin m)) :
    QProb.Equiv (oddsOn odds (indices.map f)) (oddsOn (fun i => odds (f i)) indices) := by
  induction indices with
  | nil => exact QProb.equiv_refl _
  | cons i rest ih => exact QProb.mul_congr (QProb.equiv_refl _) ih

private theorem oddsOn_filtered (n : Nat) (flips : Fin n → Bool) (odds : Fin n → QProb) :
    QProb.Equiv (oddsOn odds ((List.finRange n).filter flips))
      (qProduct n (fun i => if flips i then odds i else QProb.one)) := by
  induction n with
  | zero => exact QProb.equiv_refl _
  | succ n ih =>
    have previous := ih (fun i => flips i.castSucc) (fun i => odds i.castSucc)
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    refine QProb.equiv_trans (oddsOn_append _ _ _) ?_
    have first := QProb.equiv_trans (oddsOn_map odds Fin.castSucc _) previous
    rw [qProduct]
    cases active : flips (Fin.last n)
    · simp only [List.filter_cons,active,List.filter_nil,Bool.false_eq_true,if_false]
      exact QProb.equiv_trans (QProb.mul_congr first (QProb.equiv_refl _)) (QProb.mul_comm _ _)
    · simp only [List.filter_cons,active,List.filter_nil,if_true]
      exact QProb.equiv_trans (QProb.mul_congr first (QProb.mul_one _)) (QProb.mul_comm _ _)

/-- The odds product used by the existing independent-product likelihood
reduces to a product over the actual Hamming support. Equal bits
contribute unit factors, including at a deterministic coordinate. -/
theorem oddsMonomial_support (center word : Word n) (odds : Fin n → QProb) :
    QProb.Equiv (Code.oddsMonomial center odds word) (oddsOn odds (differences center word)) := by
  refine QProb.equiv_symm (QProb.equiv_trans (oddsOn_filtered n (fun i => center i != word i) odds) ?_)
  apply qProduct_congr
  intro i
  cases a : center i <;> cases b : word i <;> exact QProb.equiv_refl _

/-- Rational powers in the expression for a homogeneous term. -/
def oddsPower (scale : QProb) : Nat → QProb
  | 0 => QProb.one
  | k+1 => QProb.mul scale (oddsPower scale k)

private theorem scale_support (weights : Weights n) (scale : QProb) (indices : List (Fin n)) :
    QProb.Equiv (oddsOn (fun i => QProb.mul scale (weights.prob i)) indices)
      (QProb.mul (oddsPower scale indices.length) (monomial weights indices)) := by
  induction indices with
  | nil => exact QProb.equiv_symm (QProb.one_mul _)
  | cons i rest ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,monomial,QProb.Equiv,QProb.mul]
    ac_rfl

/-- For normalized weights and a common odds scale, the entire degree
`d` part is the local Lagrangian objective times the scale to degree
`d`. This compares accepted destinations relative to the center of the
component; global seed-entropy optimization also needs to account for
the allocation of rejected mass among components. -/
theorem exact_degree (code : Code n) (center : Word n) (d : Nat) (weights : Weights n) (scale : QProb) :
    QProb.Equiv
      (QProb.listSum ((hyperedges code center d).map (oddsOn (fun i => QProb.mul scale (weights.prob i)))))
      (QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)) := by
  let edges := hyperedges code center d
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem edges _ (fun indices => QProb.mul (oddsPower scale d) (monomial weights indices)) (fun indices listed => ?_)) ?_
  · have term := scale_support weights scale indices
    rwa [hyperedge_size listed] at term
  · have factored := QProb.mul_listSum (oddsPower scale d) (edges.map (monomial weights))
    rw [List.map_map] at factored
    exact QProb.equiv_symm factored

private theorem oddsOn_le_one (odds : Fin n → QProb) (bounded : ∀ i, QProb.LE (odds i) QProb.one)
    (indices : List (Fin n)) : QProb.LE (oddsOn odds indices) QProb.one := by
  induction indices with
  | nil => exact QProb.le_refl _
  | cons i rest ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul (bounded i) ih)

/-- If every individual odds is bounded by the common scale in `[0,1]`,
a transfer on at least `degree` coordinates contributes at most that
scale to the power `degree`. Additional flips can only lower this bound. -/
theorem oddsOn_le_power (odds : Fin n → QProb) (scale : QProb) (unit : QProb.LE scale QProb.one)
    (bounded : ∀ i, QProb.LE (odds i) scale) (degree : Nat) (indices : List (Fin n))
    (large : degree ≤ indices.length) : QProb.LE (oddsOn odds indices) (oddsPower scale degree) := by
  induction degree generalizing indices with
  | zero => exact oddsOn_le_one odds (fun i => QProb.le_trans (bounded i) unit) indices
  | succ degree ih =>
    cases indices with
    | nil => exact False.elim (Nat.not_succ_le_zero _ large)
    | cons i rest => exact QProb.mul_le_mul (bounded i) (ih rest (Nat.le_of_succ_le_succ large))

/-- The higher-degree tail has a uniform explicit error. The bound also
works at scale zero and for codes with no words at the given distance. -/
theorem higher_degree_bound (code : Code n) (center : Word n) (d : Nat)
    (odds : Fin n → QProb) (scale : QProb) (unit : QProb.LE scale QProb.one)
    (bounded : ∀ i, QProb.LE (odds i) scale) :
    let farther := code.grid.cells.filter (fun word => decide (d < distance center word))
    QProb.LE (QProb.listSum (farther.map (Code.oddsMonomial center odds)))
      (QProb.scale farther.length (oddsPower scale (d+1))) := by
  let farther := code.grid.cells.filter (fun word => decide (d < distance center word))
  let term := oddsPower scale (d+1)
  have every (word : Word n) (listed : word ∈ farther) :
      QProb.LE (Code.oddsMonomial center odds word) term := by
    exact QProb.le_congr (QProb.equiv_symm (oddsMonomial_support center word odds)) (QProb.equiv_refl _)
      (oddsOn_le_power odds scale unit bounded (d+1) _ (of_decide_eq_true (List.mem_filter.mp listed).2))
  have tally (cells : List (Word n)) :
      QProb.Equiv (QProb.listSum (cells.map (fun _ => term))) (QProb.scale cells.length term) := by
    induction cells with
    | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.zero,QProb.scale,QProb.listSum,Nat.zero_mul]
    | cons word rest ih =>
      simp only [List.map_cons,List.length_cons,QProb.listSum]
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) (by
        simp only [QProb.Equiv,QProb.add,QProb.scale,Nat.add_mul,Nat.one_mul]
        ac_rfl)
  exact QProb.le_congr (QProb.equiv_refl _) (tally farther) (QProb.listSum_map_mono farther _ _ every)

/-- The selected destinations exclude the center and include every other
accepted word. The same event is used in the actual proposal record. -/
def transferEvent (code : Code n) (center : Word n) : Event (Word n) :=
  fun word => code.accept word && decide (word ≠ center)

private theorem transfer_partition (code : Code n) (center : Word n) (d : Nat)
    (centerIn : center ∈ code.grid.cells) (positive : 0 < d)
    (separated : SeparatedAt code d) :
    let sameDegree := code.grid.cells.filter (fun word => decide (distance center word = d))
    let far := code.grid.cells.filter (fun word => decide (d < distance center word))
    (sameDegree ++ far).Perm ((ExchangeableCountEntropy.binaryGrid n).cells.filter (transferEvent code center)) := by
  let reached := code.grid.cells.filter (fun word => decide (word ≠ center))
  let sameDegree := code.grid.cells.filter (fun word => decide (distance center word = d))
  let far := code.grid.cells.filter (fun word => decide (d < distance center word))
  let targets := (ExchangeableCountEntropy.binaryGrid n).cells.filter (transferEvent code center)
  have zero : distance center center = 0 := by
    unfold distance differences
    have empty (coordinates : List (Fin n)) :
        (coordinates.filter (fun i => center i != center i)) = [] := by
      induction coordinates with
      | nil => rfl
      | cons i rest ih =>
        rw [List.filter_cons]
        change (if (center i != center i) then
          i :: rest.filter (fun j => center j != center j)
          else rest.filter (fun j => center j != center j)) = []
        rw [bne_self_eq_false]
        exact ih
    rw [empty (List.finRange n)]
    rfl
  have keep : sameDegree = reached.filter (fun word => decide (distance center word = d)) := by
    unfold sameDegree reached
    rw [List.filter_filter]
    apply List.filter_congr
    intro word _
    by_cases same : word = center
    · subst word
      simp only [zero,decide_eq_false (Nat.ne_of_lt positive),ne_eq,not_true_eq_false,decide_false,Bool.and_false]
    · simp only [decide_eq_true same,Bool.and_true]
  have drop : far = reached.filter (fun word => !decide (distance center word = d)) := by
    unfold far reached
    rw [List.filter_filter]
    apply List.filter_congr
    intro word inside
    by_cases same : word = center
    · subst word
      simp only [zero,Nat.not_lt_zero,decide_false,ne_eq,not_true_eq_false,Bool.and_false]
    · have minimum := separated center centerIn word inside (Ne.symm same)
      rcases Nat.lt_or_eq_of_le minimum with above | equal
      · simp only [decide_eq_true same,decide_eq_true above,decide_eq_false (Nat.ne_of_gt above),Bool.not_false,Bool.and_true]
      · simp only [← equal,Nat.lt_irrefl,decide_false,decide_true,Bool.not_true,Bool.false_and]
  have perm : reached.Perm targets := by
    apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ (List.Pairwise.filter _ code.grid.distinct)
      (List.Pairwise.filter _ (ExchangeableCountEntropy.binaryGrid n).distinct)
    intro word
    simp only [List.mem_filter,transferEvent,Bool.and_eq_true,decide_eq_true_eq,
      ExchangeableCountEntropy.binaryGrid_complete,true_and,code.accepts_iff]
  exact ((keep ▸ drop ▸ List.filter_append_perm (fun word => decide (distance center word = d)) reached)).trans perm

/-- The measured transfer into other accepted cells consists of the
homogeneous degree-`d` term and a nonnegative higher-degree remainder.
A likelihood identity supplies the underlying product law. This common
step works both for constructed witnesses and for actual modal components. -/
private theorem transfer_bounds_of_likelihood (code : Code n) (center : Word n) (d : Nat)
    (centerIn : center ∈ code.grid.cells) (positive : 0 < d) (separated : SeparatedAt code d)
    (weights : Weights n) (scale : QProb) (small : QProb.LE scale QProb.one)
    (record : FiniteProbRecord (Word n)) (physicalOdds : Fin n → QProb)
    (oddsSame : ∀ i, QProb.Equiv (physicalOdds i) (QProb.mul scale (weights.prob i)))
    (likelihood : QProb.Equiv (record.probVal (transferEvent code center))
      (QProb.mul (record.probVal (FiniteProbRecord.singletonEvent center))
        (Code.oddsEventSum center physicalOdds (transferEvent code center)))) :
    let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
    let leading := QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)
    let farCount := (code.grid.cells.filter (fun word => decide (d < distance center word))).length
    QProb.LE (QProb.mul peakMass leading) (record.probVal (transferEvent code center)) ∧
      QProb.LE (record.probVal (transferEvent code center))
        (QProb.mul peakMass (QProb.add leading (QProb.scale farCount (oddsPower scale (d+1))))) := by
  let odds := fun i => QProb.mul scale (weights.prob i)
  let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
  let leading := QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)
  let equalDegree := code.grid.cells.filter (fun word => decide (distance center word = d))
  let far := code.grid.cells.filter (fun word => decide (d < distance center word))
  let mon := Code.oddsMonomial center odds
  let tail := QProb.listSum (far.map mon)
  have bounded (i : Fin n) : QProb.LE (odds i) scale :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) (weights.bounded i))
  have monomialSame (word : Word n) :
      QProb.Equiv (Code.oddsMonomial center physicalOdds word) (mon word) := by
    apply qProduct_congr
    intro i
    by_cases same : word i = center i
    · rw [if_pos same,if_pos same]
      exact QProb.equiv_refl _
    · simpa only [if_neg same] using oddsSame i
  have degree : QProb.Equiv (QProb.listSum (equalDegree.map mon)) leading := by
    refine QProb.equiv_trans (QProb.listSum_map_congr equalDegree _ _
      (fun word => oddsMonomial_support center word odds)) ?_
    have exactPart := exact_degree code center d weights scale
    simpa only [hyperedges,List.map_map,Function.comp_def] using exactPart
  have sum := QProb.listSum_perm ((transfer_partition code center d centerIn positive separated).map mon)
  rw [List.map_append] at sum
  have split := QProb.equiv_trans (QProb.equiv_symm sum) (QProb.equiv_trans (QProb.listSum_append _ _)
    (QProb.add_congr degree (QProb.equiv_refl tail)))
  have exactEvent := QProb.equiv_trans likelihood (QProb.mul_congr (QProb.equiv_refl peakMass)
    (QProb.equiv_trans (QProb.listSum_map_congr _ _ _ (fun word => monomialSame word)) split))
  have base := QProb.le_congr (QProb.add_zero _) (QProb.equiv_refl _) (QProb.add_le_add (QProb.le_refl leading) (QProb.zero_le tail))
  have cap := higher_degree_bound code center d odds scale small bounded
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm exactEvent)
      (QProb.mul_le_mul (QProb.le_refl peakMass) base),
    QProb.le_congr (QProb.equiv_symm exactEvent) (QProb.equiv_refl _)
      (QProb.mul_le_mul (QProb.le_refl peakMass) (QProb.add_le_add (QProb.le_refl leading) cap))⟩

/-- The chosen corrected protocol realizes the local degree-`d` term
up to a uniform degree-`d+1` error, measured before conditioning. -/
theorem transfer_event_bounds (code : Code n) (center : Word n) (d : Nat)
    (centerIn : center ∈ code.grid.cells) (positive : 0 < d) (separated : SeparatedAt code d)
    (weights : Weights n) (scale : QProb) (small : QProb.LT scale QProb.one) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let record := (code.oddsProduct center odds centerIn).component center
    let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
    let leading := QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)
    let farCount := (code.grid.cells.filter (fun word => decide (d < distance center word))).length
    QProb.LE (QProb.mul peakMass leading) (record.probVal (transferEvent code center)) ∧
      QProb.LE (record.probVal (transferEvent code center))
        (QProb.mul peakMass (QProb.add leading (QProb.scale farCount (oddsPower scale (d+1))))) := by
  let odds := fun i => QProb.mul scale (weights.prob i)
  have unit := Nat.le_of_lt small
  refine transfer_bounds_of_likelihood code center d centerIn positive separated weights scale unit
    _ odds (fun _ => QProb.equiv_refl _) ?_
  apply code.oddsProduct_event_likelihood center odds centerIn
  intro i
  have coordinate : weights.num i ≤ weights.den := by
    simpa only [Weights.prob,QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using weights.bounded i
  have scaleBelow : scale.num < scale.den := by
    simpa only [QProb.LT,QProb.one,Nat.mul_one,Nat.one_mul] using small
  change scale.num * weights.num i * 1 < 1 * (scale.den * weights.den)
  simp only [Nat.mul_one,Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left scale.num coordinate)
    (Nat.mul_lt_mul_of_pos_right scaleBelow weights.positive)

/-- Any actual live component whose modal word is accepted has the same
degree-`d` transfer and tail bounds. Repeated seed tickets and zero
coordinate odds are admissible. The scale and weights describe the
actual component rather than parameters of a substitute sampler. -/
theorem modal_transfer_event_bounds {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (code : Code n) (d : Nat) (centerIn : model.modalWord z ∈ code.grid.cells)
    (positive : 0 < d) (separated : SeparatedAt code d)
    (weights : Weights n) (scale : QProb) (small : QProb.LE scale QProb.one)
    (normalization : ∀ i, QProb.Equiv (model.flipOdds z i) (QProb.mul scale (weights.prob i))) :
    let center := model.modalWord z
    let record := model.component z
    let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
    let leading := QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)
    let farCount := (code.grid.cells.filter (fun word => decide (d < distance center word))).length
    QProb.LE (QProb.mul peakMass leading) (record.probVal (transferEvent code center)) ∧
      QProb.LE (record.probVal (transferEvent code center))
        (QProb.mul peakMass (QProb.add leading (QProb.scale farCount (oddsPower scale (d+1))))) := by
  let center := model.modalWord z
  let record := model.component z
  let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
  let event := transferEvent code center
  let grid := ExchangeableCountEntropy.binaryGrid n
  let words := grid.cells.filter event
  refine transfer_bounds_of_likelihood code center d centerIn positive separated weights scale small
    record (model.flipOdds z) normalization ?_
  have eventSum := record.probVal_equiv_listSum_singletons grid.cells grid.distinct
    (ExchangeableCountEntropy.binaryGrid_complete n) event
  have entries := QProb.listSum_map_congr words _ _ (model.mode_likelihood z)
  have factor := QProb.mul_listSum peakMass (words.map (Code.oddsMonomial center (model.flipOdds z)))
  rw [List.map_map] at factor
  exact QProb.equiv_trans eventSum (QProb.equiv_trans entries (QProb.equiv_symm factor))

/-- Substitute the actual normalized odds in the modal transfer estimate.
A positive total is the only support condition required for normalization.
A coordinate with zero odds continues to contribute a zero factor. -/
theorem modal_transfer_of_actual_odds {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (code : Code n) (d : Nat) (centerIn : model.modalWord z ∈ code.grid.cells)
    (positive : 0 < d) (separated : SeparatedAt code d)
    (nonzero : 0 < (oddsTotal (model.flipOdds z)).num)
    (small : QProb.LE (oddsTotal (model.flipOdds z)) QProb.one) :
    let center := model.modalWord z
    let record := model.component z
    let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
    let scale := oddsTotal (model.flipOdds z)
    let weights := normalizeOdds (model.flipOdds z) nonzero
    let leading := QProb.mul (oddsPower scale d) (objective (hyperedges code center d) weights)
    let farCount := (code.grid.cells.filter (fun word => decide (d < distance center word))).length
    QProb.LE (QProb.mul peakMass leading) (record.probVal (transferEvent code center)) ∧
      QProb.LE (record.probVal (transferEvent code center))
        (QProb.mul peakMass (QProb.add leading (QProb.scale farCount (oddsPower scale (d+1))))) :=
  modal_transfer_event_bounds model z code d centerIn positive separated _ _ small
    (normalizeOdds_recovers (model.flipOdds z) nonzero)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
