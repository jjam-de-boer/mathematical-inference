import Thesis.Probability.Distros.SharedSeedLagrangianGrid
import Thesis.Probability.Distros.SharedSeedOddsProduct
import Thesis.Probability.Distros.SharedSeedDominantTransfer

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

/-- The degree of each scaled odds monomial is the actual Hamming
distance from the centre. Coordinates that agree contribute the
multiplicative unit, even if their supplied odds are zero. -/
theorem oddsMonomial_scaled (center word : Word n) (weights : Weights n) (scale : QProb) :
    QProb.Equiv (Code.oddsMonomial center (fun i => QProb.mul scale (weights.prob i)) word)
      (QProb.mul (oddsPower scale (distance center word)) (monomial weights (differences center word))) :=
  QProb.equiv_trans (oddsMonomial_support center word _) (scale_support weights scale (differences center word))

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
  have zero := distance_self center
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

/-- Sum the actual modal likelihood identity over the measured event.
The modal word is a positive-probability product cell even when some
coordinate draws are deterministic. -/
theorem modal_odds_event {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (event : Event (Word n)) :
    let center := model.modalWord z
    let record := model.component z
    QProb.Equiv (record.probVal event)
      (QProb.mul (record.probVal (FiniteProbRecord.singletonEvent center))
        (Code.oddsEventSum center (model.flipOdds z) event)) := by
  let center := model.modalWord z
  let record := model.component z
  let peakMass := record.probVal (FiniteProbRecord.singletonEvent center)
  let grid := ExchangeableCountEntropy.binaryGrid n
  let words := grid.cells.filter event
  have eventSum := record.probVal_equiv_listSum_singletons grid.cells grid.distinct
    (ExchangeableCountEntropy.binaryGrid_complete n) event
  have entries := QProb.listSum_map_congr words _ _ (model.mode_likelihood z)
  have factor := QProb.mul_listSum peakMass (words.map (Code.oddsMonomial center (model.flipOdds z)))
  rw [List.map_map] at factor
  exact QProb.equiv_trans eventSum (QProb.equiv_trans entries (QProb.equiv_symm factor))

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
        (QProb.mul peakMass (QProb.add leading (QProb.scale farCount (oddsPower scale (d+1))))) :=
  transfer_bounds_of_likelihood code (model.modalWord z) d centerIn positive separated weights scale small
    (model.component z) (model.flipOdds z) normalization (modal_odds_event model z _)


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

private theorem oddsPower_mono {a b : QProb} (order : QProb.LE a b) :
    ∀ k, QProb.LE (oddsPower a k) (oddsPower b k)
  | 0 => QProb.le_refl _
  | k+1 => QProb.mul_le_mul order (oddsPower_mono order k)

/-- Powers preserve a relative small-scale error. When both inputs are
bounded by `cap`, moving the input upward by at most `err` costs
at most `(k+1) · cap^k · err` at degree `k+1`. Retaining this
factor of the actual scale is essential above cubic order. -/
theorem oddsPower_le_add {a b cap err : QProb} (aBound : QProb.LE a cap)
    (bBound : QProb.LE b cap) (difference : QProb.LE b (QProb.add a err)) (k : Nat) :
    QProb.LE (oddsPower b (k+1))
      (QProb.add (oddsPower a (k+1)) (QProb.scale (k+1) (QProb.mul (oddsPower cap k) err))) := by
  induction k with
  | zero =>
    have right : QProb.Equiv (QProb.add a err)
        (QProb.add (oddsPower a (0+1)) (QProb.scale (0+1) (QProb.mul (oddsPower cap 0) err))) := by
      exact QProb.add_congr (QProb.equiv_symm (QProb.mul_one a)) (by
        simp only [QProb.Equiv,oddsPower,QProb.scale,QProb.mul,QProb.one,Nat.zero_add,Nat.one_mul])
    exact QProb.le_congr (QProb.equiv_symm (QProb.mul_one b)) right difference
  | succ k ih =>
    let A := oddsPower a (k+1)
    let B := oddsPower b (k+1)
    let E := QProb.scale (k+1) (QProb.mul (oddsPower cap k) err)
    let Q := oddsPower cap (k+1)
    let L := QProb.mul Q err
    have product : QProb.LE (QProb.mul b B) (QProb.mul b (QProb.add A E)) :=
      QProb.mul_le_mul (QProb.le_refl _) ih
    have expand := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _) product
    have first := QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _)
      (QProb.mul_le_mul difference (QProb.le_refl A))
    have second : QProb.LE (QProb.mul b E) (QProb.scale (k+1) L) := by
      have move : QProb.Equiv (QProb.mul cap E) (QProb.scale (k+1) L) := by
        simp only [E,L,Q,oddsPower,QProb.Equiv,QProb.scale,QProb.mul]
        ac_rfl
      exact QProb.le_congr (QProb.equiv_refl _) move (QProb.mul_le_mul bBound (QProb.le_refl E))
    have term : QProb.LE (QProb.mul err A) L :=
      QProb.le_congr (QProb.equiv_refl _) (QProb.mul_comm _ _)
        (QProb.mul_le_mul (QProb.le_refl err) (oddsPower_mono aBound (k+1)))
    have upper := QProb.le_trans expand (QProb.add_le_add (QProb.le_trans first
      (QProb.add_le_add (QProb.le_refl _) term)) second)
    have collect : QProb.Equiv (QProb.add (QProb.add (QProb.mul a A) L) (QProb.scale (k+1) L))
        (QProb.add (QProb.mul a A) (QProb.scale (k+1+1) L)) := by
      refine QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.add_congr (QProb.equiv_refl _) ?_)
      refine QProb.equiv_trans (QProb.add_mk_same_den L.den L.den_pos L.num ((k+1)*L.num)) ?_
      change (L.num+(k+1)*L.num)*L.den = ((k+1+1)*L.num)*L.den
      simp only [Nat.succ_mul,Nat.add_left_comm,Nat.add_comm]
    exact QProb.le_congr (QProb.equiv_refl _) collect upper

private theorem monomial_tally (words : List A) (value : QProb) :
    QProb.Equiv (QProb.listSum (words.map (fun _ => value))) (QProb.scale words.length value) := by
  induction words with
  | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.zero,QProb.scale,QProb.listSum,Nat.zero_mul]
  | cons word rest ih =>
    simp only [List.map_cons,List.length_cons,QProb.listSum]
    exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) (by
      simp only [QProb.Equiv,QProb.add,QProb.scale,Nat.add_mul,Nat.one_mul]
      ac_rfl)

/-- A degree-`k+1` code has no transfer between accepted cells before
that many flips. On an accepted modal component whose total odds are
at most `cap ≤ 1`, its off-diagonal accepted mass is at most
`N · cap^k` times its rejected mass. One factor of the total odds is
charged to the single-flip rejection event. This bound includes zero
total odds and so requires no conditional normalization. -/
theorem modal_transfer_le_scaled_reject {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (code : Code n) (k : Nat) (centerIn : model.modalWord z ∈ code.grid.cells)
    (separated : SeparatedAt code (k+1)) (cap : QProb) (unit : QProb.LE cap QProb.one)
    (oddsCap : QProb.LE (oddsTotal (model.flipOdds z)) cap) :
    QProb.LE ((model.component z).probVal (transferEvent code (model.modalWord z)))
      (QProb.mul (QProb.scale code.grid.cells.length (oddsPower cap k))
        ((model.component z).probVal (complement code.accept))) := by
  let center := model.modalWord z
  let odds := model.flipOdds z
  let total := oddsTotal odds
  let record := model.component z
  let peak := record.probVal (FiniteProbRecord.singletonEvent center)
  let accepted := transferEvent code center
  let reached := code.grid.cells.filter (fun word => decide (word ≠ center))
  let words := (ExchangeableCountEntropy.binaryGrid n).cells.filter accepted
  let mon := Code.oddsMonomial center odds
  have reorder : reached.Perm words := by
    apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ (List.Pairwise.filter _ code.grid.distinct)
      (List.Pairwise.filter _ (ExchangeableCountEntropy.binaryGrid n).distinct)
    intro w
    simp only [accepted,List.mem_filter,transferEvent,Bool.and_eq_true,decide_eq_true_eq,
      ExchangeableCountEntropy.binaryGrid_complete,true_and,code.accepts_iff]
  have coordinate (i : Fin n) : QProb.LE (odds i) total :=
    QProb.le_listSum_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))
  have each (w : Word n) (listed : w ∈ reached) : QProb.LE (mon w) (oddsPower total (k+1)) := by
    obtain ⟨there,away⟩ := List.mem_filter.mp listed
    have length := separated center centerIn w there (Ne.symm (of_decide_eq_true away))
    exact QProb.le_congr (QProb.equiv_symm (oddsMonomial_support center w odds)) (QProb.equiv_refl _)
      (oddsOn_le_power odds total (QProb.le_trans oddsCap unit) coordinate (k+1) _ length)
  have count := List.length_filter_le (l := code.grid.cells) (p := fun word => decide (word ≠ center))
  have scaleBound : QProb.LE (QProb.scale reached.length (oddsPower total (k+1)))
      (QProb.scale code.grid.cells.length (oddsPower total (k+1))) :=
    QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ count)
  have sum := QProb.listSum_map_mono reached mon (fun _ => oddsPower total (k+1)) each
  have monBound : QProb.LE (Code.oddsEventSum center odds accepted)
      (QProb.scale code.grid.cells.length (oddsPower total (k+1))) :=
    QProb.le_trans (QProb.le_congr (QProb.listSum_perm (reorder.map mon)) (monomial_tally _ _) sum) scaleBound
  have rejection := model.singleFlip_sum_le_rejection z code.accept code.flip_rejected
    ((code.accepts_iff center).mpr centerIn)
  have ordered := QProb.mul_le_mul (QProb.scale_le_scale code.grid.cells.length (oddsPower_mono oddsCap k)) rejection
  have identity : QProb.Equiv (QProb.mul peak (QProb.scale code.grid.cells.length (oddsPower total (k+1))))
      (QProb.mul (QProb.scale code.grid.cells.length (oddsPower total k)) (QProb.mul peak total)) := by
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  exact QProb.le_trans
    (QProb.le_congr (QProb.equiv_symm (modal_odds_event model z accepted)) identity
      (QProb.mul_le_mul (QProb.le_refl _) monBound)) ordered

/-- Small conditional rejection bounds the flip odds of an accepted
modal word. Its modal probability is at least one half because the
union of coordinate errors has mass at most `n · cap`. -/
theorem modal_odds_le_twice_rejection {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (code : Code n) (accepted : code.accept (model.modalWord z) = true)
    (cap : QProb) (small : QProb.LE (QProb.scale n cap) half)
    (inside : QProb.LE ((model.component z).probVal (complement code.accept)) cap) :
    QProb.LE (oddsTotal (model.flipOdds z)) (QProb.scale 2 ((model.component z).probVal (complement code.accept))) := by
  let R := model.component z
  let center := model.modalWord z
  let reject := R.probVal (complement code.accept)
  let peak := R.probVal (FiniteProbRecord.singletonEvent center)
  let miss := R.probVal (fun word => decide (word ≠ center))
  have splitEvents : complement (FiniteProbRecord.singletonEvent center) = (fun word => decide (word ≠ center)) := by
    funext w
    by_cases same : w = center
    · have notApart : ¬ (w ≠ center) := fun apart => apart same
      simp only [complement,FiniteProbRecord.singletonEvent,decide_eq_true same,Bool.not_true,decide_eq_false notApart]
    · simp only [complement,FiniteProbRecord.singletonEvent,decide_eq_false same,Bool.not_false,decide_eq_true same]
  have sum : peak.num+miss.num = R.den := by
    have partition := (FiniteProbRecord.eventMass_add_complement R.atoms
      (FiniteProbRecord.singletonEvent center)).trans R.total_mass
    change FiniteProbRecord.eventMass R.atoms (FiniteProbRecord.singletonEvent center) +
      FiniteProbRecord.eventMass R.atoms (complement (FiniteProbRecord.singletonEvent center)) = R.den at partition
    rw [splitEvents] at partition
    exact partition
  have missBound : QProb.LE miss half :=
    QProb.le_trans (model.modalWord_error_le z code.accept code.flip_rejected)
      (QProb.le_trans (QProb.scale_le_scale n inside) small)
  have modalHalf : QProb.LE half peak := by
    change miss.num*2 ≤ 1*R.den at missBound
    change 1*R.den ≤ peak.num*2
    omega
  have weighted := model.singleFlip_sum_le_rejection z code.accept code.flip_rejected accepted
  have compare := QProb.le_trans (QProb.mul_le_mul modalHalf (QProb.le_refl (oddsTotal (model.flipOdds z)))) weighted
  let odds := oddsTotal (model.flipOdds z)
  change 1*odds.num*reject.den ≤ reject.num*(2*odds.den) at compare
  change odds.num*reject.den ≤ (2*reject.num)*odds.den
  simpa only [Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using compare

/-- On all controlled rows use the true minimum distance. If their
conditional rejection is at most `cap`, total accepted transfer is
bounded by uncontrolled mass plus `N (2 cap)^k δ`, with `δ` the
entire proposal's actual rejection and minimum distance `k+1`. -/
theorem transfer_le_of_distance {Z : Type u} [DecidableEq Z] (model : Protocol Z n)
    (code : Code n) (k : Nat) (separated : SeparatedAt code (k+1))
    (controlled : Z → Bool) (cap : QProb) (small : QProb.LE (QProb.scale n cap) half)
    (unit : QProb.LE (QProb.scale 2 cap) QProb.one)
    (sound : ∀ z ∈ model.grid.cells, controlled z = true →
      code.accept (model.modalWord z) = true ∧
      QProb.LE ((model.component z).probVal (complement code.accept)) cap) :
    QProb.LE (code.transfer model)
      (QProb.add (model.seed.record.probVal (fun z => !controlled z))
        (QProb.mul (QProb.scale code.grid.cells.length (oddsPower (QProb.scale 2 cap) k)) (code.rejection model))) := by
  apply code.transfer_le_of_component_bound model controlled
  intro z listed live
  obtain ⟨accepted,bounded⟩ := sound z listed live
  have same : code.modal model z = model.modalWord z := by
    simp only [Code.modal,Protocol.acceptedMode,accepted,if_true]
  rw [same]
  exact modal_transfer_le_scaled_reject model z code k ((code.accepts_iff _).mp accepted)
    separated (QProb.scale 2 cap) unit
    (QProb.le_trans (modal_odds_le_twice_rejection model z code accepted cap small bounded)
      (QProb.scale_le_scale 2 bounded))

/-- In the near-certainty regime where each modal cell has a dominant
seed above the supplied floor, use minimum distance for the retained
labels. This is a global transfer bound relative to the nondominant
mass and the actual rejection. No entropy Taylor expansion enters
this estimate. -/
theorem transfer_le_of_dominant_distance {Z : Type u} [DecidableEq Z] (model : Protocol Z n)
    (code : Code n) (k : Nat) (separated : SeparatedAt code (k+1))
    (floor : QProb) (positive : 0 < floor.num)
    (room : ∀ w ∈ code.grid.cells,
      QProb.LE (QProb.add floor (code.outsideMass model)) (code.modalMass model w))
    (raw : QProb.LT (QProb.scale (n+1) (QProb.div (code.rejection model) floor positive)) QProb.one)
    (small : QProb.LE (QProb.scale n (QProb.div (code.rejection model) floor positive)) half)
    (unit : QProb.LE (QProb.scale 2 (QProb.div (code.rejection model) floor positive)) QProb.one) :
    let cap := QProb.scale 2 (QProb.div (code.rejection model) floor positive)
    QProb.LE (code.transfer model)
      (QProb.add (code.outsideMass model)
        (QProb.mul (QProb.scale code.grid.cells.length (oddsPower cap k)) (code.rejection model))) := by
  let controlled : Event Z := complement (model.seed.nondominant (code.modal model) model.grid)
  have estimate := transfer_le_of_distance model code k separated controlled _ small unit
    (code.dominant_component_control model floor positive room raw)
  have discarded : (fun z => !controlled z) = model.seed.nondominant (code.modal model) model.grid := by
    funext z
    exact Bool.not_not _
  rw [discarded] at estimate
  exact estimate

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
