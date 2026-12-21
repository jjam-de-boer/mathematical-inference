import Thesis.Probability.Distros.SharedSeedDistanceGeometry
import Thesis.Probability.FiniteLinearResponse
import Thesis.Probability.Distros.RationalPolya

/-!
# Rational grid approximation of a local hypergraph Lagrangian

The hypergraph objective is a sum of products of coordinate weights.
The grid takes a finite maximum over normalized denominator-`T` weights.
Rounding down loses at most `1/T` on each coordinate. Assigning the
remaining tickets to one coordinate restores normalization without
increasing the one-sided loss. This controls every edge monomial without
assuming that a maximizer over all rational weights is attained.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProduct

/-- The project uses finite rational weights, so a simplex vector can
always be supplied with one common positive denominator. -/
structure Weights (n : Nat) where
  num : Fin n → Nat
  den : Nat
  positive : 0 < den
  total : ((List.finRange n).map num).sum = den

def Weights.prob (w : Weights n) (i : Fin n) : QProb := ⟨w.num i,w.den,w.positive⟩

/-- The actual sum of arbitrary coordinate odds. This can exceed one
before the near-certainty bounds are applied. -/
def oddsTotal (odds : Fin n → QProb) : QProb :=
  QProb.listSum ((List.finRange n).map odds)

private theorem oddsTickets_seq (odds : Fin n → QProb) :
    let tickets := rationalUrnWeights ((List.finRange n).map odds)
    ((List.finRange n).map (fun i => tickets.getD i.val 0)) = tickets := by
  let tickets := rationalUrnWeights ((List.finRange n).map odds)
  have length : tickets.length = n := by
    simp only [tickets,rationalUrnWeights_length,List.length_map,List.length_finRange]
  apply List.ext_getElem
  · simpa only [List.length_map,List.length_finRange] using length.symm
  · intro j left right
    rw [List.getElem_map,List.getElem_finRange,List.getElem_eq_getD]
    rfl

/-- Clear all actual flip-odds denominators together, then normalize by
their ticket total. This uses the same finite representation as the
grid theorem and permits zero odds at any coordinate. -/
def normalizeOdds (odds : Fin n → QProb) (positive : 0 < (oddsTotal odds).num) : Weights n :=
  ⟨fun i => (rationalUrnWeights ((List.finRange n).map odds)).getD i.val 0,
    (oddsTotal odds).num,positive,(congrArg List.sum (oddsTickets_seq odds)).trans (rationalUrnWeights_sum _)⟩

/-- Multiplying each normalized weight by the actual total odds
recovers the original coordinate odds, including deterministic bits. -/
theorem normalizeOdds_recovers (odds : Fin n → QProb) (positive : 0 < (oddsTotal odds).num) (i : Fin n) :
    QProb.Equiv (odds i) (QProb.mul (oddsTotal odds) ((normalizeOdds odds positive).prob i)) := by
  let oddsList := (List.finRange n).map odds
  let tickets := rationalUrnWeights oddsList
  let total := oddsTotal odds
  have within : i.val < oddsList.length := by simpa only [oddsList,List.length_map,List.length_finRange] using i.isLt
  have row := rationalUrnWeights_parameter oddsList i.val
  rw [← List.getElem_eq_getD (h := within),List.getElem_map,List.getElem_finRange] at row
  have raw : QProb.Equiv ⟨tickets.getD i.val 0,total.den,total.den_pos⟩ (odds i) := row
  refine QProb.equiv_trans (QProb.equiv_symm raw) ?_
  change tickets.getD i.val 0*(total.den*total.num) = (total.num*tickets.getD i.val 0)*total.den
  ac_rfl

private theorem sum_bound {xs : List A} (f g : A → Nat) (pointwise : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    exact Nat.add_le_add (pointwise a List.mem_cons_self) (ih (fun b h => pointwise b (List.mem_cons_of_mem _ h)))

private theorem sum_times (xs : List A) (f : A → Nat) (factor : Nat) :
    ((xs.map f).sum)*factor = (xs.map (fun x => f x*factor)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]

private theorem sum_add (xs : List A) (f g : A → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

private theorem sum_reserved [DecidableEq A] (xs : List A) (distinct : xs.Nodup) (pivot : A) (listed : pivot ∈ xs)
    (extra : Nat) : (xs.map (fun a => if a = pivot then extra else 0)).sum = extra := by
  induction xs with
  | nil => cases listed
  | cons head tail ih =>
    by_cases same : head = pivot
    · subst head
      have off : ∀ a ∈ tail, (if a = pivot then extra else 0) = 0 := by
        intro a member
        exact if_neg (fun eq : a = pivot => (List.nodup_cons.mp distinct).1 (eq ▸ member))
      have all := List.map_congr_left off
      have empty (xs : List A) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons a rest ih => simp only [List.map_cons,List.sum_cons,ih,Nat.zero_add]
      rw [List.map_cons,List.sum_cons,if_pos rfl,all,empty,Nat.add_zero]
    · have tailListed := (List.mem_cons.mp listed).resolve_left (Ne.symm same)
      simp only [List.map_cons,List.sum_cons,if_neg same,Nat.zero_add,ih (List.nodup_cons.mp distinct).2 tailListed]

private theorem Weights.num_le (w : Weights n) (i : Fin n) : w.num i ≤ w.den := by
  rw [← w.total]
  have member : w.num i ∈ (List.finRange n).map w.num := List.mem_map_of_mem (List.mem_finRange i)
  generalize (List.finRange n).map w.num = terms at member ⊢
  induction terms with
  | nil => cases member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with same | tail
    · rw [same,List.sum_cons]; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

/-- Each coordinate of a nonnegative vector with unit total is at most one. -/
theorem Weights.bounded (w : Weights n) (i : Fin n) : QProb.LE (w.prob i) QProb.one := by
  simpa only [QProb.LE,QProb.one,Weights.prob,Nat.one_mul,Nat.mul_one] using w.num_le i

private def floors (w : Weights n) (budget : Nat) (i : Fin n) : Nat := budget*w.num i/w.den

private theorem floors_fit (w : Weights n) (budget : Nat) :
    ((List.finRange n).map (floors w budget)).sum ≤ budget := by
  have caps (i : Fin n) : floors w budget i*w.den ≤ w.num i*budget := by
    rw [Nat.mul_comm (w.num i) budget]
    exact Nat.div_mul_le_self _ _
  have sum := sum_bound (xs := List.finRange n) _ _ (fun i _ => caps i)
  rw [← sum_times,← sum_times,w.total,Nat.mul_comm w.den budget] at sum
  exact Nat.le_of_mul_le_mul_right sum w.positive

/-- Round down and give all unallocated tickets to a designated
coordinate. This works even when that coordinate originally had mass
zero. The new total is exactly the requested positive grid denominator. -/
def round (w : Weights n) (pivot : Fin n) (budget : Nat) (positive : 0 < budget) : Weights n :=
  let leftover := budget-((List.finRange n).map (floors w budget)).sum
  ⟨fun i => floors w budget i+(if i = pivot then leftover else 0),budget,positive,by
    rw [sum_add,sum_reserved _ (finRange_nodup n) pivot (List.mem_finRange pivot)]
    exact Nat.add_sub_of_le (floors_fit w budget)⟩

/-- Rounding loses at most one grid ticket per coordinate. This is a
one-sided bound, which suffices for nonnegative edge polynomials. -/
theorem round_loss (w : Weights n) (pivot : Fin n) (budget : Nat) (positive : 0 < budget) (i : Fin n) :
    QProb.LE (w.prob i) (QProb.add ((round w pivot budget positive).prob i) ⟨1,budget,positive⟩) := by
  refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_mk_same_den budget positive _ _)) ?_
  change w.num i*budget ≤ ((round w pivot budget positive).num i+1)*w.den
  have fits : budget*w.num i % w.den ≤ w.den := Nat.le_of_lt (Nat.mod_lt _ w.positive)
  have floorBound : budget*w.num i ≤ (floors w budget i+1)*w.den := by
    calc
      _ = budget*w.num i % w.den + w.den * floors w budget i := (Nat.mod_add_div _ _).symm
      _ ≤ w.den + w.den*floors w budget i := Nat.add_le_add_right fits _
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm w.den,Nat.add_comm]
  exact Nat.le_trans (by rwa [Nat.mul_comm]) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) 1))

/-- A monomial for a finite set of flipped coordinates. -/
def monomial (w : Weights n) : List (Fin n) → QProb
  | [] => QProb.one
  | i::rest => QProb.mul (w.prob i) (monomial w rest)

/-- The sum of monomials is the local Lagrangian objective. -/
def objective (edges : List (List (Fin n))) (w : Weights n) : QProb := QProb.listSum (edges.map (monomial w))

/-- A monomial in simplex coordinates is at most one. -/
theorem monomial_bounded (w : Weights n) (edge : List (Fin n)) : QProb.LE (monomial w edge) QProb.one := by
  induction edge with
  | nil => exact QProb.le_refl _
  | cons i rest ih =>
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul (w.bounded i) ih)

private theorem add_one_tick (den : Nat) (pos : 0 < den) (n : Nat) :
    QProb.Equiv (QProb.add ⟨1,den,pos⟩ ⟨n,den,pos⟩) ⟨n+1,den,pos⟩ :=
  QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_mk_same_den den pos n 1)

/-- The grid approximation error of one monomial is bounded by the
number of factors divided by the grid denominator. -/
theorem monomial_round (w : Weights n) (pivot : Fin n) (budget : Nat) (positive : 0 < budget) (edge : List (Fin n)) :
    QProb.LE (monomial w edge) (QProb.add (monomial (round w pivot budget positive) edge) ⟨edge.length,budget,positive⟩) := by
  let r := round w pivot budget positive
  let tick : QProb := ⟨1,budget,positive⟩
  induction edge with
  | nil =>
    have zero : QProb.Equiv (⟨0,budget,positive⟩ : QProb) QProb.zero := by simp only [QProb.Equiv,QProb.zero,Nat.zero_mul]
    have identity := QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl QProb.one) zero) (QProb.add_zero _)
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm identity) (QProb.le_refl _)
  | cons i tail ih =>
    let error : QProb := ⟨tail.length,budget,positive⟩
    have expanded := QProb.mul_le_mul (QProb.le_refl (w.prob i)) ih
    have split := QProb.mul_add_distrib (w.prob i) (monomial r tail) error
    have boundedError := QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul error)
      (QProb.mul_le_mul (w.bounded i) (QProb.le_refl error))
    have main := QProb.mul_le_mul (round_loss w pivot budget positive i) (QProb.le_refl (monomial r tail))
    have mainSplit := QProb.add_mul_distrib (r.prob i) tick (monomial r tail)
    have last := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one tick)
      (QProb.mul_le_mul (QProb.le_refl tick) (monomial_bounded r tail))
    have first := QProb.le_congr (QProb.equiv_refl _) split expanded
    have improved := QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) mainSplit main)
      (QProb.add_le_add (QProb.le_refl _) last)
    have coupled := QProb.le_trans first (QProb.add_le_add improved boundedError)
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) (add_one_tick budget positive tail.length))) coupled


private theorem constant_sum (edges : List A) (d budget : Nat) (positive : 0 < budget) :
    QProb.Equiv (QProb.listSum (edges.map (fun _ => (⟨d,budget,positive⟩ : QProb))))
      ⟨edges.length*d,budget,positive⟩ := by
  induction edges with
  | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.listSum,QProb.zero,Nat.zero_mul]
  | cons e tail ih =>
    simp only [List.map_cons,List.length_cons,QProb.listSum]
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) ?_
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact QProb.add_mk_same_den _ _ _ _

/-- The same one-sided certificate for the sum of all uniform-edge
monomials. Each edge is paid for exactly once. -/
theorem objective_round (w : Weights n) (pivot : Fin n) (budget : Nat) (positive : 0 < budget)
    (d : Nat) (edges : List (List (Fin n))) (uniform : ∀ edge ∈ edges, edge.length = d) :
    QProb.LE (objective edges w)
      (QProb.add (objective edges (round w pivot budget positive)) ⟨edges.length*d,budget,positive⟩) := by
  let r := round w pivot budget positive
  let extra : QProb := ⟨d,budget,positive⟩
  have step (e : List (Fin n)) (mem : e ∈ edges) : QProb.LE (monomial w e) (QProb.add (monomial r e) extra) := by
    have bound := monomial_round w pivot budget positive e
    rw [uniform e mem] at bound
    exact bound
  have ledger := QProb.listSum_map_mono edges _ _ step
  refine QProb.le_congr (QProb.equiv_refl _) ?_ ledger
  exact QProb.equiv_trans (QProb.listSum_map_add edges (monomial r) (fun _ => extra))
    (QProb.add_congr (QProb.equiv_refl _) (constant_sum edges d budget positive))

private def gridVectors (n budget : Nat) : List (Fin n → Nat) :=
  (enumeration n (fun _ => Nat) (fun _ => List.range (budget+1))).filter
    (fun counts => decide (((List.finRange n).map counts).sum = budget))

private def gridWeight (n budget : Nat) (positive : 0 < budget) (row : {row // row ∈ gridVectors n budget}) : Weights n :=
  ⟨row.1,budget,positive,of_decide_eq_true (List.mem_filter.mp row.2).2⟩

/-- The literal finite simplex grid. It enumerates all tickets vectors
with integer total equal to the requested denominator. -/
def simplexGrid (n budget : Nat) (positive : 0 < budget) : List (Weights n) :=
  (gridVectors n budget).attach.map (gridWeight n budget positive)

private theorem on_grid (w : Weights n) (budget : Nat) (positive : 0 < budget) (den : w.den = budget) :
    w ∈ simplexGrid n budget positive := by
  have coordinate (i : Fin n) value (_ : value = w.num i) : value ∈ List.range (budget+1) := by
    subst value
    exact List.mem_range.mpr (Nat.lt_succ_of_le (den ▸ w.num_le i))
  have member : w.num ∈ gridVectors n budget := List.mem_filter.mpr
    ⟨(enumeration_mem_iff_coordinate_mem n (fun _ => Nat) (fun _ => List.range (budget+1)) w.num).mpr
      (fun i => coordinate i (w.num i) rfl),decide_eq_true (w.total.trans den)⟩
  have present : (⟨w.num,member⟩ : {row // row ∈ gridVectors n budget}) ∈ (gridVectors n budget).attach := List.mem_attach _ _
  apply List.mem_map.mpr
  refine ⟨⟨w.num,member⟩,present,?_⟩
  unfold gridWeight
  cases w
  cases den
  rfl

-- The simplex search works with any supplied decidable total order.
-- The weighted objectives use exact logarithm comparison on the same
-- ticket grid as the rational unweighted objectives.
private def bestOn (le : B → B → Prop) [DecidableRel le]
    (reflexive : ∀ a, le a a) (transitive : ∀ {a b c}, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) (score : A → B) (fallback : A) : (rest : List A) →
    { best : A // (best = fallback ∨ best ∈ rest) ∧
      ∀ w, (w = fallback ∨ w ∈ rest) → le (score w) (score best) }
  | [] => ⟨fallback,Or.inl rfl,fun _ selected => by
      rcases selected with rfl | impossible
      · exact reflexive _
      · cases impossible⟩
  | first::rest =>
    let next := bestOn le reflexive transitive total score fallback rest
    if large : le (score next.val) (score first) then
      ⟨first,Or.inr List.mem_cons_self,fun candidate valid => by
        rcases valid with rfl | listed
        · exact transitive (next.property.2 _ (Or.inl rfl)) large
        · rcases List.mem_cons.mp listed with rfl | tail
          · exact reflexive _
          · exact transitive (next.property.2 _ (Or.inr tail)) large⟩
    else ⟨next.val,next.property.1.imp_right (.tail first),fun candidate valid => by
        rcases valid with rfl | listed
        · exact next.property.2 _ (Or.inl rfl)
        · rcases List.mem_cons.mp listed with rfl | tail
          · exact (total _ _).resolve_right large
          · exact next.property.2 _ (Or.inr tail)⟩

private def point (pivot : Fin n) : Weights n :=
  ⟨fun i => if i = pivot then 1 else 0,1,Nat.zero_lt_one,
    sum_reserved _ (finRange_nodup n) pivot (List.mem_finRange pivot) 1⟩

/-- A maximizing ticket assignment for a score with a supplied decidable
total order. Exact log scores can use this search without a real-order
decision procedure. -/
def gridMaximizeBy (le : B → B → Prop) [DecidableRel le]
    (reflexive : ∀ a, le a a) (transitive : ∀ {a b c}, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a) (score : Weights n → B)
    (pivot : Fin n) (budget : Nat) (positive : 0 < budget) :
    { best : Weights n // best ∈ simplexGrid n budget positive ∧
      ∀ w : Weights n, w.den = budget → le (score w) (score best) } := by
  let fallback := round (point pivot) pivot budget positive
  let selected := bestOn le reflexive transitive total score fallback (simplexGrid n budget positive)
  have member : selected.val ∈ simplexGrid n budget positive := by
    rcases selected.property.1 with same | listed
    · rw [same]
      exact on_grid fallback budget positive rfl
    · exact listed
  exact ⟨selected.val,member,fun w den => selected.property.2 w (Or.inr (on_grid w budget positive den))⟩

private theorem qprobTotal (a b : QProb) : QProb.LE a b ∨ QProb.LE b a :=
  Nat.le_total _ _

/-- The selected grid point. A point mass supplies the initial feasible
vector, so the algorithm needs no optimizer as input. -/
def gridMaximizer (edges : List (List (Fin n))) (pivot : Fin n) (budget : Nat) (positive : 0 < budget) : Weights n :=
  (gridMaximizeBy QProb.LE QProb.le_refl QProb.le_trans qprobTotal (objective edges) pivot budget positive).val

/-- The returned grid maximizer is a concrete rational witness. The same
value plus `edges.length*d/budget` is a universal upper bound. Enlarging
the budget narrows this enclosure without invoking rational attainment
of the unlimited-domain optimum. -/
theorem lagrangian_grid_certificate (edges : List (List (Fin n))) (d : Nat)
    (uniform : ∀ edge ∈ edges, edge.length = d) (pivot : Fin n) (budget : Nat) (positive : 0 < budget) :
    let best := gridMaximizer edges pivot budget positive
    best ∈ simplexGrid n budget positive ∧ ∀ w : Weights n,
      QProb.LE (objective edges w) (QProb.add (objective edges best) ⟨edges.length*d,budget,positive⟩) := by
  let selected := gridMaximizeBy QProb.LE QProb.le_refl QProb.le_trans qprobTotal (objective edges) pivot budget positive
  refine ⟨selected.property.1,fun w => ?_⟩
  exact QProb.le_trans (objective_round w pivot budget positive d edges uniform)
    (QProb.add_le_add (selected.property.2 (round w pivot budget positive) rfl) (QProb.le_refl _))

/-- Certified approximation to a local flip-hypergraph value, using a
literal feasible grid assignment and a width proportional to `1/T`. -/
theorem local_lagrangian_certificate (code : Code n) (center : Word n) (d : Nat)
    (pivot : Fin n) (budget : Nat) (positive : 0 < budget) :
    let edges := hyperedges code center d
    let best := gridMaximizer edges pivot budget positive
    best ∈ simplexGrid n budget positive ∧ ∀ w : Weights n,
      QProb.LE (objective edges w) (QProb.add (objective edges best) ⟨edges.length*d,budget,positive⟩) :=
  lagrangian_grid_certificate _ d (fun _ listed => hyperedge_size listed) pivot budget positive

/-- The selected word realizes the largest certified grid score among
all accepted centers. The initial center merely supplies a feasible
starting point for the finite search. -/
def codeGridCenter (code : Code n) (d : Nat) (initial : Word n) (pivot : Fin n)
    (budget : Nat) (positive : 0 < budget) : Word n :=
  let score := fun center =>
    let edges := hyperedges code center d
    objective edges (gridMaximizer edges pivot budget positive)
  (bestOn QProb.LE QProb.le_refl QProb.le_trans qprobTotal score initial code.grid.cells).val

/-- One finite search encloses the largest local Lagrangian of an entire
code. The lower endpoint is an attainable score at the returned center
and grid weights. The upper endpoint is valid for every rational
weight vector at every accepted center. The error uses the number of
accepted words, a uniform cap on the number of local hyperedges. -/
theorem code_lagrangian_certificate (code : Code n) (d : Nat)
    (initial : Word n) (listed : initial ∈ code.grid.cells) (pivot : Fin n)
    (budget : Nat) (positive : 0 < budget) :
    let center := codeGridCenter code d initial pivot budget positive
    let edges := hyperedges code center d
    let weights := gridMaximizer edges pivot budget positive
    center ∈ code.grid.cells ∧ weights ∈ simplexGrid n budget positive ∧
      ∀ word ∈ code.grid.cells, ∀ w : Weights n,
        QProb.LE (objective (hyperedges code word d) w)
          (QProb.add (objective edges weights) ⟨code.grid.cells.length*d,budget,positive⟩) := by
  let score := fun center =>
    let edges := hyperedges code center d
    objective edges (gridMaximizer edges pivot budget positive)
  let selected := bestOn QProb.LE QProb.le_refl QProb.le_trans qprobTotal score initial code.grid.cells
  have centerIn : selected.val ∈ code.grid.cells := by
    rcases selected.property.1 with same | included
    · exact same.symm ▸ listed
    · exact included
  refine ⟨centerIn,(local_lagrangian_certificate code selected.val d pivot budget positive).1,fun word included w => ?_⟩
  have size : (hyperedges code word d).length ≤ code.grid.cells.length := by
    simpa only [hyperedges,List.length_map] using
      List.length_filter_le (fun outcome => decide (distance word outcome = d)) code.grid.cells
  have error : QProb.LE (⟨(hyperedges code word d).length*d,budget,positive⟩ : QProb)
        ⟨code.grid.cells.length*d,budget,positive⟩ :=
    Nat.mul_le_mul_right budget (Nat.mul_le_mul_right d size)
  exact QProb.le_trans ((local_lagrangian_certificate code word d pivot budget positive).2 w)
    (QProb.add_le_add (selected.property.2 word (Or.inr included)) error)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
