import Thesis.Probability.PositiveRatioNearOne
import Thesis.Probability.QProbOrder
import Thesis.Probability.RationalNorm

/-!
# Translating finite logarithmic bins to rational ratio bounds

There are `h*T` closed bins of width `1/h` in log coordinates and
one tail. Count down from zero: bin `k` has logarithmic upper bound
`-k/h`. A regular bin also has lower bound `-(k+1)/h`. The tail has
only its upper bound `-T`. Closed endpoints allow any covered choice
when a ratio is exactly at a boundary.

For a concrete integer power scale `D = h*m`, the edges are rational
numbers `(1 + 1/D)^(-m*k)`. One can find a bin for a positive input
ratio by finite rational comparisons, even though its logarithm is
interpreted in constructive reals when proving feasibility.
-/

namespace Thesis.Probability.RelativeLogBins

open PositiveRatio

structure Grid where
  resolution : Nat
  depth : Nat
  wide : 1 < resolution

namespace Grid

variable (grid : Grid)

def count : Nat := grid.resolution * grid.depth

abbrev Bin := Fin (grid.count + 1)

def base (multiple : Nat) (positive : 0 < multiple) : PositiveRatio :=
  nearOne (grid.resolution * multiple) (Nat.mul_pos (by have := grid.wide; omega) positive)

def edge (multiple : Nat) (positive : 0 < multiple) (k : Nat) : PositiveRatio :=
  (grid.base multiple positive).inv.pow (multiple * k)

theorem edge_zero (multiple : Nat) (positive : 0 < multiple) :
    grid.edge multiple positive 0 = PositiveRatio.one := by
  simp only [edge, Nat.mul_zero, pow_zero]

theorem edge_succ (multiple : Nat) (positive : 0 < multiple) (k : Nat) :
    grid.edge multiple positive (k + 1) =
      mul (grid.edge multiple positive k) ((grid.base multiple positive).inv.pow multiple) := by
  rw [edge, Nat.mul_succ, pow_add]
  rfl

theorem edge_le_one (multiple : Nat) (positive : 0 < multiple) (k : Nat) :
    LE (grid.edge multiple positive k) PositiveRatio.one := by
  have invBound : LE (grid.base multiple positive).inv PositiveRatio.one := by
    exact (inv_le_inv_iff (grid.base multiple positive) PositiveRatio.one).mpr (one_le_nearOne _ _)
  change LE ((grid.base multiple positive).inv.pow (multiple * k)) PositiveRatio.one
  rw [← one_pow (multiple * k)]
  change (grid.base multiple positive).inv.num ^ (multiple * k) * 1 ^ (multiple * k) ≤
    1 ^ (multiple * k) * (grid.base multiple positive).inv.den ^ (multiple * k)
  simp only [Nat.one_pow, Nat.mul_one, Nat.one_mul]
  have compared : (grid.base multiple positive).inv.num ≤ (grid.base multiple positive).inv.den := by
    change (grid.base multiple positive).inv.num * 1 ≤ 1 * (grid.base multiple positive).inv.den at invBound
    simpa only [Nat.mul_one, Nat.one_mul] using invBound
  exact Nat.pow_le_pow_left compared _

def Contains (multiple : Nat) (positive : 0 < multiple) (bin : grid.Bin) (value : PositiveRatio) : Prop :=
  LE value (grid.edge multiple positive bin.val) ∧
    (bin.val < grid.count → LE (grid.edge multiple positive (bin.val + 1)) value)

private def locateAux (edge : Nat → PositiveRatio) (value : PositiveRatio)
    (bound : LE value (edge 0)) :
    (count : Nat) → {k : Nat // k ≤ count ∧ LE value (edge k) ∧ (k < count → LE (edge (k + 1)) value)}
  | 0 => ⟨0, Nat.le_refl _, bound, fun impossible => (Nat.lt_irrefl _ impossible).elim⟩
  | count + 1 => by
    if next : QProb.LE value.toQProb (edge (count + 1)).toQProb then
      exact ⟨count + 1, Nat.le_refl _, next, fun impossible => (Nat.lt_irrefl _ impossible).elim⟩
    else
      let prior := locateAux edge value bound count
      refine ⟨prior.val, Nat.le_trans prior.property.1 (Nat.le_succ _), prior.property.2.1, ?_⟩
      intro _
      by_cases last : prior.val = count
      · rw [last]
        exact Nat.le_of_lt (Nat.lt_of_not_ge next)
      · exact prior.property.2.2 (Nat.lt_of_le_of_ne prior.property.1 last)

/-- Locate a ratio in the closed partition, using only rational
comparisons. The top boundary is one, from the choice of pivot. -/
def locate (multiple : Nat) (positive : 0 < multiple) (value : PositiveRatio)
    (bounded : LE value PositiveRatio.one) :
    {bin : grid.Bin // grid.Contains multiple positive bin value} := by
  let found := locateAux (grid.edge multiple positive) value (by rwa [edge_zero]) grid.count
  exact ⟨⟨found.val, Nat.lt_succ_of_le found.property.1⟩, found.property.2⟩

def tailError : QProb := ⟨1, 2 ^ grid.depth, Nat.pow_pos (by decide)⟩

def regularError : QProb := ⟨1, grid.resolution - 1, by have := grid.wide; omega⟩

def error : QProb :=
  if QProb.LE grid.tailError grid.regularError then grid.regularError else grid.tailError

theorem tail_le_error : QProb.LE grid.tailError grid.error := by
  unfold error
  split
  · assumption
  · exact QProb.le_refl _

theorem regular_le_error : QProb.LE grid.regularError grid.error := by
  unfold error
  split
  · exact QProb.le_refl _
  · rename_i exceeded
    exact Nat.le_of_lt (Nat.lt_of_not_ge exceeded)

theorem tail_edge_le (multiple : Nat) (positive : 0 < multiple) :
    QProb.LE (grid.edge multiple positive grid.count).toQProb grid.tailError := by
  have full : LE (ofNat 2 (by decide)) ((grid.base multiple positive).pow (grid.resolution * multiple)) :=
    two_le_nearOne_pow_self _ _
  have compared : LE ((grid.base multiple positive).pow (grid.resolution * multiple)).inv
        (ofNat 2 (by decide)).inv :=
    (inv_le_inv_iff _ _).mpr full
  have powered : LE (((grid.base multiple positive).pow (grid.resolution * multiple)).inv.pow grid.depth)
      ((ofNat 2 (by decide)).inv.pow grid.depth) := by
    change (_ ^ grid.depth * _ ^ grid.depth ≤ _ ^ grid.depth * _ ^ grid.depth)
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left compared _
  rw [inv_pow, ← pow_mul] at powered
  have exponent : multiple * (grid.resolution * grid.depth) = (grid.resolution * multiple) * grid.depth := by ac_rfl
  unfold edge count
  rw [exponent]
  have same : QProb.Equiv ((ofNat 2 (by decide)).inv.pow grid.depth).toQProb grid.tailError := by
    simp only [tailError, ofNat, inv, pow, toQProb, QProb.Equiv, Nat.one_pow]
  exact QProb.le_congr (QProb.equiv_refl _) same powered

/-- Two ratios in the same bin differ additively by at most the larger
of the tail and regular-bin errors. In a regular bin, multiply the
lower edge by at most `h/(h-1)`, then use that every ratio is at most
one. The asymmetry in the conclusion makes it usable in either order. -/
theorem le_add_error (multiple : Nat) (positive : 0 < multiple) (bin : grid.Bin) (x y : PositiveRatio)
    (left : grid.Contains multiple positive bin x) (right : grid.Contains multiple positive bin y) :
    QProb.LE x.toQProb (QProb.add y.toQProb grid.error) := by
  by_cases regular : bin.val < grid.count
  · let step := (grid.base multiple positive).pow multiple
    let upper := grid.edge multiple positive bin.val
    let lower := grid.edge multiple positive (bin.val + 1)
    have edgeProduct : Equiv (mul lower step) upper := by
      change Equiv (mul (grid.edge multiple positive (bin.val + 1)) step) _
      rw [edge_succ, mul_assoc]
      exact equiv_trans (mul_congr (equiv_refl _) (by rw [← inv_pow, mul_comm]; exact mul_inv step))
        (by rw [mul_one]; exact equiv_refl _)
    let factor := (⟨grid.resolution, grid.resolution - 1,
      Nat.zero_lt_of_lt grid.wide, by have := grid.wide; omega⟩ : PositiveRatio)
    have stepBound : LE step factor := nearOne_pow_step _ _ grid.wide positive
    have compared : LE x (mul y factor) :=
      le_trans left.1 ((le_congr edgeProduct (equiv_refl _)).mp (mul_le_mul (right.2 regular) stepBound))
    have yBound : QProb.LE y.toQProb QProb.one :=
      le_trans right.1 (grid.edge_le_one multiple positive bin.val)
    have factorSum : QProb.Equiv factor.toQProb (QProb.add QProb.one grid.regularError) := by
      have total : grid.resolution - 1 + 1 = grid.resolution := by have := grid.wide; omega
      simp only [factor, regularError, toQProb, QProb.Equiv, QProb.add, QProb.one, Nat.one_mul,
        Nat.mul_one, total]
    have spread : QProb.Equiv (mul y factor).toQProb
        (QProb.add y.toQProb (QProb.mul y.toQProb grid.regularError)) :=
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl y.toQProb) factorSum)
        (QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
          (QProb.add_congr (QProb.mul_one _) (QProb.equiv_refl _)))
    have excess : QProb.LE (QProb.mul y.toQProb grid.regularError) grid.error :=
      QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
        (QProb.mul_le_mul yBound (QProb.le_refl _))) grid.regular_le_error
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) spread compared)
      (QProb.add_le_add (QProb.le_refl _) excess)
  · have last : bin.val = grid.count := by have := bin.isLt; omega
    have bound := left.1
    rw [last] at bound
    have onlyTail := QProb.le_trans bound (QProb.le_trans (grid.tail_edge_le multiple positive) grid.tail_le_error)
    have pad : QProb.Equiv (QProb.add QProb.zero grid.error) grid.error :=
      QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)
    exact QProb.le_trans onlyTail (QProb.le_congr pad (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.zero_le _) (QProb.le_refl _)))

end Grid
end Thesis.Probability.RelativeLogBins
