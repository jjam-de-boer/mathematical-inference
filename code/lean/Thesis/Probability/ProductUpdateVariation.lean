import Thesis.Probability.TicketLogScore

/-!
Product-marginal updates force a vanishing four-cell first variation.
The four ratios in a product table can be any `a*b, a, b, 1`.
The corresponding zero variation makes the normalized slope additive
under multiplication, which invokes the established ticket-log theorem.
-/

namespace Thesis.Probability.ProductUpdateVariation
open ExactLog

def two : PositiveRatio := PositiveRatio.ofNat 2 (by decide)

def ProductStationary (slope : PositiveRatio → ExactLog) : Prop :=
  ∀ a b, Equiv (add (slope (a.mul b)) (slope PositiveRatio.one)) (add (slope a) (slope b))

/-- The order on the centered slopes is explicit regularity. Their value
at two fixes the positive scale, and centering at one fixes an affine
term that does not alter any normalized probability-table objective. -/
theorem normalized_slope_is_log (slope : PositiveRatio → ExactLog)
    (orders : ∀ a b, LE (slope a) (slope b) ↔ PositiveRatio.LE a b)
    (origin : Equiv (slope PositiveRatio.one) zero)
    (unit : Equiv (slope two) (log two))
    (stationary : ProductStationary slope) :
    ∀ a, Equiv (slope a) (log a) := by
  let S : CalibratedTicketScore := {
    score := slope
    orders := orders
    certain := origin
    oneBit := unit
    independent := fun a b => by
      have centered := add_congr (equiv_refl (slope (a.mul b))) (equiv_symm origin)
      rw [add_zero] at centered
      exact equiv_trans centered (stationary a b)
  }
  exact S.logarithm_forced

end Thesis.Probability.ProductUpdateVariation
