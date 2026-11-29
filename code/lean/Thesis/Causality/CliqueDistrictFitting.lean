import Thesis.Causality.CliqueDistrictPrefix
import Thesis.Probability.FiniteProductResponse

namespace Thesis.Causality.CliqueDistrictPartition

open Probability

/-!
# Exact observational fitting by district-local linear equations

When a prefix adds one observed node, only its owner's rectangle factor
changes. Cross-multiply that local change against the two consecutive
observed prefix masses. Each equation uses one district's weights and
fixed observed coefficients.

A matching law satisfies every equation. Conversely begin with the
certain empty prefix and recover successive prefix masses. If the
observed predecessor is positive, cancel it. If it is null, both laws'
successor events are null by inclusion. In particular the reconstruction
checks the entire observed law without filling any unsupported conditional.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}
variable (districts : CliqueDistrictPartition graph)

def districtPrefixMass (laws : districts.ResponseLaws) (reference : S.Assignment) (length : Nat)
    (root : Fin districts.rootCount) : QProb :=
  (laws root).probVal (districts.districtPrefixEvent reference length root)

/-- This equality is linear in the masses of the indicated district
response law, including when the coefficient on either side vanishes. -/
def prefixRow (laws : districts.ResponseLaws) (observed : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (node : Fin S.count) : Prop :=
  let root := districts.childRoot node
  QProb.Equiv
    (QProb.mul (districts.districtPrefixMass laws reference (node.val + 1) root)
      (observed.probVal (prefixEvent reference node.val)))
    (QProb.mul (districts.districtPrefixMass laws reference node.val root)
      (observed.probVal (prefixEvent reference (node.val + 1))))

private theorem other_prefix_unchanged (reference : S.Assignment) (node : Fin S.count)
    (root : Fin districts.rootCount) (other : root ≠ districts.childRoot node) :
    districts.districtPrefixEvent reference (node.val + 1) root =
      districts.districtPrefixEvent reference node.val root := by
  funext table
  apply Bool.eq_iff_iff.mpr
  rw [districts.districtPrefixEvent_exact, districts.districtPrefixEvent_exact]
  constructor
  · intro newer child earlier owned
    exact newer child (Nat.lt_succ_of_lt earlier) owned
  · intro older child earlier owned
    have different : child.val ≠ node.val := by
      intro sameCode
      have sameNode : child = node := Fin.eq_of_val_eq sameCode
      subst child
      exact other owned.symm
    exact older child (by omega) owned

private theorem qProduct_split (values : Fin n → QProb) (chosen : Fin n) :
    QProb.Equiv (FiniteProduct.qProduct n values)
      (QProb.mul (values chosen)
        (FiniteProduct.qProduct n (fun i => if i = chosen then QProb.one else values i))) := by
  let selected := fun i => if i = chosen then values chosen else QProb.one
  let rest := fun i => if i = chosen then QProb.one else values i
  have pointwise : QProb.Equiv (FiniteProduct.qProduct n values)
      (FiniteProduct.qProduct n (fun i => QProb.mul (selected i) (rest i))) := by
    apply FiniteProduct.qProduct_congr n
    intro i
    by_cases same : i = chosen
    · subst i
      simpa only [selected, rest, if_pos rfl] using QProb.equiv_symm (QProb.mul_one (values chosen))
    · simpa only [selected, rest, if_neg same] using QProb.equiv_symm (QProb.one_mul (values i))
  exact QProb.equiv_trans pointwise (QProb.equiv_trans (FiniteProduct.qProduct_pointwise_mul n selected rest)
    (QProb.mul_congr (FiniteProduct.qProduct_singleton n chosen _) (QProb.equiv_refl _)))

private theorem mul_swap (a b c : QProb) :
    QProb.Equiv (QProb.mul a (QProb.mul b c)) (QProb.mul b (QProb.mul a c)) :=
  QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc a b c))
    (QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm a b) (QProb.equiv_refl _)) (QProb.mul_assoc b a c))

private theorem cancel_positive (scale left right : QProb) (positive : 0 < scale.num)
    (equal : QProb.Equiv (QProb.mul scale left) (QProb.mul scale right)) : QProb.Equiv left right := by
  change scale.num * left.num * (scale.den * right.den) =
    scale.num * right.num * (scale.den * left.den) at equal
  change left.num * right.den = right.num * left.den
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos positive scale.den_pos)
  calc
    _ = scale.num * left.num * (scale.den * right.den) := by ac_rfl
    _ = scale.num * right.num * (scale.den * left.den) := equal
    _ = _ := by ac_rfl

private def otherFactors (laws : districts.ResponseLaws) (reference : S.Assignment) (node : Fin S.count) :
    QProb :=
  FiniteProduct.qProduct districts.rootCount (fun root =>
    if root = districts.childRoot node then QProb.one else districts.districtPrefixMass laws reference node.val root)

private theorem before_product (laws : districts.ResponseLaws) (reference : S.Assignment) (node : Fin S.count) :
    QProb.Equiv ((districts.responseModel laws).observationalValue (prefixEvent reference node.val))
      (QProb.mul (districts.districtPrefixMass laws reference node.val (districts.childRoot node))
        (districts.otherFactors laws reference node)) :=
  QProb.equiv_trans (districts.responsePrefix_factorization laws reference node.val)
    (qProduct_split _ (districts.childRoot node))

private theorem after_product (laws : districts.ResponseLaws) (reference : S.Assignment) (node : Fin S.count) :
    QProb.Equiv ((districts.responseModel laws).observationalValue (prefixEvent reference (node.val + 1)))
      (QProb.mul (districts.districtPrefixMass laws reference (node.val + 1) (districts.childRoot node))
        (districts.otherFactors laws reference node)) := by
  refine QProb.equiv_trans (districts.responsePrefix_factorization laws reference (node.val + 1))
    (QProb.equiv_trans (qProduct_split _ (districts.childRoot node)) ?_)
  apply QProb.mul_congr (QProb.equiv_refl _)
  apply FiniteProduct.qProduct_congr districts.rootCount
  intro root
  by_cases selected : root = districts.childRoot node
  · simp only [if_pos selected]
    exact QProb.equiv_refl _
  · simp only [if_neg selected, districtPrefixMass, districts.other_prefix_unchanged reference node root selected]
    exact QProb.equiv_refl _

private theorem prefix_succ_zero (record : FiniteProbRecord S.Assignment) (reference : S.Assignment)
    (length : Nat) (zero : (record.probVal (prefixEvent reference length)).num = 0) :
    (record.probVal (prefixEvent reference (length + 1))).num = 0 := by
  have le : (record.probVal (prefixEvent reference (length + 1))).num ≤
      (record.probVal (prefixEvent reference length)).num :=
    FiniteProbRecord.eventMass_mono record.atoms _ _ (fun actual selected =>
      (prefixEvent_exact reference actual length).mpr fun node earlier =>
        (prefixEvent_exact reference actual (length + 1)).mp selected node (Nat.lt_succ_of_lt earlier))
  exact Nat.eq_zero_of_le_zero (zero ▸ le)

private theorem prefix_zero (reference : S.Assignment) : prefixEvent reference 0 = topEvent := by
  funext actual
  exact (prefixEvent_exact reference actual 0).mpr fun _ earlier => False.elim (Nat.not_lt_zero _ earlier)

private theorem prefix_full (reference : S.Assignment) :
    prefixEvent reference S.count = FiniteProbRecord.singletonEvent reference := by
  funext actual
  apply Bool.eq_iff_iff.mpr
  rw [prefixEvent_exact]
  constructor
  · intro fits
    exact decide_eq_true (funext fun node => fits node node.isLt)
  · intro accepted node _
    exact congrFun (of_decide_eq_true accepted) node

private theorem row_of_fit (laws : districts.ResponseLaws) (observed : FiniteProbRecord S.Assignment)
    (fits : ∀ event, QProb.Equiv ((districts.responseModel laws).observationalValue event) (observed.probVal event))
    (reference : S.Assignment) (node : Fin S.count) :
    districts.prefixRow laws observed reference node := by
  let before := districts.districtPrefixMass laws reference node.val (districts.childRoot node)
  let after := districts.districtPrefixMass laws reference (node.val + 1) (districts.childRoot node)
  let rest := districts.otherFactors laws reference node
  have prev := QProb.equiv_trans (QProb.equiv_symm (fits _)) (districts.before_product laws reference node)
  have next := QProb.equiv_trans (QProb.equiv_symm (fits _)) (districts.after_product laws reference node)
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl after) prev)
    (QProb.equiv_trans (mul_swap after before rest)
      (QProb.mul_congr (QProb.equiv_refl before) (QProb.equiv_symm next)))

private theorem next_fit (laws : districts.ResponseLaws) (observed : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (node : Fin S.count)
    (previous : QProb.Equiv ((districts.responseModel laws).observationalValue (prefixEvent reference node.val))
      (observed.probVal (prefixEvent reference node.val)))
    (row : districts.prefixRow laws observed reference node) :
    QProb.Equiv ((districts.responseModel laws).observationalValue (prefixEvent reference (node.val + 1)))
      (observed.probVal (prefixEvent reference (node.val + 1))) := by
  let refPrev := observed.probVal (prefixEvent reference node.val)
  let refNext := observed.probVal (prefixEvent reference (node.val + 1))
  let record := (districts.responseModel laws).observationalDist
  let genNext := record.probVal (prefixEvent reference (node.val + 1))
  by_cases zero : refPrev.num = 0
  · have oldZero : (record.probVal (prefixEvent reference node.val)).num = 0 :=
      (QProb.equiv_num_zero_iff previous).mpr zero
    have l := prefix_succ_zero record reference node.val oldZero
    have r := prefix_succ_zero observed reference node.val zero
    change genNext.num * refNext.den = refNext.num * genNext.den
    change genNext.num = 0 at l
    change refNext.num = 0 at r
    rw [l, r, Nat.zero_mul, Nat.zero_mul]
  · apply cancel_positive refPrev genNext refNext (Nat.pos_of_ne_zero zero)
    let before := districts.districtPrefixMass laws reference node.val (districts.childRoot node)
    let after := districts.districtPrefixMass laws reference (node.val + 1) (districts.childRoot node)
    let rest := districts.otherFactors laws reference node
    have beforeMatches := QProb.equiv_trans (QProb.equiv_symm (districts.before_product laws reference node)) previous
    have withAfter := QProb.mul_congr (QProb.equiv_refl refPrev) (districts.after_product laws reference node)
    have reordered := QProb.equiv_trans (mul_swap refPrev after rest)
      (QProb.equiv_symm (QProb.mul_assoc after refPrev rest))
    have applied := QProb.mul_congr row (QProb.equiv_refl rest)
    have reassociated := QProb.equiv_trans (QProb.mul_assoc before refNext rest) (mul_swap before refNext rest)
    exact QProb.equiv_trans withAfter (QProb.equiv_trans reordered
      (QProb.equiv_trans applied (QProb.equiv_trans reassociated
        (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl refNext) beforeMatches) (QProb.mul_comm _ _)))))

/-- The district-local rows characterize the whole observed law, without
any strict-positivity condition on the observed or district laws. -/
theorem observationalFit_iff_prefixRows (laws : districts.ResponseLaws) (observed : FiniteProbRecord S.Assignment) :
    (∀ event, QProb.Equiv ((districts.responseModel laws).observationalValue event) (observed.probVal event)) ↔
      ∀ reference node, districts.prefixRow laws observed reference node := by
  constructor
  · exact districts.row_of_fit laws observed
  · intro rows event
    let generated := (districts.responseModel laws).observationalDist
    change QProb.Equiv (generated.probVal event) (observed.probVal event)
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ S.assignmentEnumeration
      S.assignmentEnumeration_nodup S.assignmentEnumeration_complete _ event
    intro reference
    have prefixes : ∀ length, length ≤ S.count →
        QProb.Equiv (generated.probVal (prefixEvent reference length)) (observed.probVal (prefixEvent reference length)) := by
      intro length
      induction length with
      | zero =>
          intro _
          rw [prefix_zero]
          exact QProb.equiv_trans generated.normalization (QProb.equiv_symm observed.normalization)
      | succ length ih =>
          intro bounded
          let node : Fin S.count := ⟨length, Nat.lt_of_succ_le bounded⟩
          exact districts.next_fit laws observed reference node (ih (Nat.le_of_lt node.isLt)) (rows reference node)
    rw [← prefix_full reference]
    exact prefixes S.count (Nat.le_refl _)

end Thesis.Causality.CliqueDistrictPartition
