import Thesis.Probability.Distros.RecordDescriptionEntropy
import Thesis.Probability.ExactLogSeparation
import Thesis.Probability.FiniteAMGM

/-!
# Shannon grouping from ordered records

**Question.** How does the bit rate for distinguishing records change when
we describe the group of each label before describing the label itself?

**Domain.** Finite lists of rational branch masses and finite conditional
laws. A common histogram presents the whole choice, including zero groups.

**Transformations and composition.** Repeating every count by the same
factor preserves the law and the proportion of positions in each group.
The exact finite record identity applies at every such repetition.

**Relations.** A common error bound lets the grouped and ungrouped record
rates approach their entropy values together. The resulting grouping law
uses the proportion of record positions in each group as its weight.

**Calibration.** A doubling of the number of records costs one bit.
-/

namespace Thesis.Probability.Distros
open ExactLog

private theorem sum_groups (groups : List (List Nat)) :
    (groups.map List.sum).sum = groups.flatten.sum := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.sum_append_nat, ih]

private def histogramEntropy (counts : List Nat) : ExactLog :=
  if live : 0 < counts.sum then
    (ProbabilityVector.ofCounts counts counts.sum live rfl).entropy
  else zero

private theorem sum_mono (entries : List A) {f g : A → ExactLog}
    (order : ∀ a ∈ entries, LE (f a) (g a)) :
    LE (listSum (entries.map f)) (listSum (entries.map g)) := by
  induction entries with
  | nil => exact le_refl _
  | cons head tail ih =>
      exact add_le_add (order head (List.mem_cons_self ..))
        (ih fun a member => order a (List.mem_cons_of_mem _ member))

private theorem weighted_constant (groups : List (List Nat)) (live : 0 < groups.flatten.sum)
    (value : ExactLog) :
    Equiv (listSum (groups.map fun group => scaleRatio ⟨group.sum, groups.flatten.sum, live⟩ value))
      value := by
  let weight := fun (group : List Nat) => (⟨group.sum, groups.flatten.sum, live⟩ : QProb)
  have normalized : QProb.Equiv (QProb.listSum (groups.map weight)) QProb.one := by
    have same := (ProbabilityVector.ofCounts (groups.map List.sum) _ live (sum_groups groups)).normalized
    simpa only [ProbabilityVector.ofCounts, List.map_map, Function.comp_apply, weight] using same
  have combined := listSum_scaleRatio_weights (groups.map weight) value
  rw [List.map_map] at combined
  exact equiv_trans combined (equiv_trans (scaleRatio_weight_congr normalized value)
    (by rw [scaleRatio_one]; exact equiv_refl _))

private theorem repeated_group_rate (groups : List (List Nat)) (live : 0 < groups.flatten.sum)
    (r : Nat) (rLive : 0 < r) :
    let rate := fun (counts : List Nat) => recordedRate (counts.map (r * ·))
    Equiv (rate groups.flatten) (add (rate (groups.map List.sum))
      (listSum (groups.map fun group => scaleRatio ⟨group.sum, groups.flatten.sum, live⟩ (rate group)))) := by
  let repeated := groups.map (fun group => group.map (r * ·))
  have flatten : repeated.flatten = groups.flatten.map (r * ·) := (List.map_flatten (f := (r * ·))).symm
  have totals : repeated.map List.sum = (groups.map List.sum).map (r * ·) := by
    simp only [repeated, List.map_map]
    apply List.map_congr_left
    intro group _
    exact FiniteAMGM.sum_scale group r
  have repeatedLive : 0 < repeated.flatten.sum := by
    rw [flatten, FiniteAMGM.sum_scale]
    exact Nat.mul_pos rLive live
  have identity := recordedRate_grouped repeated repeatedLive
  have start : Equiv (recordedRate (groups.flatten.map (r * ·))) (recordedRate repeated.flatten) := by
    rw [← flatten]
    exact equiv_refl _
  refine equiv_trans start (equiv_trans identity (add_congr (by rw [totals]; exact equiv_refl _) ?_))
  simp only [repeated, List.map_map]
  apply listSum_map_congr
  intro group _
  apply scaleRatio_weight_congr
  simp only [QProb.Equiv, FiniteAMGM.sum_scale]
  rw [flatten, FiniteAMGM.sum_scale]
  ac_rfl

private theorem close_to_same_rate (x y : ExactLog)
    (bounds : ∀ (n : Nat) (positive : 0 < n), ∃ rate,
      let error := ofSignedRatio ⟨1, n, positive⟩
      LE rate x ∧ LE x (add rate error) ∧ LE rate y ∧ LE y (add rate error)) :
    Equiv x y := by
  have direction (first second : ExactLog)
      (close : ∀ (n : Nat) (positive : 0 < n), ∃ rate,
        LE rate second ∧ LE first (add rate (ofSignedRatio ⟨1, n, positive⟩))) : LE first second := by
    apply le_of_multiples_le_add_one
    intro n
    cases n with
    | zero =>
        have bitNonnegative : LE zero (log (PositiveRatio.ofNat 2 (by decide))) := by decide +kernel
        exact (le_congr (equiv_symm (scaleNat_zero _))
          (add_congr (equiv_symm (scaleNat_zero _)) (equiv_refl _))).mp (by rwa [zero_add])
    | succ n =>
        let error := ofSignedRatio ⟨1, n + 1, Nat.succ_pos n⟩
        obtain ⟨rate, low, high⟩ := close (n + 1) (Nat.succ_pos n)
        have closeBy : LE first (add second error) := le_trans high (add_le_add low (le_refl _))
        have amplified := (scaleNat_le_scaleNat_iff (n + 1) (Nat.succ_pos n) _ _).mpr closeBy
        rw [scaleNat_add] at amplified
        exact (le_congr (equiv_refl _) (add_congr (equiv_refl _) (scaleNat_degree error))).mp amplified
  apply (equiv_iff_le _ _).mpr
  exact ⟨direction x y (fun n positive => by
    obtain ⟨rate, _, high, low, _⟩ := bounds n positive
    exact ⟨rate, low, high⟩), direction y x (fun n positive => by
    obtain ⟨rate, low, _, _, high⟩ := bounds n positive
    exact ⟨rate, low, high⟩)⟩

/-- Counting ordered records gives Shannon grouping for a histogram cut into
groups. The same repetition preserves the common word-count identity while
shrinking the errors for the full, coarse, and internal descriptions. -/
private theorem histogram_entropy_grouping (groups : List (List Nat)) (live : 0 < groups.flatten.sum) :
    Equiv (histogramEntropy groups.flatten)
      (add (histogramEntropy (groups.map List.sum))
        (listSum (groups.map fun group =>
          scaleRatio ⟨group.sum, groups.flatten.sum, live⟩ (histogramEntropy group)))) := by
  apply close_to_same_rate
  intro n positive
  let precision := 2 * n
  have precisionLive : 0 < precision := Nat.mul_pos (by decide) positive
  let error := ofSignedRatio ⟨1, precision, precisionLive⟩
  let envelope := groups.flatten ++ groups.map List.sum
  let r := descriptionRepetitions envelope precision
  have rLive : 0 < r := Nat.pow_pos (by decide)
  let rate := fun (counts : List Nat) => recordedRate (counts.map (r * ·))
  let weight := fun (group : List Nat) => (⟨group.sum, groups.flatten.sum, live⟩ : QProb)
  have estimates (counts : List Nat) (size : counts.length ≤ envelope.length)
      (total : counts.sum ≤ envelope.sum) :
      LE (rate counts) (histogramEntropy counts) ∧
        LE (histogramEntropy counts) (add (rate counts) error) := by
    by_cases supported : 0 < counts.sum
    · simpa only [histogramEntropy, dif_pos supported] using
        recordedRate_approximate counts envelope supported size total precision precisionLive
    · have empty := Nat.eq_zero_of_not_pos supported
      have noRecord : ¬ 0 < (counts.map (r * ·)).sum := by rw [FiniteAMGM.sum_scale, empty, Nat.mul_zero]; decide
      simp only [histogramEntropy, dif_neg supported, rate, recordedRate, dif_neg noRecord, zero_add]
      exact ⟨le_refl _, (ofSignedRatio_le_iff SignedRatio.zero _).mpr (by simp [SignedRatio.zero])⟩
  have fine := estimates groups.flatten
    (by simp [envelope]) (by simp [envelope])
  have coarse := estimates (groups.map List.sum)
    (by simp [envelope]) (by simp [envelope])
  have inside (group : List Nat) (member : group ∈ groups) := by
    have total : group.sum ≤ groups.flatten.sum := by
      rw [← sum_groups]
      exact natList_mem_le_sum _ _ (List.mem_map_of_mem member)
    exact estimates group
      (Nat.le_trans (List.infix_of_mem_flatten member).length_le (by simp [envelope]))
      (Nat.le_trans total (by simp [envelope]))
  let insideRate := listSum (groups.map fun group => scaleRatio (weight group) (rate group))
  let insideEntropy := listSum (groups.map fun group => scaleRatio (weight group) (histogramEntropy group))
  have insideLow : LE insideRate insideEntropy :=
    sum_mono groups (fun group member => scaleRatio_mono _ (inside group member).1)
  have insideHigh : LE insideEntropy (add insideRate error) := by
    have bound := sum_mono groups (fun group member => scaleRatio_mono (weight group) (inside group member).2)
    exact (le_congr (equiv_refl _) (equiv_trans
      (listSum_map_congr groups _ _ (fun group _ => scaleRatio_add_value (weight group) (rate group) error))
      (equiv_trans (listSum_map_add _ _ _)
        (add_congr (equiv_refl _) (weighted_constant groups live error))))).mp bound
  have same := repeated_group_rate groups live r rLive
  have twoErrors : Equiv (add error error) (ofSignedRatio ⟨1, n, positive⟩) := by
    refine equiv_trans (ofSignedRatio_add _ _) (ofSignedRatio_congr ?_)
    simp only [precision, SignedRatio.Equiv, SignedRatio.add, Int.natCast_mul, Int.one_mul]
    rw [← Int.two_mul]
    ac_rfl
  have wide : LE error (ofSignedRatio ⟨1, n, positive⟩) := by
    apply (ofSignedRatio_le_iff _ _).mpr
    simp only [precision, Int.one_mul, Int.natCast_mul]
    omega
  refine ⟨rate groups.flatten, fine.1, le_trans fine.2 (add_le_add (le_refl _) wide),
    (le_congr (equiv_symm same) (equiv_refl _)).mp (add_le_add coarse.1 insideLow), ?_⟩
  exact (le_congr (equiv_refl _) (equiv_trans (add_four _ _ _ _)
    (add_congr (equiv_symm same) twoErrors))).mp (add_le_add coarse.2 insideHigh)

private theorem product_positive (sizes : List Nat) (positive : ∀ size ∈ sizes, 0 < size) :
    0 < FiniteAMGM.product sizes := by
  induction sizes with
  | nil => decide
  | cons size rest ih =>
      exact Nat.mul_pos (positive size (List.mem_cons_self ..))
        (ih fun other member => positive other (List.mem_cons_of_mem _ member))

private theorem size_dvd_product (sizes : List Nat) (size : Nat) (member : size ∈ sizes) :
    size ∣ FiniteAMGM.product sizes := by
  induction sizes with
  | nil => simp at member
  | cons head rest ih =>
      rcases List.mem_cons.mp member with same | member
      · subst head
        exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih member) (Nat.dvd_mul_left _ _)

private theorem sameMasses_append {a b c d : List QProb}
    (first : ProbabilityVector.SameMasses a b) (second : ProbabilityVector.SameMasses c d) :
    ProbabilityVector.SameMasses (a ++ c) (b ++ d) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact second | exact False.elim first
  | cons head tail ih =>
      cases b with
      | nil => exact False.elim first
      | cons other rest => exact ⟨first.1, ih first.2⟩

private theorem sameMasses_flatMap (branches : List A) {f g : A → List QProb}
    (same : ∀ branch ∈ branches, ProbabilityVector.SameMasses (f branch) (g branch)) :
    ProbabilityVector.SameMasses (branches.flatMap f) (branches.flatMap g) := by
  induction branches with
  | nil => trivial
  | cons branch rest ih =>
      exact sameMasses_append (same branch (List.mem_cons_self ..))
        (ih fun other member => same other (List.mem_cons_of_mem _ member))

private theorem sameMasses_scale (p : QProb) {a b : List QProb}
    (same : ProbabilityVector.SameMasses a b) :
    ProbabilityVector.SameMasses (a.map (QProb.mul p)) (b.map (QProb.mul p)) := by
  induction a generalizing b with
  | nil => cases b <;> first | trivial | exact False.elim same
  | cons head tail ih =>
      cases b with
      | nil => exact False.elim same
      | cons other rest => exact ⟨QProb.mul_congr (QProb.equiv_refl p) same.1, ih same.2⟩

private theorem sum_sameMasses {a b : List QProb} (same : ProbabilityVector.SameMasses a b) :
    QProb.Equiv (QProb.listSum a) (QProb.listSum b) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact QProb.equiv_refl _ | exact False.elim same
  | cons head tail ih =>
      cases b with
      | nil => exact False.elim same
      | cons other rest => exact QProb.add_congr same.1 (ih same.2)

private theorem sameMasses_trans {a b c : List QProb}
    (first : ProbabilityVector.SameMasses a b) (second : ProbabilityVector.SameMasses b c) :
    ProbabilityVector.SameMasses a c := by
  induction a generalizing b c with
  | nil => cases b <;> first | exact second | exact False.elim first
  | cons head tail ih =>
      cases b with
      | nil => exact False.elim first
      | cons other rest =>
          cases c with
          | nil => exact False.elim second
          | cons last remaining => exact ⟨QProb.equiv_trans first.1 second.1, ih first.2 second.2⟩

/-- Every finite rational compound law obeys Shannon grouping by the
ordered-record construction. Clear denominators in one joint histogram,
then use the finite record identity with a shared repetition count.
The proof uses no entropy grouping axiom or pre-existing grouping law.
Zero-mass branches keep their labels and contribute zero internal bits. -/
theorem entropy_grouping_from_records (choice : ProbabilityVector.Compound) :
    Equiv choice.refined.entropy
      (add choice.outer.entropy (listSum (choice.branches.map
        (fun branch => scaleRatio branch.1 branch.2.entropy)))) := by
  let branchDen := fun branch : QProb × ProbabilityVector => branch.1.den * branch.2.countPresentation.den
  let sizes := choice.branches.map branchDen
  let den := FiniteAMGM.product sizes
  have denLive : 0 < den := product_positive sizes (by
    intro size member
    obtain ⟨branch, _, rfl⟩ := List.mem_map.mp member
    exact Nat.mul_pos branch.1.den_pos branch.2.countPresentation.den_pos)
  let scale := fun branch : QProb × ProbabilityVector => (den / branchDen branch) * branch.1.num
  let block := fun branch : QProb × ProbabilityVector => branch.2.countPresentation.counts.map (scale branch * ·)
  let groups := choice.branches.map block
  let mass := fun count => (⟨count, den, denLive⟩ : QProb)
  have blockSum (branch : QProb × ProbabilityVector) :
      (block branch).sum = scale branch * branch.2.countPresentation.den := by
    simp only [block, FiniteAMGM.sum_scale, ProbabilityVector.CountPresentation.mass]
  have weight (branch : QProb × ProbabilityVector) (member : branch ∈ choice.branches) :
      QProb.Equiv (mass (block branch).sum) branch.1 := by
    have divides := size_dvd_product sizes (branchDen branch) (List.mem_map_of_mem member)
    change (block branch).sum * branch.1.den = branch.1.num * den
    rw [blockSum]
    calc
      _ = branch.1.num * ((den / branchDen branch) * branchDen branch) := by
        dsimp only [scale, branchDen]
        ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel divides]
  have groupTotal : groups.flatten.sum = den := by
    have summed := sum_sameMasses (ProbabilityVector.sameMasses_map choice.branches
      (fun branch => mass (block branch).sum) Prod.fst weight)
    have normalized : QProb.Equiv (QProb.listSum ((groups.map List.sum).map mass)) QProb.one := by
      simpa only [groups, List.map_map, Function.comp_apply] using QProb.equiv_trans summed choice.normalized
    have common := QProb.listSum_mk_same_den den denLive (groups.map List.sum)
    have eq := QProb.equiv_trans (QProb.equiv_symm common) normalized
    simpa only [QProb.Equiv, QProb.one, Nat.mul_one, Nat.one_mul, sum_groups] using eq
  have live : 0 < groups.flatten.sum := groupTotal ▸ denLive
  have groupWeight (branch : QProb × ProbabilityVector) (member : branch ∈ choice.branches) :
      QProb.Equiv ⟨(block branch).sum, groups.flatten.sum, live⟩ branch.1 := by
    simpa only [QProb.Equiv, groupTotal, mass] using weight branch member
  have coarse : Equiv (histogramEntropy (groups.map List.sum)) choice.outer.entropy := by
    have total : (groups.map List.sum).sum = den := (sum_groups groups).trans groupTotal
    have supported : 0 < (groups.map List.sum).sum := total ▸ denLive
    rw [histogramEntropy, dif_pos supported]
    apply ProbabilityVector.entropy_congr
    change ProbabilityVector.SameMasses ((groups.map List.sum).map fun count => ⟨count, _, supported⟩)
      (choice.branches.map Prod.fst)
    simp only [groups, List.map_map]
    apply ProbabilityVector.sameMasses_map
    intro branch member
    change (block branch).sum * branch.1.den =
      branch.1.num * (choice.branches.map (List.sum ∘ block)).sum
    have total' : (choice.branches.map (List.sum ∘ block)).sum = den := by
      simpa only [groups, List.map_map] using total
    rw [total']
    exact weight branch member
  have refined : Equiv (histogramEntropy groups.flatten) choice.refined.entropy := by
    rw [histogramEntropy, dif_pos live]
    apply ProbabilityVector.entropy_congr
    change ProbabilityVector.SameMasses (groups.flatten.map fun count => ⟨count, _, live⟩)
      (choice.branches.flatMap fun branch => branch.2.masses.map (QProb.mul branch.1))
    rw [List.map_flatten]
    simp only [groups, List.map_map, ← List.flatMap_def]
    apply sameMasses_flatMap
    intro branch member
    let inner := branch.2.countPresentation
    refine sameMasses_trans ?_ (sameMasses_scale branch.1 inner.represents)
    change ProbabilityVector.SameMasses
      ((inner.counts.map (scale branch * ·)).map fun count => ⟨count, groups.flatten.sum, live⟩)
      ((inner.counts.map fun count => (⟨count, inner.den, inner.den_pos⟩ : QProb)).map (QProb.mul branch.1))
    rw [List.map_map, List.map_map]
    apply ProbabilityVector.sameMasses_map
    intro count _
    refine QProb.equiv_trans ?_ (QProb.mul_congr (groupWeight branch member) (QProb.equiv_refl _))
    change (scale branch * count) * (groups.flatten.sum * inner.den) =
      ((block branch).sum * count) * groups.flatten.sum
    rw [blockSum]
    change (scale branch * count) * (groups.flatten.sum * inner.den) =
      (scale branch * inner.den * count) * groups.flatten.sum
    ac_rfl
  have inside : Equiv
      (listSum (groups.map fun group => scaleRatio ⟨group.sum, groups.flatten.sum, live⟩ (histogramEntropy group)))
      (listSum (choice.branches.map fun branch => scaleRatio branch.1 branch.2.entropy)) := by
    simp only [groups, List.map_map]
    apply listSum_map_congr
    intro branch member
    have same := groupWeight branch member
    refine equiv_trans (scaleRatio_weight_congr same _) ?_
    by_cases supported : 0 < (block branch).sum
    · apply scaleRatio_value_congr
      rw [histogramEntropy, dif_pos supported]
      apply ProbabilityVector.entropy_congr
      let inner := branch.2.countPresentation
      refine sameMasses_trans ?_ inner.represents
      change ProbabilityVector.SameMasses
        ((inner.counts.map (scale branch * ·)).map fun count => ⟨count, (block branch).sum, supported⟩)
        (inner.counts.map fun count => ⟨count, inner.den, inner.den_pos⟩)
      rw [List.map_map]
      apply ProbabilityVector.sameMasses_map
      intro count _
      change (scale branch * count) * inner.den = count * (block branch).sum
      rw [blockSum]
      change (scale branch * count) * inner.den = count * (scale branch * inner.den)
      ac_rfl
    · have zeroWeight : QProb.Equiv branch.1 QProb.zero := by
        have empty := Nat.eq_zero_of_not_pos supported
        have absent := (QProb.equiv_num_zero_iff same).mp empty
        simp only [QProb.Equiv, QProb.zero, absent, Nat.zero_mul]
      exact equiv_trans (scaleRatio_weight_congr zeroWeight _) (equiv_trans
        (scaleRatio_zero_weight _) (equiv_symm (equiv_trans
          (scaleRatio_weight_congr zeroWeight _) (scaleRatio_zero_weight _))))
  exact equiv_trans (equiv_symm refined) (equiv_trans (histogram_entropy_grouping groups live)
    (add_congr coarse inside))

end Thesis.Probability.Distros
