import Thesis.Probability.Distros.EntropyConcavity
import Thesis.Probability.FiniteRecordConsistencyBounds

/-!
# Entropy bounds under evidence-reweighted mixtures

A joint mixture uses the original branch weights. After conditioning,
a branch is weighted by its prior weight times its own evidence
probability. A zero posterior weight contributes nothing. In
particular, a branch with zero evidence needs no conditional law.
When both posterior weights are positive, Shannon concavity lets a
minimum descend to a supported branch.

These are laws of finite records and their deterministic readouts.
They apply within independent district products when all other
districts are held fixed and one district varies along a mixture.
-/

namespace Thesis.Probability.FiniteProbRecord

/-- A natural weight with both component denominators cleared. The
two branch weights share a denominator, which cancels on conditioning. -/
def posteriorWeight (own other : FiniteProbRecord A) (prior : Nat) (evidence : Event A) : Nat :=
  (prior * other.den) * eventMass own.atoms evidence

private theorem posterior_total (first second : FiniteProbRecord A) (a b : Nat)
    (weights : 0 < a + b) (evidence : Event A) :
    eventMass (first.mixture second a b weights).atoms evidence =
      first.posteriorWeight second a evidence + second.posteriorWeight first b evidence :=
  first.mixture_eventMass second a b weights evidence

/-- A nonzero posterior weight proves that the component's evidence
is positive, even if its raw probability record contains zero-weight atoms. -/
theorem supported_of_posteriorWeight {own other : FiniteProbRecord A} {prior : Nat} {evidence : Event A}
    (positive : 0 < own.posteriorWeight other prior evidence) : own.EventPositive evidence :=
  Nat.pos_of_mul_pos_left positive

private theorem joint_mass_zero_of_post_zero {own other : FiniteProbRecord A} {prior : Nat} {evidence : Event A}
    (vanished : own.posteriorWeight other prior evidence = 0) (event : Event A) :
    (prior * other.den) * eventMass own.atoms (fun x => evidence x && event x) = 0 := by
  have monotone := eventMass_mono own.atoms (fun x => evidence x && event x) evidence
    (fun x both => (Bool.and_eq_true_iff.mp both).1)
  apply Nat.eq_zero_of_le_zero
  have bound := Nat.mul_le_mul_left (prior * other.den) monotone
  rwa [show (prior * other.den) * eventMass own.atoms evidence = 0 from vanished] at bound

/-- When both components have evidence, the whole conditional law is
exactly their mixture with the evidence-reweighted ticket counts. The
algebra also allows a zero prior weight. -/
theorem conditionOn_mixture_both (first second : FiniteProbRecord A) (a b : Nat)
    (weights : 0 < a + b) (evidence : Event A)
    (both : (first.mixture second a b weights).EventPositive evidence)
    (left : first.EventPositive evidence) (right : second.EventPositive evidence)
    (event : Event A) :
    let l := first.posteriorWeight second a evidence
    let r := second.posteriorWeight first b evidence
    let posterior : 0 < l + r := first.posterior_total second a b weights evidence ▸ both
    QProb.Equiv (((first.mixture second a b weights).conditionOn evidence both).probVal event)
      ((((first.conditionOn evidence left).mixture (second.conditionOn evidence right) l r posterior)).probVal event) := by
  dsimp only
  refine QProb.equiv_trans ((first.mixture second a b weights).conditionOn_probVal evidence event both) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    ((first.conditionOn evidence left).mixture_probVal (second.conditionOn evidence right)
      (first.posteriorWeight second a evidence) (second.posteriorWeight first b evidence) _ event))
  simp only [QProb.Equiv, QProb.div, QProb.weightedPair, probVal]
  rw [first.mixture_eventMass second a b weights (fun x => evidence x && event x),
    first.mixture_eventMass second a b weights evidence]
  simp only [conditionOn, eventMass_filter_event, posteriorWeight, mixture, Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- If the second posterior weight vanishes, only the first
conditional law is needed. This covers either zero prior weight or
zero evidence in the second component. -/
theorem conditionOn_mixture_left (first second : FiniteProbRecord A) (a b : Nat)
    (weights : 0 < a + b) (evidence : Event A)
    (both : (first.mixture second a b weights).EventPositive evidence)
    (left : first.EventPositive evidence)
    (rightNull : second.posteriorWeight first b evidence = 0) (event : Event A) :
    QProb.Equiv (((first.mixture second a b weights).conditionOn evidence both).probVal event)
      ((first.conditionOn evidence left).probVal event) := by
  simp only [QProb.Equiv, probVal, conditionOn, eventMass_filter_event]
  rw [first.mixture_eventMass, first.posterior_total, rightNull, Nat.add_zero,
    joint_mass_zero_of_post_zero rightNull event, Nat.add_zero]
  unfold posteriorWeight
  ac_rfl

/-- The symmetric one-supported-component case. -/
theorem conditionOn_mixture_right (first second : FiniteProbRecord A) (a b : Nat)
    (weights : 0 < a + b) (evidence : Event A)
    (both : (first.mixture second a b weights).EventPositive evidence)
    (right : second.EventPositive evidence)
    (leftNull : first.posteriorWeight second a evidence = 0) (event : Event A) :
    QProb.Equiv (((first.mixture second a b weights).conditionOn evidence both).probVal event)
      ((second.conditionOn evidence right).probVal event) := by
  simp only [QProb.Equiv, probVal, conditionOn, eventMass_filter_event]
  rw [first.mixture_eventMass, first.posterior_total, leftNull, Nat.zero_add,
    joint_mass_zero_of_post_zero leftNull event, Nat.zero_add]
  unfold posteriorWeight
  ac_rfl

end Thesis.Probability.FiniteProbRecord

namespace Thesis.Probability.Distros

open FiniteProbRecord

/-- The output of conditioning on one fixed supported event, then
applying a declared readout. -/
def conditionalReadout (source : FiniteProbRecord A) (evidence : Event A)
    (positive : source.EventPositive evidence) (readout : A → B) : Distro B :=
  ⟨(source.conditionOn evidence positive).map readout⟩

private def completeSupport (law : Distro B) (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) :
    law.AlmostSurely (fun x => x ∈ grid.cells) :=
  fun atom _ _ => complete atom.1

def conditionalReadoutEntropy [DecidableEq B] (source : FiniteProbRecord A) (evidence : Event A)
    (positive : source.EventPositive evidence) (readout : A → B) (grid : EntropyGrid B)
    (complete : ∀ x, x ∈ grid.cells) : ExactLog :=
  (conditionalReadout source evidence positive readout).entropy grid (completeSupport _ grid complete)

/-- The conditional readout depends on the law of the full record,
including its evidence and joint events. Atom splitting and explicit
zero weights can be carried through any representation change. -/
theorem conditionalReadoutEntropy_sameLaw [DecidableEq B] {first second : FiniteProbRecord A}
    (same : (⟨first⟩ : Distro A).SameLaw ⟨second⟩) (evidence : Event A)
    (left : first.EventPositive evidence) (right : second.EventPositive evidence)
    (readout : A → B) (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) :
    ExactLog.Equiv (conditionalReadoutEntropy first evidence left readout grid complete)
      (conditionalReadoutEntropy second evidence right readout grid complete) := by
  apply Distro.entropy_sameLaw _ grid (completeSupport _ grid complete) (completeSupport _ grid complete)
  intro query
  let event := fun x => query (readout x)
  exact QProb.equiv_trans ((first.conditionOn evidence left).map_probVal readout query)
    (QProb.equiv_trans (first.conditionOn_probVal evidence event left)
      (QProb.equiv_trans (QProb.div_congr (same (fun x => evidence x && event x)) (same evidence) left right)
        (QProb.equiv_symm (QProb.equiv_trans ((second.conditionOn evidence right).map_probVal readout query)
          (second.conditionOn_probVal evidence event right)))))

private theorem entropy_mixture_lower [DecidableEq B] (first second : Distro B)
    (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) (left right : Nat)
    (positive : 0 < left + right) (leftPositive : 0 < left) (rightPositive : 0 < right)
    (lower : ExactLog) (firstBound : ExactLog.LE lower (first.entropy grid (completeSupport _ grid complete)))
    (secondBound : ExactLog.LE lower (second.entropy grid (completeSupport _ grid complete))) :
    ExactLog.LE lower ((first.mixture second left right positive).entropy grid (completeSupport _ grid complete)) := by
  let l : QProb := ⟨left, left + right, positive⟩
  let r : QProb := ⟨right, left + right, positive⟩
  have sumsToOne : QProb.Equiv (QProb.add l r) QProb.one := by
    change (left * (left + right) + right * (left + right)) * 1 = 1 * ((left + right) * (left + right))
    rw [← Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have combined := ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight l r lower))
    (ExactLog.scaleRatio_weight_congr sumsToOne lower)
  rw [ExactLog.scaleRatio_one] at combined
  exact ExactLog.le_trans
    ((ExactLog.le_congr combined (ExactLog.equiv_refl _)).mp
      (ExactLog.add_le_add (ExactLog.scaleRatio_mono l firstBound) (ExactLog.scaleRatio_mono r secondBound)))
    (first.entropy_mixture_comparison second grid (completeSupport _ grid complete) (completeSupport _ grid complete)
      left right positive leftPositive rightPositive).1

/-- A supported binary mixture has a supported component whose readout
entropy is no larger. In the case of one vanished posterior branch,
this conclusion is equality of the whole conditional outcome laws.
The result makes no assertion about an unsupported mixture. -/
theorem conditional_entropy_mixture_lower [DecidableEq B] (first second : FiniteProbRecord A)
    (a b : Nat) (weights : 0 < a + b) (evidence : Event A)
    (positive : (first.mixture second a b weights).EventPositive evidence)
    (readout : A → B) (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) :
    let h := conditionalReadoutEntropy (first.mixture second a b weights) evidence positive readout grid complete
    (∃ left, ExactLog.LE (conditionalReadoutEntropy first evidence left readout grid complete) h) ∨
    (∃ right, ExactLog.LE (conditionalReadoutEntropy second evidence right readout grid complete) h) := by
  let l := first.posteriorWeight second a evidence
  let r := second.posteriorWeight first b evidence
  let mixed := conditionalReadout (first.mixture second a b weights) evidence positive readout
  have total : 0 < l + r := first.posterior_total second a b weights evidence ▸ positive
  by_cases leftPositive : 0 < l
  · have left := supported_of_posteriorWeight leftPositive
    by_cases rightPositive : 0 < r
    · have right := supported_of_posteriorWeight rightPositive
      let firstLaw := conditionalReadout first evidence left readout
      let secondLaw := conditionalReadout second evidence right readout
      have same : mixed.SameLaw (firstLaw.mixture secondLaw l r total) := by
        intro event
        refine QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _) ?_
        refine QProb.equiv_trans (first.conditionOn_mixture_both second a b weights evidence positive left right _) ?_
        refine QProb.equiv_trans (FiniteProbRecord.mixture_probVal _ _ _ _ _ _) ?_
        exact QProb.equiv_trans (QProb.weightedPair_congr l r total
          (QProb.equiv_symm ((first.conditionOn evidence left).map_probVal readout event))
          (QProb.equiv_symm ((second.conditionOn evidence right).map_probVal readout event)))
          (QProb.equiv_symm (firstLaw.record.mixture_probVal secondLaw.record l r total event))
      have sameEntropy := Distro.entropy_sameLaw same grid (completeSupport _ grid complete) (completeSupport _ grid complete)
      have compare := ExactLog.le_total (firstLaw.entropy grid (completeSupport _ grid complete))
        (secondLaw.entropy grid (completeSupport _ grid complete))
      rcases compare with order | order
      · exact Or.inl ⟨left, (ExactLog.le_congr (ExactLog.equiv_refl _) sameEntropy).mpr
          (entropy_mixture_lower firstLaw secondLaw grid complete l r total leftPositive rightPositive _
            (ExactLog.le_refl _) order)⟩
      · exact Or.inr ⟨right, (ExactLog.le_congr (ExactLog.equiv_refl _) sameEntropy).mpr
          (entropy_mixture_lower firstLaw secondLaw grid complete l r total leftPositive rightPositive _
            order (ExactLog.le_refl _))⟩
    · let retained := conditionalReadout first evidence left readout
      have same : mixed.SameLaw retained := fun event =>
        QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _)
          (QProb.equiv_trans (first.conditionOn_mixture_left second a b weights evidence positive left
            (Nat.eq_zero_of_not_pos rightPositive) _) (QProb.equiv_symm (FiniteProbRecord.map_probVal _ _ _)))
      have equal := Distro.entropy_sameLaw same grid (completeSupport _ grid complete) (completeSupport _ grid complete)
      exact Or.inl ⟨left, (ExactLog.equiv_iff_le _ _).mp equal |>.2⟩
  · have rightPositive : 0 < r := by omega
    have right := supported_of_posteriorWeight rightPositive
    let retained := conditionalReadout second evidence right readout
    have same : mixed.SameLaw retained := fun event =>
      QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _)
        (QProb.equiv_trans (first.conditionOn_mixture_right second a b weights evidence positive right
          (Nat.eq_zero_of_not_pos leftPositive) _) (QProb.equiv_symm (FiniteProbRecord.map_probVal _ _ _)))
    have equal := Distro.entropy_sameLaw same grid (completeSupport _ grid complete) (completeSupport _ grid complete)
    exact Or.inr ⟨right, (ExactLog.equiv_iff_le _ _).mp equal |>.2⟩

/-- A finite mixture of actual records, retaining the leaves that
could supply attaining witnesses. It describes a law without any
assumption that a mixture of causal models preserves independence. -/
inductive RecordMixture (A : Type u) where
  | leaf (law : FiniteProbRecord A)
  | mix (left right : RecordMixture A) (a b : Nat) (positive : 0 < a + b)

namespace RecordMixture

def law : RecordMixture A → FiniteProbRecord A
  | .leaf law => law
  | .mix left right a b positive => left.law.mixture right.law a b positive

def leaves : RecordMixture A → List (FiniteProbRecord A)
  | .leaf law => [law]
  | .mix left right _ _ _ => left.leaves ++ right.leaves

/-- The prior ticket count carried by a finite list of record weights. -/
def totalTickets (items : List (FiniteProbRecord A × Nat)) : Nat := (items.map Prod.snd).sum

/-- Build an ordinary mixture from natural weights. A suffix of total
weight zero does not need a normalized record. Its leaves can be
omitted, including when those records would support the evidence. -/
def ofTickets : (items : List (FiniteProbRecord A × Nat)) → 0 < totalTickets items → RecordMixture A
  | [], positive => False.elim (Nat.lt_irrefl 0 positive)
  | (first, count) :: rest, positive =>
      if tail : 0 < totalTickets rest then
        .mix (.leaf first) (ofTickets rest tail) count (totalTickets rest) positive
      else .leaf first

theorem ofTickets_leaf_mem (items : List (FiniteProbRecord A × Nat)) (positive : 0 < totalTickets items)
    (record : FiniteProbRecord A) (listed : record ∈ (ofTickets items positive).leaves) :
    ∃ count, (record, count) ∈ items := by
  induction items with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons item rest ih =>
    rcases item with ⟨first, count⟩
    rw [ofTickets] at listed
    split at listed
    next weight =>
      rcases List.mem_append.mp listed with known | tail
      · have equal : record = first := List.mem_singleton.mp known
        exact ⟨count, equal.symm ▸ List.mem_cons_self ..⟩
      · obtain ⟨chosen, member⟩ := ih weight tail
        exact ⟨chosen, List.mem_cons_of_mem _ member⟩
    next =>
      have equal : record = first := List.mem_singleton.mp listed
      exact ⟨count, equal.symm ▸ List.mem_cons_self ..⟩

private def tally (items : List (FiniteProbRecord A × Nat)) (event : Event A) : QProb :=
  QProb.listSum (items.map (fun item => QProb.mul (QProb.ofNat item.2) (item.1.probVal event)))

private theorem tally_zero (items : List (FiniteProbRecord A × Nat)) (event : Event A)
    (zero : totalTickets items = 0) : (tally items event).num = 0 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    change item.2 + totalTickets rest = 0 at zero
    have head : item.2 = 0 := by omega
    have tail : totalTickets rest = 0 := by omega
    change item.2 * (item.1.probVal event).num * (tally rest event).den +
      (tally rest event).num * (1 * (item.1.probVal event).den) = 0
    simp only [head, ih tail, Nat.zero_mul, Nat.add_zero]

/-- Every event value is the exact sum of its component probabilities
with the same normalized ticket counts. The finite mixture therefore
works simultaneously on every coordinate of a catalogue decomposition. -/
theorem ofTickets_event (items : List (FiniteProbRecord A × Nat)) (positive : 0 < totalTickets items)
    (event : Event A) :
    QProb.Equiv ((ofTickets items positive).law.probVal event)
      (QProb.div (tally items event) (QProb.ofNat (totalTickets items)) positive) := by
  induction items with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons item rest ih =>
    rcases item with ⟨first, count⟩
    rw [ofTickets]
    split
    next tailPositive =>
      refine QProb.equiv_trans (first.mixture_probVal (ofTickets rest tailPositive).law count (totalTickets rest)
        positive event) ?_
      refine QProb.equiv_trans (QProb.weightedPair_congr count (totalTickets rest) positive
        (QProb.equiv_refl _) (ih tailPositive)) ?_
      change QProb.Equiv (QProb.weightedPair count (totalTickets rest) positive (first.probVal event)
        (QProb.div (tally rest event) (QProb.ofNat (totalTickets rest)) tailPositive))
        (QProb.div (QProb.add (QProb.mul (QProb.ofNat count) (first.probVal event)) (tally rest event))
          (QProb.ofNat (count + totalTickets rest)) positive)
      simp only [QProb.Equiv, QProb.weightedPair, QProb.div, QProb.ofNat, QProb.mul, QProb.add,
        Nat.mul_one, Nat.one_mul, Nat.add_mul, Nat.mul_add]
      ac_rfl
    next tailNotPositive =>
      have tail := Nat.eq_zero_of_not_pos tailNotPositive
      have empty := tally_zero rest event tail
      change QProb.Equiv (first.probVal event)
        (QProb.div (QProb.add (QProb.mul (QProb.ofNat count) (first.probVal event)) (tally rest event))
          (QProb.ofNat (count + totalTickets rest)) positive)
      simp only [QProb.Equiv, QProb.div, QProb.ofNat, QProb.mul, QProb.add, tail, empty, Nat.mul_one,
        Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      ac_rfl

/-- The same event formula with normalized weights moved inside the
sum. Clearing denominators and supplying natural tickets therefore does
not change the rational convex coefficients. -/
theorem ofTickets_event_normalized (items : List (FiniteProbRecord A × Nat)) (positive : 0 < totalTickets items)
    (event : Event A) :
    QProb.Equiv ((ofTickets items positive).law.probVal event)
      (QProb.listSum (items.map (fun item => QProb.mul ⟨item.2, totalTickets items, positive⟩
        (item.1.probVal event)))) := by
  let scale : QProb := ⟨1, totalTickets items, positive⟩
  refine QProb.equiv_trans (ofTickets_event items positive event) ?_
  have split : QProb.Equiv (QProb.div (tally items event) (QProb.ofNat (totalTickets items)) positive)
      (QProb.mul scale (tally items event)) := by
    simp only [scale, QProb.Equiv, QProb.div, QProb.ofNat, QProb.mul, Nat.mul_one, Nat.one_mul]
    ac_rfl
  have distributed := QProb.mul_listSum scale (items.map (fun item => QProb.mul (QProb.ofNat item.2) (item.1.probVal event)))
  rw [List.map_map] at distributed
  refine QProb.equiv_trans split (QProb.equiv_trans distributed ?_)
  apply QProb.listSum_map_congr
  intro item
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc scale (QProb.ofNat item.2) _)) ?_
  apply QProb.mul_congr _ (QProb.equiv_refl _)
  simp only [scale, QProb.Equiv, QProb.ofNat, QProb.mul, Nat.mul_one, Nat.one_mul]

/-- Apply a transformation to the leaves while retaining the mixture
weights. In a product problem this can install each local law into the
same chosen coordinate, leaving all other factors fixed. -/
def map (f : FiniteProbRecord A → FiniteProbRecord B) : RecordMixture A → RecordMixture B
  | .leaf law => .leaf (f law)
  | .mix left right a b positive => .mix (left.map f) (right.map f) a b positive

theorem leaves_map (f : FiniteProbRecord A → FiniteProbRecord B) (tree : RecordMixture A) :
    (tree.map f).leaves = tree.leaves.map f := by
  induction tree with
  | leaf => rfl
  | mix _ _ _ _ _ first second => simp only [map, leaves, List.map_append, first, second]

/-- Affine transformations of records commute with a whole finite
mixture at the level of laws. Equality of raw record encodings is
unnecessary. -/
theorem law_map_affine (f : FiniteProbRecord A → FiniteProbRecord B) (tree : RecordMixture A)
    (affine : ∀ first second a b (positive : 0 < a + b),
      (⟨f (first.mixture second a b positive)⟩ : Distro B).SameLaw
        ⟨(f first).mixture (f second) a b positive⟩) :
    (⟨f tree.law⟩ : Distro B).SameLaw ⟨(tree.map f).law⟩ := by
  induction tree with
  | leaf record => exact Distro.SameLaw.refl ⟨f record⟩
  | mix first second a b positive left right =>
    intro event
    refine QProb.equiv_trans (affine first.law second.law a b positive event) ?_
    refine QProb.equiv_trans ((f first.law).mixture_probVal (f second.law) a b positive event) ?_
    refine QProb.equiv_trans (QProb.weightedPair_congr a b positive (left event) (right event)) ?_
    exact QProb.equiv_symm ((first.map f).law.mixture_probVal (second.map f).law a b positive event)

/-- Concavity gives an actual supported leaf with no more conditional
entropy than the mixture. The leaf is found in the supplied finite
decomposition. The zero-evidence leaves need no entropy values. -/
theorem conditional_entropy_lower_leaf [DecidableEq B] (tree : RecordMixture A)
    (evidence : Event A) (positive : tree.law.EventPositive evidence) (readout : A → B)
    (grid : EntropyGrid B) (complete : ∀ x, x ∈ grid.cells) :
    ∃ leaf ∈ tree.leaves, ∃ leafPositive : leaf.EventPositive evidence,
      ExactLog.LE (conditionalReadoutEntropy leaf evidence leafPositive readout grid complete)
        (conditionalReadoutEntropy tree.law evidence positive readout grid complete) := by
  induction tree with
  | leaf record =>
    exact ⟨record, List.mem_singleton_self _, positive, ExactLog.le_refl _⟩
  | mix left right a b weights first second =>
    have step := conditional_entropy_mixture_lower left.law right.law a b weights
      evidence positive readout grid complete
    rcases step with ⟨supported, smaller⟩ | ⟨supported, smaller⟩
    · obtain ⟨leaf, listed, leafPositive, bound⟩ := first supported
      exact ⟨leaf, List.mem_append_left _ listed, leafPositive, ExactLog.le_trans bound smaller⟩
    · obtain ⟨leaf, listed, leafPositive, bound⟩ := second supported
      exact ⟨leaf, List.mem_append_right _ listed, leafPositive, ExactLog.le_trans bound smaller⟩

end RecordMixture
end Thesis.Probability.Distros
