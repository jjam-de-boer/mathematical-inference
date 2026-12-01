import Thesis.Causality.FiniteSymmetry
import Thesis.Probability.Distros.RelativeEntropySupport
import Thesis.Probability.Distros.EntropyMixture
import Thesis.Probability.Distros.RationalCovarianceAlgebra
import Thesis.Probability.ConstructivePermutation

/-!
# Averaging a finite law over a supplied symmetry

Sampling the group uniformly and independently of the original outcome
defines a rational law on the original carrier. Group elements are
deduplicated before sampling, since presentation multiplicities cannot
alter the symmetry. The inverse group action proves invariance of this
average. Every invariant event keeps its probability, in particular
each orbit. Thus the average redistributes the original orbit mass
uniformly inside its orbit, including when the orbit has zero mass.
-/

namespace Thesis.Causality.FiniteSymmetry

open Probability Probability.Distros FiniteProbRecord

private def Group.grid (G : Group) : EntropyGrid G.Carrier :=
  ⟨deduplicate G.elements, deduplicate_nodup _⟩

private theorem Group.grid_complete (G : Group) (g : G.Carrier) : g ∈ G.grid.cells :=
  (mem_deduplicate _ _).mpr (G.complete g)

private theorem Group.grid_nonempty (G : Group) : 0 < G.grid.cells.length :=
  List.length_pos_of_mem (G.grid_complete G.one)

private def Group.uniform (G : Group) : Distro G.Carrier :=
  G.grid.uniform G.grid_nonempty

/-- Number of distinct elements, independently of repeated enumeration
entries supplied by a caller. -/
def Group.order (G : Group) : Nat := G.grid.cells.length

theorem Group.order_positive (G : Group) : 0 < G.order := G.grid_nonempty

variable {G : Group} {A : Type u}

namespace Action

/-- Invariance is equality of event laws after every action, independently
of the representation of the original probability record. -/
def Invariant (action : Action G A) (law : Distro A) : Prop :=
  ∀ g, (law.map (action.act g)).SameLaw law

/-- Apply an independent uniform group element to the sampled outcome. -/
def average (action : Action G A) (law : Distro A) : Distro A :=
  (G.uniform.product law).map fun pair => action.act pair.1 pair.2

/-- Averaging also leaves each invariant rational score unchanged. This
is the moment-preservation form used by invariant affine constraints. -/
theorem average_rationalExpectation (action : Action G A) (law : Distro A) (score : A → SignedRatio)
    (fixed : ∀ g value, SignedRatio.Equiv (score (action.act g value)) (score value)) :
    SignedRatio.Equiv ((action.average law).rationalExpectation score) (law.rationalExpectation score) := by
  unfold average
  rw [Distro.rationalExpectation_map]
  exact SignedRatio.equiv_trans ((G.uniform.product law).rationalExpectation_congr _ _
    (fun pair => fixed pair.1 pair.2)) (G.uniform.rationalExpectation_product_right law score)

/-- Integer response after summing an observable over all translated
states. Dividing by the group order gives the averaged response. The
unnormalized form permits exact integer moment rows on the quotient. -/
def sumIntegerScore (action : Action G A) (score : A → Int) (value : A) : Int :=
  (G.grid.cells.map fun g => score (action.act g value)).sum

private theorem action_sum_mass (action : Action G A) (law : Distro A) (score : A → Int)
    (elements : List G.Carrier) :
    signedAtomMass (weightedCartesian (elements.map fun g => (g, 1)) law.record.atoms)
      (fun pair => score (action.act pair.1 pair.2)) =
    (elements.map fun g => law.record.signedMass (fun value => score (action.act g value))).sum := by
  induction elements with
  | nil => rfl
  | cons g rest ih =>
      change signedAtomMass
        ((law.record.atoms.map fun atom => ((g, atom.1), 1 * atom.2)) ++
          weightedCartesian (rest.map fun element => (element, 1)) law.record.atoms)
        (fun pair => score (action.act pair.1 pair.2)) = _
      simp only [signedAtomMass_append, Nat.one_mul, ih, List.map_cons, List.sum_cons]
      rw [signedAtomMass_map law.record.atoms (fun value => (g, value))]
      rfl

theorem rationalExpectation_sumIntegerScore (action : Action G A) (law : Distro A) (score : A → Int) :
    SignedRatio.Equiv (law.rationalExpectation (fun value => ⟨action.sumIntegerScore score value, 1, by decide⟩))
      (SignedRatio.scaleNat G.order ((action.average law).rationalExpectation (fun value => ⟨score value, 1, by decide⟩))) := by
  refine SignedRatio.equiv_trans (law.rationalExpectation_int (action.sumIntegerScore score)) ?_
  refine SignedRatio.equiv_trans ?_ (SignedRatio.scaleNat_congr _ (SignedRatio.equiv_symm
    ((action.average law).rationalExpectation_int score)))
  have counts := action.action_sum_mass law score G.grid.cells
  have summed := law.record.signedMass_listSum G.grid.cells (fun g value => score (action.act g value))
  rw [← summed] at counts
  have numerator : (action.average law).record.signedMass score = law.record.signedMass (action.sumIntegerScore score) := by
    unfold average Distro.map
    rw [signedMass_map]
    exact counts
  simp only [SignedRatio.Equiv, SignedRatio.scaleNat, SignedMoment.toRatio, Distro.signedExpectation]
  rw [numerator]
  change _ * ((G.order * law.record.den : Nat) : Int) = _ * (law.record.den : Int)
  rw [Int.natCast_mul]
  ac_rfl

private def averageOn (action : Action G A) (law : Distro A) (elements : EntropyGrid G.Carrier)
    (positive : 0 < elements.cells.length) : Distro A :=
  ((elements.uniform positive).product law).map fun pair => action.act pair.1 pair.2

private theorem averageOn_event (action : Action G A) (law : Distro A) (elements : EntropyGrid G.Carrier)
    (positive : 0 < elements.cells.length) (event : Event A) :
    QProb.Equiv ((action.averageOn law elements positive).record.probVal event)
      ⟨(elements.cells.map (fun g => eventMass law.record.atoms (fun x => event (action.act g x)))).sum,
        elements.cells.length * law.record.den, Nat.mul_pos positive law.record.den_pos⟩ := by
  let draw := elements.uniform positive
  have counts : eventMass
      ((weightedCartesian draw.record.atoms law.record.atoms).map
        (fun atom => (action.act atom.1.1 atom.1.2, atom.2))) event =
      (elements.cells.map (fun g => eventMass law.record.atoms (fun x => event (action.act g x)))).sum := by
    rw [eventMass_map_labels (weightedCartesian draw.record.atoms law.record.atoms)
      (fun pair => action.act pair.1 pair.2) event, eventMass_weightedCartesian_bind]
    change ((elements.cells.map (fun g => (g, 1))).map _).sum = _
    simp only [List.map_map, Function.comp_def, Nat.one_mul]
  change QProb.Equiv ⟨eventMass
    ((weightedCartesian draw.record.atoms law.record.atoms).map
      (fun atom => (action.act atom.1.1 atom.1.2, atom.2))) event,
    elements.cells.length * law.record.den, Nat.mul_pos positive law.record.den_pos⟩ _
  rw [counts]
  exact QProb.equiv_refl _

/-- Every convex class of probability laws closed under the action is
closed under averaging. Closure under equality of laws makes explicit
that a class constrains probability, rather than a record's atom order.
The proof realizes the uniform group sum as successive rational convex
combinations with weights given by the sizes of the remaining lists. -/
theorem average_in_convex_class (action : Action G A) (law : Distro A) (feasible : Distro A → Prop)
    (initial : feasible law)
    (lawClosed : ∀ {p q}, p.SameLaw q → feasible p → feasible q)
    (translateClosed : ∀ g p, feasible p → feasible (p.map (action.act g)))
    (mixtureClosed : ∀ p q, feasible p → feasible q → ∀ left right (positive : 0 < left + right),
      feasible (p.mixture q left right positive)) :
    feasible (action.average law) := by
  have finite : ∀ (cells : List G.Carrier) (distinct : cells.Nodup) (positive : 0 < cells.length),
      feasible (action.averageOn law ⟨cells, distinct⟩ positive) := by
    intro cells
    induction cells with
    | nil => intro _ positive; exact False.elim (Nat.not_lt_zero _ positive)
    | cons g tail ih =>
      intro distinct positive
      let head := law.map (action.act g)
      cases tail with
      | nil =>
          apply lawClosed (p := head) ?_ (translateClosed g law initial)
          intro event
          apply QProb.equiv_symm
          have averageEvent := action.averageOn_event law ⟨[g], distinct⟩ positive event
          exact QProb.equiv_trans averageEvent (by
            simp only [head, QProb.Equiv, Distro.map, FiniteProbRecord.map, probVal,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul, eventMass_map_labels])
      | cons h rest =>
          let others := h :: rest
          have tailDistinct := (List.nodup_cons.mp distinct).2
          have tailPositive : 0 < others.length := by simp [others]
          let tailLaw := action.averageOn law ⟨others, tailDistinct⟩ tailPositive
          have available : feasible tailLaw := ih tailDistinct tailPositive
          have weights : 0 < 1 + others.length := by omega
          apply lawClosed (p := head.mixture tailLaw 1 others.length weights) ?_
            (mixtureClosed head tailLaw (translateClosed g law initial) available 1 others.length weights)
          intro event
          have left := law.map_probVal (action.act g) event
          have right := action.averageOn_event law ⟨others, tailDistinct⟩ tailPositive event
          have full := action.averageOn_event law ⟨g :: others, distinct⟩ positive event
          refine QProb.equiv_trans (head.record.mixture_probVal tailLaw.record 1 others.length weights event) ?_
          refine QProb.equiv_trans (QProb.weightedPair_congr 1 others.length weights left right) ?_
          refine QProb.equiv_trans ?_ (QProb.equiv_symm full)
          simp only [QProb.Equiv, QProb.weightedPair, probVal, Nat.one_mul,
            List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul]
          ac_rfl
  exact finite G.grid.cells G.grid.distinct G.grid_nonempty

theorem map_pmf_inverse [DecidableEq A] (action : Action G A) (law : Distro A)
    (g : G.Carrier) (value : A) :
    QProb.Equiv ((law.map (action.act g)).pmf value) (law.pmf (action.act (G.inv g) value)) := by
  refine QProb.equiv_trans (law.map_pmf (action.act g) value) (law.record.probVal_congr _ _ ?_)
  intro source
  unfold singletonEvent
  congr 1
  apply propext
  constructor
  · intro same
    rw [← same, action.inv_act]
  · intro same
    rw [same, action.act_inv]

private def leftTranslation (G : Group) : Action G G.Carrier :=
  ⟨G.mul, G.one_mul, G.mul_assoc⟩

private theorem uniform_translate (G : Group) (g : G.Carrier) :
    (G.uniform.map (G.mul g)).SameLaw G.uniform := by
  apply Distro.sameLaw_of_pmf
  intro value
  refine QProb.equiv_trans ((leftTranslation G).map_pmf_inverse G.uniform g value) ?_
  change QProb.Equiv (G.uniform.pmf (G.mul (G.inv g) value)) (G.uniform.pmf value)
  unfold Group.uniform
  rw [G.grid.uniform_pmf G.grid_nonempty _ (G.grid_complete _),
    G.grid.uniform_pmf G.grid_nonempty _ (G.grid_complete _)]
  exact QProb.equiv_refl _

/-- Left multiplication reindexes the uniform group draw. The averaged
outcome law is therefore invariant under every action. -/
theorem average_invariant (action : Action G A) (law : Distro A) :
    action.Invariant (action.average law) := by
  intro g event
  let combined : Event (G.Carrier × A) := fun pair => event (action.act pair.1 pair.2)
  have pull := (action.average law).map_probVal (action.act g) event
  have pushed := (G.uniform.product law).map_probVal (fun pair => action.act pair.1 pair.2)
    (fun value => event (action.act g value))
  refine QProb.equiv_trans pull (QProb.equiv_trans pushed ?_)
  have transported := G.uniform.record.product_map_left_probVal law.record (G.mul g) combined
  have unchanged := ((uniform_translate G g).product (Distro.SameLaw.refl law)) combined
  have before : QProb.Equiv
      ((G.uniform.product law).record.probVal (fun pair => event (action.act g (action.act pair.1 pair.2))))
      ((G.uniform.product law).record.probVal (fun pair => combined (G.mul g pair.1, pair.2))) :=
    (G.uniform.product law).record.probVal_congr _ _ (fun pair => by
      change event (action.act g (action.act pair.1 pair.2)) = event (action.act (G.mul g pair.1) pair.2)
      rw [action.mul_act])
  exact QProb.equiv_trans before (QProb.equiv_trans (QProb.equiv_symm transported)
    (QProb.equiv_trans unchanged (QProb.equiv_symm ((G.uniform.product law).map_probVal _ event))))

theorem invariant_pmf [DecidableEq A] (action : Action G A) {law : Distro A}
    (invariant : action.Invariant law) (g : G.Carrier) (x : A) :
    QProb.Equiv (law.pmf (action.act g x)) (law.pmf x) := by
  have inverse := action.map_pmf_inverse law g (action.act g x)
  rw [action.inv_act] at inverse
  exact QProb.equiv_trans (QProb.equiv_symm (invariant g (singletonEvent (action.act g x)))) inverse

/-- Averaging only reweights variation within orbits. An event with
constant truth value along each action retains its original probability. -/
theorem average_event (action : Action G A) (law : Distro A) (event : Event A)
    (fixed : ∀ g x, event (action.act g x) = event x) :
    QProb.Equiv ((action.average law).record.probVal event) (law.record.probVal event) := by
  refine QProb.equiv_trans ((G.uniform.product law).map_probVal _ event) ?_
  exact QProb.equiv_trans ((G.uniform.product law).record.probVal_congr _ _
    (fun pair => fixed pair.1 pair.2)) (G.uniform.record.product_probVal_right law.record event)

/-- Invariant laws are exactly the fixed laws of the averaging operation. -/
theorem average_sameLaw_iff (action : Action G A) (law : Distro A) :
    (action.average law).SameLaw law ↔ action.Invariant law := by
  constructor
  · intro same g
    exact (same.map (action.act g)).symm.trans ((action.average_invariant law g).trans same)
  · intro fixed event
    refine QProb.equiv_trans ((G.uniform.product law).map_probVal _ event) ?_
    refine QProb.equiv_trans (G.uniform.record.product_probVal_equiv_of_slices law.record law.record
      (fun pair => event (action.act pair.1 pair.2)) (fun pair => event pair.2) (fun g =>
        QProb.equiv_trans (QProb.equiv_symm (law.map_probVal (action.act g) event)) (fixed g event))) ?_
    exact G.uniform.record.product_probVal_right law.record event

/-- Support on an action-stable grid remains support after averaging.
A zero-weight occurrence outside the grid cannot affect this conclusion. -/
theorem average_support (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells))
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells) :
    (action.average law).AlmostSurely (fun value => value ∈ grid.cells) := by
  intro atom listed positive
  change atom ∈ (weightedCartesian G.uniform.record.atoms law.record.atoms).map
    (fun entry => (action.act entry.1.1 entry.1.2, entry.2)) at listed
  rcases List.mem_map.mp listed with ⟨entry, source, rfl⟩
  rcases List.mem_flatMap.mp source with ⟨left, _, rightChoices⟩
  rcases List.mem_map.mp rightChoices with ⟨right, here, rfl⟩
  exact stable left.1 right.1 (support right here (Nat.pos_of_mul_pos_left positive))

variable [DecidableEq A]

/-- Membership in the orbit of a base point is a decidable event. Repeated
enumeration entries have no effect on this existence test. -/
def orbitEvent (action : Action G A) (base : A) : Event A :=
  fun value => G.elements.any (fun g => decide (action.act g base = value))

theorem orbitEvent_true_iff (action : Action G A) (base value : A) :
    action.orbitEvent base value = true ↔ ∃ g, action.act g base = value := by
  simp only [orbitEvent, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨g, _, same⟩
    exact ⟨g, same⟩
  · rintro ⟨g, same⟩
    exact ⟨g, G.complete g, same⟩

theorem orbitEvent_invariant (action : Action G A) (base : A) (g : G.Carrier) (value : A) :
    action.orbitEvent base (action.act g value) = action.orbitEvent base value := by
  apply Bool.eq_iff_iff.mpr
  rw [orbitEvent_true_iff, orbitEvent_true_iff]
  constructor
  · rintro ⟨h, same⟩
    exact ⟨G.mul (G.inv g) h, by rw [action.mul_act, same, action.inv_act]⟩
  · rintro ⟨h, same⟩
    exact ⟨G.mul g h, by rw [action.mul_act, same]⟩

theorem average_orbitMass (action : Action G A) (law : Distro A) (base : A) :
    QProb.Equiv ((action.average law).record.probVal (action.orbitEvent base))
      (law.record.probVal (action.orbitEvent base)) :=
  action.average_event law (action.orbitEvent base) (action.orbitEvent_invariant base)

/-- Finite list of distinct states in the orbit, restricted to the declared
grid. For a stable grid containing the base, this lists the whole orbit. -/
def orbitCells (action : Action G A) (grid : EntropyGrid A) (base : A) : List A :=
  grid.cells.filter (action.orbitEvent base)

theorem orbitCells_nonempty (action : Action G A) (grid : EntropyGrid A) {base : A}
    (listed : base ∈ grid.cells) :
    0 < (action.orbitCells grid base).length := by
  apply List.length_pos_of_mem (a := base)
  exact List.mem_filter.mpr ⟨listed, (action.orbitEvent_true_iff base base).mpr ⟨G.one, action.one_act base⟩⟩

omit [DecidableEq A] in
private theorem constant_mass_sum (cells : List A) (mass : QProb) :
    QProb.Equiv (QProb.listSum (cells.map (fun _ => mass))) (QProb.scale cells.length mass) := by
  have summed : (cells.map (fun _ => mass.num)).sum = cells.length * mass.num := by
    induction cells with
    | nil => simp
    | cons head rest ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have fraction := QProb.listSum_mk_same_den mass.den mass.den_pos (cells.map (fun _ => mass.num))
  rw [summed] at fraction
  simpa only [List.map_map, QProb.scale] using fraction

/-- Uniform readout within an orbit. The original orbit probability is
the averaged mass at any representative times the number of orbit states. -/
theorem average_pmf_mul_orbitSize (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (base : A) (listed : base ∈ grid.cells) :
    QProb.Equiv (QProb.scale (action.orbitCells grid base).length ((action.average law).pmf base))
      (law.record.probVal (action.orbitEvent base)) := by
  let orbit := action.orbitCells grid base
  have nodup : orbit.Nodup := List.Sublist.nodup List.filter_sublist grid.distinct
  have memberEvent : membershipEvent orbit = action.orbitEvent base := by
    funext value
    apply Bool.eq_iff_iff.mpr
    simp only [membershipEvent, decide_eq_true_eq, orbit, orbitCells, List.mem_filter]
    constructor
    · exact And.right
    · intro member
      obtain ⟨g, rfl⟩ := (action.orbitEvent_true_iff base value).mp member
      exact ⟨stable g base listed, member⟩
  have constant := QProb.listSum_map_congr orbit.attach (fun cell => (action.average law).pmf cell.val)
    (fun _ => (action.average law).pmf base) (fun cell => by
      obtain ⟨value, member⟩ := cell
      have orbitMember := (List.mem_filter.mp member).2
      obtain ⟨g, rfl⟩ := (action.orbitEvent_true_iff base value).mp orbitMember
      exact action.invariant_pmf (action.average_invariant law) g base)
  rw [List.attach_map_val (f := (action.average law).pmf),
    List.attach_map_val (f := fun _ => (action.average law).pmf base)] at constant
  have total := (action.average law).record.probVal_membership_equiv_listSum orbit nodup
  rw [memberEvent] at total
  exact QProb.equiv_trans (QProb.equiv_symm (constant_mass_sum orbit _))
    (QProb.equiv_trans (QProb.equiv_symm constant)
      (QProb.equiv_trans (QProb.equiv_symm total) (action.average_orbitMass law base)))

/-- A cell of the average is positive exactly when its orbit contains an
original positive cell. This characterizes the support even with null
atoms outside the grid or an orbit of total mass zero. -/
theorem average_pmf_pos_iff (action : Action G A) (law : Distro A) (value : A) :
    0 < ((action.average law).pmf value).num ↔
      ∃ g, 0 < (law.pmf (action.act (G.inv g) value)).num := by
  constructor
  · intro positive
    obtain ⟨atom, listed, weight, yes⟩ :=
      (eventMass_pos_iff_exists_atom (action.average law).record.atoms (singletonEvent value)).mp positive
    change atom ∈ (weightedCartesian G.uniform.record.atoms law.record.atoms).map
      (fun entry => (action.act entry.1.1 entry.1.2, entry.2)) at listed
    rcases List.mem_map.mp listed with ⟨entry, found, rfl⟩
    rcases List.mem_flatMap.mp found with ⟨left, _, choices⟩
    rcases List.mem_map.mp choices with ⟨right, member, rfl⟩
    have reached : action.act left.1 right.1 = value := by
      simpa only [singletonEvent, decide_eq_true_eq] using yes
    have inverse : action.act (G.inv left.1) value = right.1 := by rw [← reached, action.inv_act]
    exact ⟨left.1, by rw [inverse]; exact law.pmf_pos_of_atom right member (Nat.pos_of_mul_pos_left weight)⟩
  · rintro ⟨g, positive⟩
    obtain ⟨atom, listed, weight, yes⟩ :=
      (eventMass_pos_iff_exists_atom law.record.atoms (singletonEvent (action.act (G.inv g) value))).mp positive
    have base : atom.1 = action.act (G.inv g) value := by
      simpa only [singletonEvent, decide_eq_true_eq] using yes
    have uniformEntry : (g, 1) ∈ G.uniform.record.atoms :=
      List.mem_map.mpr ⟨g, G.grid_complete g, rfl⟩
    apply (eventMass_pos_iff_exists_atom (action.average law).record.atoms (singletonEvent value)).mpr
    refine ⟨(action.act g atom.1, 1 * atom.2), ?_, Nat.mul_pos Nat.zero_lt_one weight, ?_⟩
    · apply List.mem_map.mpr
      refine ⟨((g, atom.1), 1 * atom.2), List.mem_flatMap.mpr ⟨(g, 1), uniformEntry, ?_⟩, rfl⟩
      exact List.mem_map.mpr ⟨atom, listed, rfl⟩
    · simp [singletonEvent, base, action.act_inv]

/-- The exact-log expectation of every invariant score is unchanged.
The proof exchanges the finite sums over states and group elements, then
uses the explicit inverse action to reindex the state sum. -/
theorem average_logExpectation (action : Action G A) (law : Distro A) (grid : EntropyGrid A)
    (stable : ∀ g value, value ∈ grid.cells → action.act g value ∈ grid.cells)
    (score : A → ExactLog) (fixed : ∀ g value, ExactLog.Equiv (score (action.act g value)) (score value)) :
    ExactLog.Equiv ((action.average law).gridLogExpectation grid score) (law.gridLogExpectation grid score) := by
  let unit : QProb := ⟨1, G.grid.cells.length, G.grid_nonempty⟩
  let entry (value : A) (g : G.Carrier) : QProb :=
    QProb.mul unit (law.pmf (action.act (G.inv g) value))
  have probability (value : A) :
      QProb.Equiv ((action.average law).pmf value) (QProb.listSum (G.grid.cells.map (entry value))) := by
    let numerator := fun g => (law.pmf (action.act (G.inv g) value)).num
    have slice (g : G.Carrier) :
        eventMass law.record.atoms (fun x => singletonEvent value (action.act g x)) = numerator g := by
      have compared := action.map_pmf_inverse law g value
      change (eventMass _ _ * law.record.den = numerator g * law.record.den) at compared
      simp only [Distro.map, FiniteProbRecord.map, eventMass_map_labels] at compared
      exact Nat.eq_of_mul_eq_mul_right law.record.den_pos compared
    have counts : ((action.average law).pmf value).num = (G.grid.cells.map numerator).sum := by
      change eventMass ((weightedCartesian G.uniform.record.atoms law.record.atoms).map
        (fun atom => (action.act atom.1.1 atom.1.2, atom.2))) (singletonEvent value) = _
      rw [eventMass_map_labels (weightedCartesian G.uniform.record.atoms law.record.atoms)
          (fun pair => action.act pair.1 pair.2) (singletonEvent value),
        eventMass_weightedCartesian_bind]
      change ((G.grid.cells.map (fun g => (g, 1))).map _).sum = _
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro g _
      simpa [Function.comp_def] using slice g
    have sum := QProb.listSum_mk_same_den (G.grid.cells.length * law.record.den)
      (Nat.mul_pos G.grid_nonempty law.record.den_pos) (G.grid.cells.map numerator)
    rw [List.map_map] at sum
    change QProb.Equiv ⟨((action.average law).pmf value).num, G.grid.cells.length * law.record.den,
      Nat.mul_pos G.grid_nonempty law.record.den_pos⟩ (QProb.listSum (G.grid.cells.map (entry value)))
    rw [counts]
    apply QProb.equiv_symm
    simpa only [entry, unit, QProb.mul, Nat.one_mul, Function.comp_def, numerator] using sum
  let terms (value : A) (g : G.Carrier) := ExactLog.scaleRatio (entry value g) (score value)
  have expand (value : A) :
      ExactLog.Equiv (ExactLog.scaleRatio ((action.average law).pmf value) (score value))
        (ExactLog.listSum (G.grid.cells.map (terms value))) := by
    refine ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr (probability value) _) ?_
    have distributed := ExactLog.listSum_scaleRatio_weights (G.grid.cells.map (entry value)) (score value)
    rw [List.map_map] at distributed
    exact ExactLog.equiv_symm distributed
  have transpose {X : Type u} {Y : Type} (xs : List X) (ys : List Y) (f : X → Y → ExactLog) :
      ExactLog.Equiv (ExactLog.listSum (xs.map fun x => ExactLog.listSum (ys.map (f x))))
        (ExactLog.listSum (ys.map fun y => ExactLog.listSum (xs.map fun x => f x y))) := by
    induction xs with
    | nil =>
        simp only [List.map_nil, ExactLog.listSum, ExactLog.listSum_map_zero]
        exact ExactLog.equiv_refl _
    | cons x tail ih =>
        simp only [List.map_cons, ExactLog.listSum]
        exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) ih)
          (ExactLog.equiv_symm (ExactLog.listSum_map_add ys (f x)
            (fun y => ExactLog.listSum (tail.map fun other => f other y))))
  have reindex (g : G.Carrier) :
      ExactLog.Equiv (ExactLog.listSum (grid.cells.map fun value => terms value g))
        (ExactLog.scaleRatio unit (law.gridLogExpectation grid score)) := by
    let inverse := action.act (G.inv g)
    have distinct : (grid.cells.map inverse).Nodup := by
      apply List.pairwise_map.mpr
      exact grid.distinct.imp (fun different same => different (action.injective (G.inv g) same))
    have permutation : (grid.cells.map inverse).Perm grid.cells := by
      apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ distinct grid.distinct
      intro value
      constructor
      · rintro member
        obtain ⟨x, listed, rfl⟩ := List.mem_map.mp member
        exact stable _ x listed
      · intro listed
        exact List.mem_map.mpr ⟨action.act g value, stable g value listed, action.inv_act g value⟩
    let scaled := fun value => ExactLog.scaleRatio unit (ExactLog.scaleRatio (law.pmf value) (score value))
    have replaced := ExactLog.listSum_map_congr grid.cells (fun value => terms value g)
      (fun value => scaled (inverse value)) (fun value _ => by
        change ExactLog.Equiv (ExactLog.scaleRatio (entry value g) (score value)) (scaled (inverse value))
        unfold scaled entry
        rw [ExactLog.scaleRatio_mul]
        exact ExactLog.scaleRatio_value_congr _ (ExactLog.equiv_symm (fixed (G.inv g) value)))
    have permuted := ExactLog.listSum_perm (permutation.map scaled)
    rw [List.map_map] at permuted
    have factored := ExactLog.listSum_scaleRatio
      (grid.cells.map fun value => ExactLog.scaleRatio (law.pmf value) (score value)) unit
    rw [List.map_map] at factored
    exact ExactLog.equiv_trans replaced (ExactLog.equiv_trans permuted factored)
  let result := law.gridLogExpectation grid score
  have unitSum : QProb.Equiv (QProb.listSum (G.grid.cells.map fun _ => unit)) QProb.one :=
    QProb.equiv_trans (constant_mass_sum G.grid.cells unit) (by simp [unit, QProb.scale, QProb.Equiv, QProb.one])
  have collapsed := ExactLog.listSum_scaleRatio_weights (G.grid.cells.map fun _ => unit) result
  rw [List.map_map] at collapsed
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr grid.cells _ _ (fun value _ => expand value)) ?_
  refine ExactLog.equiv_trans (transpose grid.cells G.grid.cells terms) ?_
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr G.grid.cells _ _ (fun g _ => reindex g)) ?_
  refine ExactLog.equiv_trans collapsed ?_
  simpa only [result, ExactLog.scaleRatio_one] using ExactLog.scaleRatio_weight_congr unitSum result

end Action

end Thesis.Causality.FiniteSymmetry
