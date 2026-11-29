import Thesis.Causality.LatentRootGrouping

namespace Thesis.Causality

open Probability

/-!
# A partition into complete bidirected components

The supplied map labels each observed node by its district. Its graph
condition characterizes all bidirected edges, so two distinct nodes
are adjacent exactly when they have the same owner. The observed
directed edges are untouched and may cross the districts.

Each original root can be placed in the district of its first child:
any other child shares a bidirected edge with that child. A single
empty-incidence slot collects original roots without observed children.
It also allows grouping on signatures with no observed nodes.
-/

universe u v
variable {S : ObservedSignature.{u}}

structure CliqueDistrictPartition (graph : ObservedGraph S) where
  count : Nat
  owner : Fin S.count → Fin count
  bidirected_iff : ∀ first second, graph.bidirected first second = true ↔
    first ≠ second ∧ owner first = owner second

namespace CliqueDistrictPartition

variable {graph : ObservedGraph S} (districts : CliqueDistrictPartition graph)

abbrev rootCount := districts.count + 1

def childRoot (child : Fin S.count) : Fin districts.rootCount :=
  (districts.owner child).castSucc

def incident (root : Fin districts.rootCount) (child : Fin S.count) : Bool :=
  decide (root = districts.childRoot child)

theorem incident_exact (root : Fin districts.rootCount) (child : Fin S.count) :
    districts.incident root child = true ↔ root = districts.childRoot child :=
  decide_eq_true_iff

theorem child_incident (child : Fin S.count) : districts.incident (districts.childRoot child) child = true :=
  decide_eq_true rfl

theorem emptyRoot_not_incident (child : Fin S.count) :
    districts.incident (Fin.last districts.count) child = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  have equal := (districts.incident_exact _ _).mp present
  have upper := (districts.owner child).isLt
  have same : districts.count = (districts.owner child).val := congrArg Fin.val equal
  exact (Nat.ne_of_lt upper) same.symm

/-- The fixed incidence graph can be described before giving its
actual response alphabets or probability weights. -/
def skeleton : LatentExtension.{u, 0} S where
  count := districts.rootCount
  Value := fun _ => Fin 1
  valueEnumeration := fun _ => List.finRange 1
  value_complete := fun _ value => List.mem_finRange value
  valueDecidableEq := fun _ => inferInstance
  incident := districts.incident

theorem skeleton_projectedBidirected (first second : Fin S.count) :
    districts.skeleton.projectedBidirected first second = graph.bidirected first second := by
  apply Bool.eq_iff_iff.mpr
  rw [districts.bidirected_iff]
  constructor
  · intro present
    have parts := Bool.and_eq_true_iff.mp present
    obtain ⟨root, incidence⟩ := (finAny_eq_true_iff _).mp parts.2
    obtain ⟨firstPresent, secondPresent⟩ := Bool.and_eq_true_iff.mp incidence
    refine ⟨?_, ?_⟩
    · intro same
      subst second
      rw [natBeq_refl] at parts
      cases parts.1
    · have same := ((districts.incident_exact root first).mp firstPresent).symm.trans
        ((districts.incident_exact root second).mp secondPresent)
      have codes : (districts.childRoot first).val = (districts.childRoot second).val := congrArg Fin.val same
      exact Fin.eq_of_val_eq codes
  · rintro ⟨different, same⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, (finAny_eq_true_iff _).mpr ⟨districts.childRoot first, ?_⟩⟩
    · cases tested : Nat.beq first.val second.val with
      | false => rfl
      | true => exact False.elim (different (Fin.ext (Nat.eq_of_beq_eq_true tested)))
    · exact Bool.and_eq_true_iff.mpr ⟨districts.child_incident first,
        (districts.incident_exact _ _).mpr (congrArg Fin.castSucc same)⟩

private def firstChild (latent : LatentExtension.{u, v} S) (root : Fin latent.count) :
    Option (Fin S.count) :=
  (List.finRange S.count).find? (latent.incident root)

/-- Choose a block from an actual finite scan. Roots with no child
go to the extra empty-incidence slot. -/
def rootOwner (latent : LatentExtension.{u, v} S) (root : Fin latent.count) : Fin districts.rootCount :=
  match firstChild latent root with
  | some child => districts.childRoot child
  | none => Fin.last districts.count

theorem rootOwner_covers (model : FiniteLatentSCM.{u, v} S)
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (root : Fin model.latent.count) (child : Fin S.count) (present : model.latent.incident root child = true) :
    districts.incident (districts.rootOwner model.latent root) child = true := by
  unfold rootOwner
  cases found : firstChild model.latent root with
  | none =>
      exact False.elim ((List.find?_eq_none.mp found) child (List.mem_finRange child) present)
  | some first =>
      apply (districts.incident_exact _ _).mpr
      by_cases same : first = child
      · exact congrArg districts.childRoot same
      · have firstPresent := List.find?_some found
        have edge := model.rootChildMask_isClique graph projected root first child firstPresent present same
        exact congrArg Fin.castSucc ((districts.bidirected_iff first child).mp edge).2

def layout (model : FiniteLatentSCM.{u, v} S)
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second) :
    LatentRootLayout model.latent where
  count := districts.rootCount
  owner := districts.rootOwner model.latent
  incident := districts.incident
  covers := districts.rootOwner_covers model projected

end CliqueDistrictPartition
end Thesis.Causality
