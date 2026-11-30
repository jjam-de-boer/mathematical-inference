import Thesis.CausalTransport.ReplacementExperimentSearch
import Thesis.CausalTransport.CausalScaleSelection
import Thesis.Probability.Distros.LawEquivalence

/-!
# Least-cost experiment designs and exact results

Search positional sublists of one registered menu. A rejection produces
two populations that the proposed measurements cannot separate. After
measurement, the deciding-design proof ensures that one exact result
cannot admit both a safe and an unsafe compatible host.
-/

namespace Thesis.Causality.ReplacementExperimentDesign

open Probability Probability.Distros CoupledSerialHost

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}
variable {ledger : Ledger setup firstWorlds nextWorlds}

def subsets : List A → List (List A)
  | [] => [[]]
  | head :: tail => subsets tail ++ (subsets tail).map (head :: ·)

theorem mem_subsets_iff (menu design : List A) : design ∈ subsets menu ↔ design.Sublist menu := by
  constructor
  · intro member
    induction menu generalizing design with
    | nil =>
      have empty := List.mem_singleton.mp member
      subst design
      exact .slnil
    | cons head tail ih =>
      rcases List.mem_append.mp member with without | included
      · exact .cons head (ih design without)
      · obtain ⟨rest, listed, rfl⟩ := List.mem_map.mp included
        exact .cons_cons head (ih rest listed)
  · intro sublist
    induction sublist with
    | slnil => exact List.mem_cons_self ..
    | cons head _ ih => exact List.mem_append_left _ ih
    | cons_cons head _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

structure Menu (ledger : Ledger setup firstWorlds nextWorlds) where
  trials : Trials I O V J P W E firstWorlds nextWorlds
  freshIds : (ledger.entries.map Entry.id ++ trials.map Trial.id).Nodup

def designCost (design : Trials I O V J P W E firstWorlds nextWorlds) : Nat :=
  (design.map Trial.cost).sum

inductive Recommendation (menu : Menu ledger) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) where
  | incompatible (excluded : ¬ ∃ host, ledger.Fits host)
  | impossible (witness : ∀ design, design.Sublist menu.trials → Ambiguity ledger tolerance tests design)
  | cheapest (design : Trials I O V J P W E firstWorlds nextWorlds) (allowed : design.Sublist menu.trials)
      (settles : Settles ledger tolerance tests design)
      (least : ∀ other, other.Sublist menu.trials → Settles ledger tolerance tests other →
        designCost design ≤ designCost other)
      (whyCheaperFails : ∀ other, other.Sublist menu.trials → designCost other < designCost design →
        Ambiguity ledger tolerance tests other)

private def diagnose {tolerance : QProb} {tests : Tests I O V J P W E firstWorlds nextWorlds}
    (baseline : Ambiguity ledger tolerance tests []) (design : Trials I O V J P W E firstWorlds nextWorlds)
    (excluded : ¬ Settles ledger tolerance tests design) :
    Ambiguity ledger tolerance tests design :=
  match checkAgainst baseline design with
  | .incompatible impossible => False.elim (impossible ⟨baseline.safeHost, baseline.safeFits⟩)
  | .settles _ _ decided => False.elim (excluded decided)
  | .ambiguous witness => witness

/-- Find the least-cost deciding sublist, with independently runnable
witnesses for the failure of each cheaper sublist. -/
def recommend (menu : Menu ledger) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) : Recommendation menu tolerance tests :=
  let search (baseline : Ambiguity ledger tolerance tests []) :=
    let inspect design :=
      match checkAgainst baseline design with
      | .incompatible excluded => False.elim (excluded ⟨baseline.safeHost, baseline.safeFits⟩)
      | .settles _ _ holds => isTrue holds
      | .ambiguous witness => isFalse witness.refutes
    match CausalScaleSelection.selectBy designCost (fun design => Settles ledger tolerance tests design)
        inspect (subsets menu.trials) with
    | .none excluded => Recommendation.impossible (fun design allowed =>
        diagnose baseline design (excluded design ((mem_subsets_iff _ _).mpr allowed)))
    | .best design listed good least =>
      .cheapest design ((mem_subsets_iff _ _).mp listed) good
        (fun other allowed yields => least other ((mem_subsets_iff _ _).mpr allowed) yields)
        (fun other allowed cheaper => diagnose baseline other (fun yields =>
          (Nat.not_lt_of_ge (least other ((mem_subsets_iff _ _).mpr allowed) yields)) cheaper))
  match checkDesign ledger tolerance tests [] with
  | .incompatible excluded => .incompatible excluded
  | .settles _ _ proof => .cheapest [] (List.nil_sublist _) proof
      (fun _ _ _ => Nat.zero_le _) (fun _ _ cheaper => False.elim (Nat.not_lt_zero _ cheaper))
  | .ambiguous witness => search witness

/-- One exact law for each registered measurement, in design order. -/
inductive Readings : Trials I O V J P W E firstWorlds nextWorlds → Type where
  | nil : Readings []
  | cons (trial : Trial I O V J P W E firstWorlds nextWorlds)
      (law : FiniteProbRecord trial.experiment.Outcome) (rest : Readings trials) : Readings (trial :: trials)

variable {trials : Trials I O V J P W E firstWorlds nextWorlds}

def Readings.entries : {trials : Trials I O V J P W E firstWorlds nextWorlds} → Readings trials →
    List (Entry (Run I O V J P W E firstWorlds nextWorlds))
  | _, .nil => []
  | _, .cons trial law rest => ⟨trial.id, trial.experiment, law⟩ :: rest.entries

theorem Readings.ids (data : Readings trials) :
    data.entries.map Entry.id = trials.map Trial.id := by
  induction data with
  | nil => rfl
  | cons trial law rest ih => simp only [Readings.entries, List.map_cons, ih]

def Readings.extend (data : Readings trials) (menu : Menu ledger) (allowed : trials.Sublist menu.trials) :
    Ledger setup firstWorlds nextWorlds :=
  ⟨ledger.entries ++ data.entries, by
    rw [List.map_append, data.ids]
    exact (List.Sublist.append (List.Sublist.refl _) (allowed.map Trial.id)).nodup menu.freshIds⟩

theorem Readings.extendsFits (data : Readings trials) (menu : Menu ledger) (allowed : trials.Sublist menu.trials)
    (host : Host setup) (fits : (data.extend menu allowed).Fits host) : ledger.Fits host := by
  obtain ⟨outside, original, replacement, downstream, readings⟩ :=
    ((data.extend menu allowed).fits_iff_reads host).mp fits
  exact (ledger.fits_iff_reads host).mpr ⟨outside, original, replacement, downstream,
    fun entry listed => readings entry (List.mem_append_left _ listed)⟩

private theorem Readings.same (data : Readings trials) (left right : Host setup)
    (leftFits : ∀ entry ∈ data.entries, left.ReadsLaw (entry.experiment.read left.unitVerdict) entry.law)
    (rightFits : ∀ entry ∈ data.entries, right.ReadsLaw (entry.experiment.read right.unitVerdict) entry.law) :
    Indistinguishable trials left right := by
  intro trial member
  induction data generalizing trial with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons observed law tail ih =>
    rcases List.mem_cons.mp member with equal | later
    · subst trial
      intro event
      have leftMatch := leftFits ⟨observed.id, observed.experiment, law⟩ (List.mem_cons_self ..) event
      have rightMatch := rightFits ⟨observed.id, observed.experiment, law⟩ (List.mem_cons_self ..) event
      have leftRead := left.law.map_probVal (observed.experiment.read left.unitVerdict) event
      have rightRead := right.law.map_probVal (observed.experiment.read right.unitVerdict) event
      exact QProb.equiv_trans ((observed.prediction_native left) event)
        (QProb.equiv_trans leftRead (QProb.equiv_trans leftMatch
          (QProb.equiv_trans (QProb.equiv_symm rightMatch)
            (QProb.equiv_trans (QProb.equiv_symm rightRead)
              (QProb.equiv_symm ((observed.prediction_native right) event))))))
    · exact ih (fun e h => leftFits e (List.mem_cons_of_mem _ h))
        (fun e h => rightFits e (List.mem_cons_of_mem _ h)) trial later

theorem Readings.same_of_fits (data : Readings trials) (menu : Menu ledger)
    (allowed : trials.Sublist menu.trials) (left right : Host setup)
    (leftFits : (data.extend menu allowed).Fits left) (rightFits : (data.extend menu allowed).Fits right) :
    Indistinguishable trials left right :=
  data.same left right
    (fun entry member => (((data.extend menu allowed).fits_iff_reads left).mp leftFits).2.2.2.2 entry
      (List.mem_append_right _ member))
    (fun entry member => (((data.extend menu allowed).fits_iff_reads right).mp rightFits).2.2.2.2 entry
      (List.mem_append_right _ member))

inductive Revealed (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) where
  | inconsistent (excluded : ¬ ∃ host, ledger.Fits host)
  | safe (host : Host setup) (fits : ledger.Fits host)
      (allSafe : ∀ host, ledger.Fits host → Safe tolerance tests host)
  | fails (host : Host setup) (fits : ledger.Fits host)
      (allFail : ∀ host, ledger.Fits host → ¬ Safe tolerance tests host)

private instance (tolerance : QProb) (tests : Tests I O V J P W E firstWorlds nextWorlds) (host : Host setup) :
    Decidable (Safe tolerance tests host) := by
  unfold Safe
  infer_instance

/-- After exact measurement one fitted native host suffices. The
deciding-design certificate transports its verdict to every other
host with those readings. -/
def Readings.decide (data : Readings trials) (menu : Menu ledger)
    (allowed : trials.Sublist menu.trials)
    (tolerance : QProb) (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (settles : Settles ledger tolerance tests trials) :
    Revealed (data.extend menu allowed) tolerance tests :=
  match (data.extend menu allowed).checkReplacement tolerance [] with
  | .infeasible excluded => .inconsistent excluded
  | .counterexample _ listed .. => False.elim (List.not_mem_nil listed)
  | .safe host fits _ _ =>
    let sameDecision other (otherFits : (data.extend menu allowed).Fits other) :=
      settles host other (data.extendsFits menu allowed host fits)
        (data.extendsFits menu allowed other otherFits) (data.same_of_fits menu allowed host other fits otherFits)
    if safe : Safe tolerance tests host then
      .safe host fits (fun other otherFits => (sameDecision other otherFits).mp safe)
    else .fails host fits (fun other otherFits otherSafe => safe ((sameDecision other otherFits).mpr otherSafe))

end Thesis.Causality.ReplacementExperimentDesign
