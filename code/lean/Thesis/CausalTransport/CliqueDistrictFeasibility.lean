import Thesis.CausalTransport.CliqueDistrictNative
import Thesis.Probability.Distros.PartialMomentBounds
import Thesis.Probability.Distros.PartialMomentSupportBounds

namespace Thesis.Causality.CliqueDistrictPartition

open Probability Probability.Distros

/-!
# Decide observational compatibility for clique districts

With the observed record fixed, each prefix equation constrains exactly
one district. Both observed prefix masses use the same positive record
denominator. Cancelling it gives an integer response with expectation zero.
We solve one rational simplex problem per district and assemble the
resulting laws into a native model. An infeasible district gives a
certificate excluding every fitting original hidden DAG at the
supplied projection.

The finite grid enumerates response functions, not rational weights.
The solver needs neither an observational positivity premise nor a bound
on latent alphabets or probability denominators.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}
variable (districts : CliqueDistrictPartition graph)

private def crossResponse (after before : Event A) (prevNum nextNum : Nat) (table : A) : Int :=
  (prevNum : Int) * eventResponse after table - (nextNum : Int) * eventResponse before table

private theorem signedAtomMass_indicator (atoms : List (A × Nat)) (event : Event A) :
    FiniteProbRecord.signedAtomMass atoms (eventResponse event) =
      (FiniteProbRecord.eventMass atoms event : Int) := by
  rw [← natIntegral_indicator atoms event, ← signedAtomMass_natIntegral]
  apply FiniteProbRecord.signedAtomMass_congr
  intro value
  cases tested : event value <;>
    simp only [eventResponse, tested, Bool.false_eq_true, if_false, if_true] <;> rfl

/-- Observed prefixes share one record denominator. Only these positive
record denominators are cancelled. Neither prefix mass needs to be positive. -/
private theorem crossMoment_iff (law : Distro A) (after before : Event A) (prevMass nextMass : QProb)
    (sameDen : nextMass.den = prevMass.den) :
    (MomentInterval.exact (crossResponse after before prevMass.num nextMass.num) SignedRatio.zero).LawHolds law ↔
      QProb.Equiv (QProb.mul (law.record.probVal after) prevMass) (QProb.mul (law.record.probVal before) nextMass) := by
  let row := MomentInterval.exact (crossResponse after before prevMass.num nextMass.num) SignedRatio.zero
  have sameMean := law.rationalExpectation_int row.response
  have meanZero : row.LawHolds law ↔ SignedRatio.Equiv (law.signedExpectation row.response).toRatio SignedRatio.zero := by
    constructor
    · intro bounds
      exact SignedRatio.equiv_trans (SignedRatio.equiv_symm sameMean)
        (SignedRatio.equiv_of_le_of_le bounds.2 bounds.1)
    · intro equal
      have mean := SignedRatio.equiv_trans sameMean equal
      exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) mean).mpr (SignedRatio.le_refl _),
        (SignedRatio.le_congr mean (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _)⟩
  change row.LawHolds law ↔ _
  rw [meanZero]
  change law.record.signedMass (fun table => (prevMass.num : Int) * eventResponse after table -
    (nextMass.num : Int) * eventResponse before table) * (1 : Int) =
    0 * (law.record.den : Int) ↔ _
  simp only [Int.mul_one, Int.zero_mul, FiniteProbRecord.signedMass,
    signedAtomMass_sub, FiniteProbRecord.signedAtomMass_mul_left, signedAtomMass_indicator, Int.sub_eq_zero]
  rw [← Int.natCast_mul, ← Int.natCast_mul]
  let a := FiniteProbRecord.eventMass law.record.atoms after
  let b := FiniteProbRecord.eventMass law.record.atoms before
  change ((prevMass.num * a : Nat) : Int) = ((nextMass.num * b : Nat) : Int) ↔
    (a * prevMass.num) * (law.record.den * nextMass.den) =
      (b * nextMass.num) * (law.record.den * prevMass.den)
  rw [sameDen]
  let scale := law.record.den * prevMass.den
  change _ ↔ (a * prevMass.num) * scale = (b * nextMass.num) * scale
  rw [Nat.mul_comm a prevMass.num, Nat.mul_comm b nextMass.num]
  constructor
  · intro equal
    exact congrArg (· * scale) (Int.ofNat.inj equal)
  · intro equal
    exact congrArg Int.ofNat
      (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos law.record.den_pos prevMass.den_pos) equal)

/-- A distinct exhaustive grid of response functions for one district.
Empty blocks have their vacuous table as an ordinary grid cell. -/
def districtGrid (root : Fin districts.rootCount) : List (districts.responseLatent.Value root) :=
  letI := districts.responseLatent.valueDecidableEq root
  deduplicate (districts.responseLatent.valueEnumeration root)

theorem districtGrid_complete (root : Fin districts.rootCount) (table : districts.responseLatent.Value root) :
    table ∈ districts.districtGrid root := by
  letI := districts.responseLatent.valueDecidableEq root
  exact (mem_deduplicate _ _).mpr (districts.responseLatent.value_complete root table)

private def defaultBlock (root : Fin districts.rootCount) : districts.responseLatent.Value root :=
  fun node _ => SharedResponse.defaultTable S node

private def prefixMoment (observed : FiniteProbRecord S.Assignment) (root : Fin districts.rootCount)
    (reference : S.Assignment) (node : Fin S.count) : MomentInterval (districts.responseLatent.Value root) :=
  .exact (crossResponse (districts.districtPrefixEvent reference (node.val + 1) root)
    (districts.districtPrefixEvent reference node.val root)
    (observed.probVal (prefixEvent reference node.val)).num
    (observed.probVal (prefixEvent reference (node.val + 1))).num)
    SignedRatio.zero

/-- Every assignment supplies a prefix row for every node of this root.
Only that root's table weights appear in these rows or its simplex. -/
def districtProblem (observed : FiniteProbRecord S.Assignment) (root : Fin districts.rootCount) :
    PartialMomentProblem (districts.responseLatent.Value root) where
  cells := districts.districtGrid root
  default := districts.defaultBlock root
  nonempty := List.length_pos_of_mem (districts.districtGrid_complete root (districts.defaultBlock root))
  distinct := by
    letI := districts.responseLatent.valueDecidableEq root
    exact deduplicate_nodup _
  intervals := ((List.finRange S.count).filter (fun node => decide (districts.childRoot node = root))).flatMap
    (fun node => S.assignmentEnumeration.map (fun reference => districts.prefixMoment observed root reference node))

/-- District prefix equations have equal lower and upper endpoints, so
their feasible support catalogue applies to every rational linear response. -/
theorem districtProblem_exactMoments (observed : FiniteProbRecord S.Assignment) (root : Fin districts.rootCount) :
    (districts.districtProblem observed root).HasExactMoments := by
  intro constraint listed
  rcases List.mem_flatMap.mp listed with ⟨node, _, mapped⟩
  rcases List.mem_map.mp mapped with ⟨reference, _, same⟩
  cases same
  exact SignedRatio.equiv_refl _

private theorem prefixMoment_iff (observed : FiniteProbRecord S.Assignment) (laws : districts.ResponseLaws)
    (reference : S.Assignment) (node : Fin S.count) :
    (districts.prefixMoment observed (districts.childRoot node) reference node).LawHolds
      ⟨laws (districts.childRoot node)⟩ ↔ districts.prefixRow laws observed reference node :=
  crossMoment_iff _ _ _ _ _ rfl

/-- The compiled rows for one factor agree exactly with its share of the
fitting characterization. The other factor laws are immaterial here. -/
theorem districtMoments_iff (observed : FiniteProbRecord S.Assignment) (laws : districts.ResponseLaws)
    (root : Fin districts.rootCount) :
    (∀ constraint ∈ (districts.districtProblem observed root).intervals, constraint.LawHolds ⟨laws root⟩) ↔
      ∀ reference node, districts.childRoot node = root → districts.prefixRow laws observed reference node := by
  constructor
  · intro moments reference node owned
    subst root
    apply (districts.prefixMoment_iff observed laws reference node).mp
    apply moments
    apply List.mem_flatMap.mpr
    refine ⟨node, List.mem_filter.mpr ⟨List.mem_finRange node, decide_eq_true rfl⟩, ?_⟩
    exact List.mem_map_of_mem (S.assignmentEnumeration_complete reference)
  · intro rows constraint listed
    rcases List.mem_flatMap.mp listed with ⟨node, listedNode, listedMoment⟩
    rcases List.mem_map.mp listedMoment with ⟨reference, _listedReference, same⟩
    cases same
    have owned : districts.childRoot node = root := of_decide_eq_true (List.mem_filter.mp listedNode).2
    subst root
    exact (districts.prefixMoment_iff observed laws reference node).mpr (rows reference node rfl)

/-- Every actual factor law uses only grid labels, even if its presentation
has zero or repeated atom weights. -/
theorem districtLaw_supported (observed : FiniteProbRecord S.Assignment) (root : Fin districts.rootCount)
    (law : Distro (districts.responseLatent.Value root)) :
    law.AlmostSurely (fun table => table ∈ (districts.districtProblem observed root).cells) :=
  fun atom _listed _positive => districts.districtGrid_complete root atom.1

/-- Collect one certified output per finite coordinate, or retain the first
actual failure and its coordinate. Each visited decision is made once. -/
private def collectFactors {n : Nat} {Good Bad : Fin n → Type}
    (check : (root : Fin n) → Sum (Good root) (Bad root)) :
    Sum ((root : Fin n) → Good root) (Sigma Bad) :=
  match n with
  | 0 => .inl (fun root => Fin.elim0 root)
  | n + 1 =>
    match check (Fin.last n) with
    | .inr failure => .inr ⟨Fin.last n, failure⟩
    | .inl last =>
      match collectFactors (fun root : Fin n => check root.castSucc) with
      | .inr ⟨root, failure⟩ => .inr ⟨root.castSucc, failure⟩
      | .inl earlier => .inl (Fin.lastCases last earlier)

def NativeFits (observed : FiniteProbRecord S.Assignment) (model : ProjectedHiddenDAGModel graph) : Prop :=
  ∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)

abbrev DistrictCertificate (observed : FiniteProbRecord S.Assignment) (root : Fin districts.rootCount) :=
  RationalLinear.Infeasibility (districts.districtProblem observed root).cells.length
    (districts.districtProblem observed root).rows

/-- A feasible result includes the independent laws and their actual native
realization. A refutation identifies one infeasible district, which excludes
every native model in the original projected class. -/
inductive FitResult (observed : FiniteProbRecord S.Assignment) where
  | feasible (factors : (root : Fin districts.rootCount) → (districts.districtProblem observed root).CompatibleLaw)
      (fits : NativeFits observed (districts.asProjectedModel fun root => (factors root).distro.record))
  | incompatible (root : Fin districts.rootCount) (certificate : districts.DistrictCertificate observed root)
      (excluded : ∀ model : ProjectedHiddenDAGModel graph, ¬ NativeFits observed model)

def solveFit (observed : FiniteProbRecord S.Assignment) : districts.FitResult observed :=
  let check (root : Fin districts.rootCount) :
      Sum (districts.districtProblem observed root).CompatibleLaw (districts.DistrictCertificate observed root) :=
    match (districts.districtProblem observed root).solvePruned with
    | .feasible law => .inl law
    | .infeasible certificate => .inr certificate
  match collectFactors check with
  | .inl factors => .feasible factors (by
      let laws : districts.ResponseLaws := fun root => (factors root).distro.record
      apply (districts.nativeFit_iff_prefixRows laws observed).mpr
      intro reference node
      let root := districts.childRoot node
      exact (districts.districtMoments_iff observed laws root).mp (factors root).moments reference node rfl)
  | .inr ⟨root, certificate⟩ => .incompatible root certificate (by
      intro original fits
      let laws := districts.lawsOfNative original
      have rows := (districts.nativeFit_iff_prefixRows laws observed).mp (fun event =>
        QProb.equiv_trans (districts.lawsOfNative_observationalValue original event) (fits event))
      let law : Distro (districts.responseLatent.Value root) := ⟨laws root⟩
      letI := districts.responseLatent.valueDecidableEq root
      exact (districts.districtProblem observed root).refutation_not_realizable certificate
        ⟨law, districts.districtLaw_supported observed root law,
          (districts.districtMoments_iff observed laws root).mpr (fun reference node _ => rows reference node)⟩)

def FitResult.isFeasible {districts : CliqueDistrictPartition graph}
    {observed : FiniteProbRecord S.Assignment} (result : districts.FitResult observed) : Bool :=
  match result with
  | .feasible .. => true
  | .incompatible .. => false

/-- The executable tag decides existence over the entire original class. -/
theorem solveFit_feasible_iff (observed : FiniteProbRecord S.Assignment) :
    (districts.solveFit observed).isFeasible = true ↔ ∃ original : ProjectedHiddenDAGModel graph, NativeFits observed original := by
  cases districts.solveFit observed with
  | feasible factors fits =>
    exact ⟨fun _ => ⟨districts.asProjectedModel (fun root => (factors root).distro.record), fits⟩, fun _ => rfl⟩
  | incompatible root certificate excluded =>
    exact ⟨fun empty => Bool.noConfusion empty,
      fun ⟨original, fits⟩ => False.elim (excluded original fits)⟩

end Thesis.Causality.CliqueDistrictPartition
