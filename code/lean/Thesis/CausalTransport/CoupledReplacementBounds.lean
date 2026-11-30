import Thesis.CausalTransport.CoupledExperimentLedger
import Thesis.Probability.Distros.PartialMomentZeroSupport

/-!
# Which replacements are safe under every supported coupling?

For a fixed legal test the signed risk change is one integer expectation,
the new indicator minus the old indicator on the same joint unit.
Optimizing that objective over the ledger's finite exact moment problem
gives two actual attaining host populations. A tolerance failure therefore
supplies a compatible population and the test it violates.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}

def Host.change (host : Host setup) (test : Test I O V J P W E firstWorlds nextWorlds) : SignedRatio :=
  SignedRatio.sub (host.risk (.after, test)).toSignedRatio (host.risk (.before, test)).toSignedRatio

/-- Integer score whose expectation is the signed native risk change. -/
def Setup.changeResponse (setup : Setup I O V J P W E)
    (test : Test I O V J P W E firstWorlds nextWorlds) (cell : setup.Cell) : Int :=
  eventResponse (setup.verdict (.after, test)) cell - eventResponse (setup.verdict (.before, test)) cell

private theorem change_expectation (setup : Setup I O V J P W E) (law : Distro setup.Cell)
    (test : Test I O V J P W E firstWorlds nextWorlds) :
    SignedRatio.Equiv (law.rationalExpectation (integerResponse (setup.changeResponse test)))
      (SignedRatio.sub (law.record.probVal (setup.verdict (.after, test))).toSignedRatio
        (law.record.probVal (setup.verdict (.before, test))).toSignedRatio) := by
  let before := eventResponse (setup.verdict (.before, test))
  let after := eventResponse (setup.verdict (.after, test))
  refine SignedRatio.equiv_trans (law.rationalExpectation_congr _
    (fun cell => SignedRatio.sub (integerResponse after cell) (integerResponse before cell)) ?_) ?_
  · intro cell
    simp [before, after, integerResponse, Setup.changeResponse, SignedRatio.Equiv, SignedRatio.sub,
      SignedRatio.add, SignedRatio.neg, Int.sub_eq_add_neg]
  · exact SignedRatio.equiv_trans (law.rationalExpectation_sub _ _)
      (ratio_sub_congr (eventResponse_expectation law _) (eventResponse_expectation law _))

theorem Host.change_eq_expectation (host : Host setup)
    (test : Test I O V J P W E firstWorlds nextWorlds) :
    SignedRatio.Equiv (host.change test)
      (host.responseLaw.rationalExpectation (integerResponse (setup.changeResponse test))) :=
  SignedRatio.equiv_trans (ratio_sub_congr
    (QProb.toSignedRatio_congr (host.risk_eq_responseLaw (.after, test)))
    (QProb.toSignedRatio_congr (host.risk_eq_responseLaw (.before, test))))
    (SignedRatio.equiv_symm (change_expectation setup host.responseLaw test))

structure SharpChange (ledger : Ledger setup firstWorlds nextWorlds)
    (test : Test I O V J P W E firstWorlds nextWorlds) where
  lower : SignedRatio
  upper : SignedRatio
  lowHost : Host setup
  highHost : Host setup
  lowFits : ledger.Fits lowHost
  highFits : ledger.Fits highHost
  lowerAttained : SignedRatio.Equiv (lowHost.change test) lower
  upperAttained : SignedRatio.Equiv (highHost.change test) upper
  bounds : ∀ host, ledger.Fits host → SignedRatio.LE lower (host.change test) ∧
    SignedRatio.LE (host.change test) upper

inductive ChangeResult (ledger : Ledger setup firstWorlds nextWorlds)
    (test : Test I O V J P W E firstWorlds nextWorlds) where
  | infeasible (excluded : ¬ ∃ host, ledger.Fits host)
  | bounded (sharp : SharpChange ledger test)

private theorem Ledger.excludes (ledger : Ledger setup firstWorlds nextWorlds)
    (excluded : ¬ Nonempty ledger.problem.CompatibleLaw) : ¬ ∃ host, ledger.Fits host := by
  rintro ⟨host, fits⟩
  letI := setup.cellAlphabet.labels.decidableEq
  exact excluded ⟨ledger.problem.completeLaw host.responseLaw (ledger.full_support _)
    ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits host).mp fits))⟩

private theorem Ledger.realize_change (ledger : Ledger setup firstWorlds nextWorlds)
    (law : ledger.problem.CompatibleLaw) (test : Test I O V J P W E firstWorlds nextWorlds) :
    SignedRatio.Equiv ((ledger.realize law).change test)
      (law.distro.rationalExpectation (integerResponse (setup.changeResponse test))) := by
  have equal := (ledger.realize law).change_eq_expectation test
  simpa only [Ledger.realize, Host.ofLaw, Host.responseLaw, Distro.rationalExpectation_map, id_eq] using equal

def Ledger.solveChange (ledger : Ledger setup firstWorlds nextWorlds)
    (test : Test I O V J P W E firstWorlds nextWorlds) : ChangeResult ledger test :=
  letI := setup.cellAlphabet.labels.decidableEq
  match ledger.problem.boundsZeroSupport (setup.changeResponse test) with
  | .error excluded => .infeasible (ledger.excludes excluded)
  | .ok sharp => .bounded
    { lower := sharp.lower
      upper := sharp.upper
      lowHost := ledger.realize sharp.lowerLaw
      highHost := ledger.realize sharp.upperLaw
      lowFits := ledger.realize_fits sharp.lowerLaw
      highFits := ledger.realize_fits sharp.upperLaw
      lowerAttained := SignedRatio.equiv_trans (ledger.realize_change sharp.lowerLaw test)
        sharp.lower_attained
      upperAttained := SignedRatio.equiv_trans (ledger.realize_change sharp.upperLaw test)
        sharp.upper_attained
      bounds := by
        intro host fits
        have within := sharp.bounds host.responseLaw (ledger.full_support _)
          ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits host).mp fits))
        have change := host.change_eq_expectation test
        exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) change).mpr within.1,
          (SignedRatio.le_congr change (SignedRatio.equiv_refl _)).mpr within.2⟩ }

def Within (tolerance : QProb) (difference : SignedRatio) : Prop :=
  SignedRatio.LE (SignedRatio.neg tolerance.toSignedRatio) difference ∧
    SignedRatio.LE difference tolerance.toSignedRatio

instance (tolerance : QProb) (difference : SignedRatio) : Decidable (Within tolerance difference) := by
  unfold Within
  infer_instance

private inductive TestCheck (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : List (Test I O V J P W E firstWorlds nextWorlds)) where
  | safe (holds : ∀ test ∈ tests, ∀ host, ledger.Fits host → Within tolerance (host.change test))
  | counterexample (test : Test I O V J P W E firstWorlds nextWorlds) (listed : test ∈ tests)
      (host : Host setup) (fits : ledger.Fits host) (violates : ¬ Within tolerance (host.change test))

private def checkTests (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (sharp : ∀ test, SharpChange ledger test) :
    (tests : List (Test I O V J P W E firstWorlds nextWorlds)) → TestCheck ledger tolerance tests
  | [] => .safe (fun _ listed => False.elim (List.not_mem_nil listed))
  | test :: rest =>
    let bounds := sharp test
    if lowerOK : SignedRatio.LE (SignedRatio.neg tolerance.toSignedRatio) bounds.lower then
      if upperOK : SignedRatio.LE bounds.upper tolerance.toSignedRatio then
        match checkTests ledger tolerance sharp rest with
        | .safe later => .safe (fun other listed host fits =>
          (List.mem_cons.mp listed).elim
            (fun same => same.symm ▸
              ⟨SignedRatio.le_trans lowerOK (bounds.bounds host fits).1,
                SignedRatio.le_trans (bounds.bounds host fits).2 upperOK⟩)
            (fun inTail => later other inTail host fits))
        | .counterexample t listed host fits violates => .counterexample t (List.mem_cons_of_mem _ listed) host fits violates
      else .counterexample test (List.mem_cons_self ..) bounds.highHost bounds.highFits (fun claimed =>
        upperOK ((SignedRatio.le_congr bounds.upperAttained (SignedRatio.equiv_refl _)).mp claimed.2))
    else .counterexample test (List.mem_cons_self ..) bounds.lowHost bounds.lowFits (fun claimed =>
      lowerOK ((SignedRatio.le_congr (SignedRatio.equiv_refl _) bounds.lowerAttained).mp claimed.1))

inductive ReplacementResult (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : List (Test I O V J P W E firstWorlds nextWorlds)) where
  | infeasible (excluded : ¬ ∃ host, ledger.Fits host)
  | safe (reference : Host setup) (fits : ledger.Fits reference)
      (bounds : ∀ test ∈ tests, SharpChange ledger test)
      (holds : ∀ test ∈ tests, ∀ host, ledger.Fits host → Within tolerance (host.change test))
  | counterexample (test : Test I O V J P W E firstWorlds nextWorlds) (listed : test ∈ tests)
      (witness : Host setup) (fits : ledger.Fits witness)
      (violates : ¬ Within tolerance (witness.change test))
      (bounds : ∀ other ∈ tests, SharpChange ledger other)

/-- Always check the evidence, even if the suite is empty. In either
feasible branch callers can obtain sharp bounds for any listed test. -/
def Ledger.checkReplacement (ledger : Ledger setup firstWorlds nextWorlds)
    (tolerance : QProb) (tests : List (Test I O V J P W E firstWorlds nextWorlds)) :
    ReplacementResult ledger tolerance tests :=
  letI := setup.cellAlphabet.labels.decidableEq
  match ledger.problem.solveZeroSupport with
  | .error excluded => .infeasible (ledger.excludes excluded)
  | .ok law =>
    let sharp test :=
      match ledger.solveChange test with
      | .bounded bounds => bounds
      | .infeasible excluded => False.elim (excluded ⟨ledger.realize law, ledger.realize_fits law⟩)
    match checkTests ledger tolerance sharp tests with
    | .safe holds => .safe (ledger.realize law) (ledger.realize_fits law) (fun test _ => sharp test) holds
    | .counterexample test listed host fits violates =>
      .counterexample test listed host fits violates (fun other _ => sharp other)

end Thesis.Causality.CoupledSerialHost
