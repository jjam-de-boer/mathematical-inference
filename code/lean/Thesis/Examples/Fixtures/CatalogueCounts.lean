import Thesis.Examples.Fixtures.CatalogueModels
import Thesis.CausalTransport.CatalogueInference

/-!
# Joint counts shared by the binary catalogue and sampling examples

The bins follow the full assignment order, including zero-count cells.
The paired Beta prior and the saturated table prior score the same joint
histogram. The separate marginal score illustrates the different event
obtained by forgetting which observations are paired.
-/

namespace Thesis.Causality.Examples.CatalogueInference

open Probability Probability.Distros BinaryBow
open Causality.CatalogueInference

/-- Regime B on the chain's `do` table, using each SCM's predicted masses.
This is callable; it does not by itself zero the bow the way Regime A does. -/
def chainDoBins : List Nat :=
  signature.assignmentEnumeration.map fun a =>
    if decide (a x = true) && decide (a y = true) then 6 else 0

def labels : List signature.Assignment := signature.assignmentEnumeration

/-- Give each diagonal joint cell count three and each off-diagonal cell count zero. -/
def countOf (a : signature.Assignment) : Nat :=
  if decide (a x = a y) then 3 else 0

/-- Store the common complete joint histogram in the signature's assignment order. -/
def bins : List Nat := labels.map countOf

/-- Declare Dirichlet(1,1,1,1) on the saturated joint alphabet. -/
def uniformAlphas : List QProb := [QProb.one, QProb.one, QProb.one, QProb.one]

/-- The saturated prior has positive total parameter mass. -/
theorem uniformAlphas_pos : 0 < (QProb.listSum uniformAlphas).num := by
  decide

/-- Score the complete joint histogram under the saturated Dirichlet-multinomial law. -/
def saturatedMass : QProb :=
  dirichletMultinomialMass bins.sum uniformAlphas uniformAlphas_pos bins

/-- Sum the common joint counts over assignments with the selected node false. -/
def marginFalse (node : Fin signature.count) : Nat :=
  (labels.zip bins).foldl (fun acc p =>
    acc + if decide (p.1 node = false) then p.2 else 0) 0

/-- Sum the same joint counts over assignments with the selected node true. -/
def marginTrue (node : Fin signature.count) : Nat :=
  (labels.zip bins).foldl (fun acc p =>
    acc + if decide (p.1 node = true) then p.2 else 0) 0

/-- Declare the uniform Beta(1,1) prior for one binary parameter. -/
def twoAlphas : List QProb := [QProb.one, QProb.one]

/-- Each binary prior has positive total parameter mass. -/
theorem twoAlphas_pos : 0 < (QProb.listSum twoAlphas).num := by
  decide

/-- The former score is retained only as a regression witness. It is the
probability of two marginal histograms, an event that forgets their pairing.
It must not be compared against a saturated *joint*-histogram likelihood. -/
def marginalHistogramsMass : QProb :=
  QProb.mul
    (dirichletMultinomialMass (marginFalse x + marginTrue x) twoAlphas twoAlphas_pos
      [marginFalse x, marginTrue x])
    (dirichletMultinomialMass (marginFalse y + marginTrue y) twoAlphas twoAlphas_pos
      [marginFalse y, marginTrue y])

/-- Independent uniform Beta parameters generate two independent Pólya
histories, which are paired by trial before counting. This scores exactly
the same joint table as `saturatedMass`, including which X and Y observations
occurred together. The generic construction is a normalized sampling law;
no numerical correction constant is inserted in this example. -/
def independenceMass : QProb :=
  pairedDirichletCountMass twoAlphas twoAlphas twoAlphas_pos twoAlphas_pos bins

set_option maxHeartbeats 2000000 in
/-- Three `00` and three `11` records constrain the pairing as well as both
margins. The missing pairing event has probability `1/20`; omitting it
would multiply this hypothesis's Bayes factor by twenty. -/
theorem independence_joint_likelihood :
    QProb.Equiv independenceMass ⟨1, 980, by decide⟩ := by decide +kernel

/-- The historical product scores the two margins and equals 1/49, demonstrating the
different observed event. -/
theorem marginal_histogram_score :
    QProb.Equiv marginalHistogramsMass ⟨1, 49, by decide⟩ := by decide +kernel

/-- The saturated model scores the complete six-record joint histogram with probability 1/84. -/
theorem saturated_joint_likelihood :
    QProb.Equiv saturatedMass ⟨1, 84, by decide⟩ := by decide +kernel

/-- Construct empirical frequencies only for display. This table is not a
posterior-predictive law or a population-law observation. -/
def countLaw : FiniteProbRecord signature.Assignment :=
  recordOfCounts labels bins
    (by simp [bins, labels, List.length_map])
    (by decide +kernel)

end Thesis.Causality.Examples.CatalogueInference
