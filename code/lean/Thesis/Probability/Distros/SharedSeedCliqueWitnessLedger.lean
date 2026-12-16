import Thesis.Probability.Distros.SharedSeedCliqueWitnessOdds
import Thesis.Probability.Distros.SharedSeedOddsProductLedger

/-!
# Proposal ledger for the clique witness

The correcting components are deterministic and preserve their label.
Only the chosen product contributes to rejection and accepted transfers.
The output equal to its center has the same joint (tag, output) mass
as the uniform accepted baseline of the full protocol. This is the
normalization that produces the two powers of code size in the cubic
entropy term.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance cliqueLedgerDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩)

local notation "model" => code.cliqueProduct many parameter
local notation "center" => code.bestCenter

include small in
/-- The modal map is the identity on the accepted labels. It still
has the code's total fallback on labels outside the support grid. -/
theorem cliqueProduct_modal (z : Word n) (listed : z ∈ code.grid.cells) : code.modal model z = z :=
  code.oddsWitness_modal center (code.cliqueOdds many parameter) code.bestCenter_in (code.cliqueOdds_lt_one many parameter small) z listed

/-- Any event vanishing on the deterministic copies receives its
entire mass from the designated product. No condition is imposed at
unlisted labels, which have zero total seed mass. -/
theorem cliqueProduct_tagged_mass (event : Event (Word n × Word n))
    (off : ∀ z ∈ code.grid.cells, z ≠ center → event (z,z) = false) :
    QProb.Equiv ((model).tagged.probVal event)
      (QProb.mul ((model).seed.pmf center) (((model).component center).probVal (fun w => event (center,w)))) :=
  code.oddsWitness_tagged_mass center (code.cliqueOdds many parameter) code.bestCenter_in event off

include small in
/-- For this witness the modal law has precisely the seed-law cost.
The duplicate center atom is combined by label in both laws. -/
theorem cliqueProduct_saving_eq_modal :
    Equiv (code.naturalSaving model) (code.modalSaving model) :=
  code.oddsWitness_saving_eq_modal center (code.cliqueOdds many parameter) code.bestCenter_in (code.cliqueOdds_lt_one many parameter small)

/-- Weighted mass of the center under the chosen product. -/
def witnessCenterMass : QProb := QProb.mul ((model).seed.pmf center)
  (((model).component center).probVal (singletonEvent center))

/-- Only the non-deterministic product contributes to rejection. -/
theorem cliqueProduct_rejection_mass :
    QProb.Equiv (code.rejection model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (complement code.accept))) :=
  code.oddsWitness_rejection_mass center (code.cliqueOdds many parameter) code.bestCenter_in

include small in
/-- The complete rejection ledger of the witness. Non-center entries
vanish, including entries of zero seed weight. -/
theorem cliqueProduct_rejection_at (word : Word n) :
    QProb.Equiv (code.rejectionAt model word) (if word = center then code.rejection model else QProb.zero) :=
  code.oddsWitness_rejection_at center (code.cliqueOdds many parameter) code.bestCenter_in (code.cliqueOdds_lt_one many parameter small) word

include small in
/-- Only the non-deterministic product moves accepted mass. -/
theorem cliqueProduct_transfer_mass :
    QProb.Equiv (code.transfer model) (QProb.mul ((model).seed.pmf center)
      (((model).component center).probVal (fun w => code.accept w && decide (w ≠ center)))) :=
  code.oddsWitness_transfer_mass center (code.cliqueOdds many parameter) code.bestCenter_in (code.cliqueOdds_lt_one many parameter small)

include small in
/-- At the center all accepted movement is outgoing. It is the only
live source of accepted transfers. -/
theorem cliqueProduct_transfer_center :
    QProb.Equiv (code.transferFrom model center) (code.transfer model) ∧
      QProb.Equiv (code.transferTo model center) QProb.zero :=
  code.oddsWitness_transfer_center center (code.cliqueOdds many parameter) code.bestCenter_in (code.cliqueOdds_lt_one many parameter small)

/-- The weighted center singleton equals the unconditional accepted
mass of one cell. This uses full proposal semantics. -/
theorem witnessCenterMass_eq {threshold : QProb} (fit : code.Feasible model threshold) :
    QProb.Equiv (code.witnessCenterMass many parameter) (code.baseline model) :=
  code.oddsWitness_center_mass_eq center (code.cliqueOdds many parameter) code.bestCenter_in fit

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
