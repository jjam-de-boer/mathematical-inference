import Thesis.Causality.SharedSeedNativeSwitch
import Thesis.Causality.SharedSeedParitySwitch
import Thesis.Causality.SharedSeedParitySwitchSeparation
import Thesis.Causality.FiniteSymmetry
import Thesis.Causality.OrbitMomentEntropy
import Thesis.Causality.SymmetryEntropy
import Thesis.Causality.SymmetryEntropyBounds
import Thesis.Causality.ModelSymmetry
import Thesis.Causality.CurrentBeliefCounterfactual
import Thesis.Causality.CertifiedQuery
import Thesis.Causality.CurrentBelief
import Thesis.Causality.IndependentBeliefUpdate
import Thesis.Causality.CausalAbstraction
import Thesis.Causality.CausalAbstractionProtocol
import Thesis.Causality.CausalUrnTickets
import Thesis.Causality.CausalUrnFreshness
import Thesis.Causality.QualitativeTiesToPolynomial
import Thesis.Causality.QualitativeTieLocalTime
import Thesis.Causality.QualitativeTiesToSparse
import Thesis.Causality.QualitativeTieComplexity
import Thesis.Causality.QualitativeTieBitTime
import Thesis.Causality.QualitativeTieLocalExecution
import Thesis.Causality.BoundedArithmeticTies
import Thesis.Causality.PolynomialToQualitativeTies
import Thesis.Causality.FixedMeasurementArithmetic
import Thesis.Causality.FixedMeasurementIdentification
import Thesis.Causality.ResponseParityReplay
import Thesis.Causality.ResponseParityRouting
import Thesis.Causality.ResponseParityThreeRouting
import Thesis.Causality.ResponseParityCommonScale
import Thesis.Causality.ResponseParityEqualQuotas
import Thesis.Causality.ResponseParityMenu
import Thesis.Causality.ResponseParityMaskedRouting
import Thesis.Causality.ResponseParityPairQuotas
import Thesis.Causality.CausalUrnExperimentalLaw
import Thesis.Causality.QualitativeExperimentFactorization
import Thesis.Causality.QualitativeExperimentRoundTrip
import Thesis.Causality.CausalUrnConditioning
import Thesis.Causality.CausalUrnRenaming
import Thesis.Causality.CausalRemainder
import Thesis.Causality.CausalAbstractionQuery
import Thesis.Causality.CausalAbstractionValue
import Thesis.Causality.Graph
import Thesis.Causality.NodeSetCardinality
import Thesis.Causality.NodeSetEnumeration
import Thesis.Causality.Derivation
import Thesis.Causality.Model
import Thesis.Causality.SelectedAssignment
import Thesis.Causality.SelectedEntropy
import Thesis.Causality.HardIntervention
import Thesis.Causality.QualitativeDoCalculus
import Thesis.Causality.WorldTicket
import Thesis.Causality.QualitativeCausalScale
import Thesis.Causality.SharedResponseTables
import Thesis.Causality.SharedResponseModel
import Thesis.Causality.TaggedResponseModel
import Thesis.Causality.FeedForwardSCM
import Thesis.Causality.PartialAccessSCM
import Thesis.Causality.Identification
import Thesis.Causality.HedgeQuery
import Thesis.Causality.KernelConditioning
import Thesis.Causality.ConditionalCounterexampleWitness
import Thesis.Causality.CoordinateAssignment
import Thesis.Causality.LocalEventComparison
import Thesis.Causality.PrivateNoise
import Thesis.Causality.PrivateNoiseNonInfluence
import Thesis.Causality.PrivateNoiseResponse
import Thesis.Causality.SharedNoise
import Thesis.Causality.SharedNoiseSemantics
import Thesis.Causality.PrivateNoiseClosure
import Thesis.Causality.ValueRefinement
import Thesis.Causality.BinaryEncoding
import Thesis.Causality.BinaryRecoding
import Thesis.Causality.ValueRefinementConditional
import Thesis.Causality.ValueRefinementMarginal
import Thesis.Causality.IdentificationSearch
import Thesis.Causality.ComponentConnectivity
import Thesis.Causality.ReachabilityCorrectness
import Thesis.Causality.FiniteLabelledRepetition
import Thesis.Causality.FiniteListReplacement
import Thesis.Causality.PetriNet
import Thesis.Causality.PetriControl
import Thesis.Causality.PetriPredecessors
import Thesis.Causality.PetriWordRequirements
import Thesis.Causality.PetriWordCompletion
import Thesis.Causality.PetriControlWordCompletion
import Thesis.Causality.PetriExactEndpointReduction
import Thesis.Causality.PetriCharacteristicAnalysis
import Thesis.Causality.PetriBoundedRefinement
import Thesis.Causality.PetriComponentRefinement
import Thesis.Causality.PetriReversal
import Thesis.Causality.CoordinateBoxes
import Thesis.Causality.CoordinateBoxScan
import Thesis.Causality.PetriCoverability
import Thesis.Causality.PetriCoverabilityScan
import Thesis.Causality.PetriCoverabilitySearch
import Thesis.Causality.PetriPartialCoverability
import Thesis.Causality.PetriControlCoverability
import Thesis.Causality.PetriControlPartialCoverability
import Thesis.Causality.PetriPumping
import Thesis.Causality.PetriControlReversal
import Thesis.Causality.PetriControlPumping
import Thesis.Causality.IntegerFeasibility
import Thesis.Causality.IntegerCarryLoops
import Thesis.Causality.IntegerLargeSolution
import Thesis.Causality.IntegerCoordinateClassification
import Thesis.Causality.IdentificationRank
import Thesis.Causality.HedgeSelectionSearch
import Thesis.Causality.ConditionalUniqueness
import Thesis.Causality.IdentificationKernel
import Thesis.Causality.ConditionalIdentificationKernel
import Thesis.Causality.Reductions
import Thesis.Causality.KernelTableSCM
import Thesis.Causality.KernelOrbitRewrite
import Thesis.Causality.HiddenPathSearch
import Thesis.Causality.HiddenCommonCauseSearch
import Thesis.Causality.LatentRationalCPT
import Thesis.Causality.LatentTableResponse
import Thesis.Causality.LatentTableBlockResponse
import Thesis.Causality.LatentTableCounterexample
import Thesis.Causality.CompactHiddenDAG
import Thesis.Causality.LatentRootDAG
import Thesis.Causality.LatentRootProjection
import Thesis.Causality.CliqueRootGraph
import Thesis.Causality.CliqueForestParity
import Thesis.Causality.ArticulationSearch
import Thesis.Causality.LatentRootGrouping
import Thesis.Causality.ParitySourceFactorization
import Thesis.Causality.ParitySourceSupport
import Thesis.Causality.OppositeBowParity
import Thesis.Causality.CliqueDistrictFitting
import Thesis.Causality.PairRoot
import Thesis.Causality.PairRootUniqueness
import Thesis.Causality.PairRootChannels
import Thesis.Causality.PairRootChannelsEnvironment
import Thesis.Causality.Semantics
import Thesis.Causality.SupportAwareSemantics
import Thesis.Causality.ProbabilityStatus
import Thesis.Causality.SupportAwareTerms
import Thesis.Causality.ObservationalSupport
import Thesis.Causality.AlmostSureIntervention
import Thesis.Causality.ConsistencyBounds
import Thesis.Causality.BinaryBowModel
import Thesis.Causality.BinaryBowEndpoints
import Thesis.Causality.BinaryBowMixture
import Thesis.Causality.BinaryInstrumental.Profiles
import Thesis.Causality.BinaryInstrumental.Coupling
import Thesis.Causality.BinaryInstrumental.Transportation
import Thesis.Causality.BinaryInstrumental.RiskEvents
import Thesis.Causality.BinaryInstrumental.Response
import Thesis.Causality.BinaryInstrumental.Model
import Thesis.Causality.Admissibility
import Thesis.Causality.UsedConditionalAdmissibility
import Thesis.Causality.SupportAwareKernelAlgebra
import Thesis.Causality.PositiveDerivationSupport
import Thesis.Causality.ProbabilityTermEquality
import Thesis.Causality.ProbabilityTermCode
import Thesis.Causality.DerivationCode
import Thesis.Causality.DerivationLinearization
import Thesis.Causality.PrimitiveAtomCode
import Thesis.Causality.ProbabilityTermEnumeration
import Thesis.Causality.DerivationEnumeration
import Thesis.Causality.CodeEnumerationCounts
import Thesis.Causality.CodeSearchPreflight
import Thesis.Causality.CodeSearchMetadata
import Thesis.Causality.ModalDerivation
import Thesis.Causality.Modalities
import Thesis.Causality.ConservativeLearning
import Thesis.Causality.Forgetting
import Thesis.Causality.Structural
import Thesis.Causality.EndpointSemantics
import Thesis.Causality.Counterfactual
import Thesis.Causality.Multiworld
import Thesis.Causality.CounterfactualFactualReadout
import Thesis.Causality.ExecutedMultiworld
import Thesis.Causality.ModalRealization
import Thesis.Causality.ModalCounterfactual
import Thesis.Causality.EndpointAgreement
import Thesis.Causality.ModeTheory
import Thesis.Causality.ExtensionalMode
import Thesis.Causality.ModeIndexedIdentification

/-!
# Finite causal syntax, models and executed states

This facade reexports causal foundations. Semantic soundness and
identification completeness are assembled in `Thesis.CausalTransport`.
Implementations should import focused foundational modules.

## Question, Domain, Transformations and composition, Relations, Calibration

**Question.** What will a declared setting produce, possibly conditional on
supported evidence in the resulting experiment?

**Domain.** Each experimental urn carries complete assignments of finite
variables, including unrecorded ones. Earlier input slots specify the full
causal structure.

**Transformations and composition.** Hard settings replace the selected local
instructions. At a coarser scale, retain the indicated readout laws under the
mapped settings. Replacement also requires coverage of the original class
and bounds over admitted host installations.

**Relations.** Declared input slots refer only to strictly earlier stages.
`FiniteHiddenDAG.ofEarlierInputs` derives graph edges and their acyclicity
witness from that data. Hard settings take effect. For an unset node, its
parents suffice within each supported complete earlier history. In a fixed
regime, any supported parent row agrees across settings leaving the node
unset.

**Calibration.** One shared urn scale compares the supported experimental
laws. `QualitativeExperimentRepresentation` reconstructs a causal urn game
exactly when the three causal requirements hold. Undefined evidence remains
distinct from a defined outcome with probability zero.

## Queries and identification programs

A useful reading order is `Graph`, `Derivation`, `Model`, `SelectedEntropy`, `HardIntervention`,
`QualitativeDoCalculus`, `WorldTicket`, `QualitativeCausalScale`, `Semantics`, `SupportAwareSemantics` and `Identification`.
These define graph operations, kernel queries, interventions, probability
terms and their partial interpretation. Defined zero and an undefined
conditional remain distinct. Qualitative kernel comparisons transport existing
do-calculus identities along the finite urn scale; they do not derive `do`
from urn axioms. `WorldTicket` names skip-and-continue readings of the
existing SCM; listing-bag sentences are corollaries of those readings.

`IdentificationKernel` implements current-kernel joint ID;
`ConditionalIdentificationKernel` implements IDC by repeated conditioner
exchange and a terminal joint call. `IdentificationSearch`,
`IdentificationRank` and their graph/search companions prove structural
properties and termination. The incorrect old recursion survives only in
`Examples.IdentificationRegression` as a checked negative example.

## Finite structural constructions

`CompactHiddenDAG`, `LatentRootDAG`, `PairRoot*`, `CliqueRootGraph` and
`LatentRootGrouping` describe finite hidden structures and actual independent
source encodings. `PrivateNoise*`, `SharedNoise*`, `ValueRefinement*` and
`LatentTable*` provide local countermodel constructions. Their statements
retain the required mechanism, support and observed-law conditions.

`BinaryBow*` and `BinaryInstrumental.Profiles` through
`BinaryInstrumental.Model` own the corresponding graph and response-model
foundations. Native bounds and classification belong to causal transport.

`ProbabilityTermCode`, `DerivationCode` and their enumeration companions
separate checked finite syntax from semantic interpretation.
`DerivationLinearization` preserves an existing proof's endpoints.
Admission checks retain their explicitly bounded catalogue; native support
checking is supplied downstream.

`PetriNet` supplies independent finite-counter execution semantics, exact
checking of supplied transition words, and execution composition.
`PetriPredecessors` preserves those words at larger sources and computes
the exact least source for one firing to cover a target. Token counts are
unbounded. `FiniteListReplacement` and `CoordinateBoxes` prove well-founded
splitting of finite work lists and preservation of uncovered-point coverage,
including overlapping boxes. `PetriCoverability` retains actual execution
witnesses under predecessor extension and proves exact coverability from a
supplied saturated witnessed basis.

`PetriWordRequirements` computes the least enabled counter source and its
actual endpoint for a supplied finite word. Every execution along that word
adds the same nonnegative surplus to both endpoints, so their unknown
coordinates cannot be filled independently. Prefix consumption guards are
retained even for zero overall effect. A separate regression distinguishes
a fresh finite resource supply for each repetition from one finite supply
that enables all repetitions. No partial-endpoint classifier or word search
is added by this exact supplied-word calculation.

`PetriWordCompletion` checks partially specified endpoints for that same
supplied word. Fixed coordinates are exact values, including zero. It returns
actual matching endpoints and their enabled execution, or refutes every
completion for the word. Source and target share one nonnegative surplus
per coordinate. Finite-control validation and searching for a word remain
separate.

`PetriControlWordCompletion` checks the whole literal control path before
completing counters, with fixed initial and final control states. It retains
the actual counter endpoints and their exact compiled execution. State-changing
paths are allowed; invalid paths or incompatible counters refute every
completion for that word. Searching for a word remains separate.

`PetriExactEndpointReduction` reduces partial exact endpoint reachability
to ordinary exact reachability. Setup and cleanup change only unspecified
counters. Constructing the compiled execution and decoding any successful
compiled word preserve actual original words and matching endpoints.

`PetriCharacteristicAnalysis` compiles sequences of controlled segments
into signed linear equations over natural counts and markings. Each run
supplies a solution. Arithmetic infeasibility rules out all runs, and
arithmetic coordinate bounds constrain their actual counts. Specified
bridges retain their full firing guards. Interior firing order still
requires a separate argument.

`PetriBoundedRefinement` splits a segment around a selected set of
literal edges. The removed occurrences become real bridges in their
original order. Both directions retain concrete runs, and a proved
occurrence bound gives a finite family of branches that the caller can
construct individually.

`PetriComponentRefinement` uses that splitter to decompose an allowed
control graph into strongly connected blocks. The crossing count is
strictly below the number of states. Filtering incompatible endpoints
and restricting each block's mask to its component preserve concrete
runs in both directions.

`CoordinateBoxScan` and `PetriCoverabilityScan` check finite supplied lists
with exact success and failure statements. Hits retain literal box contexts
or actual execution data; predecessor-scan failure certifies current basis
saturation. They do not iterate basis updates.

`PetriCoverabilitySearch` performs those updates by well-founded recursion,
computing a saturated witnessed basis and returning an actual covering
execution or a proof of non-coverability. There is no supplied token or word
cutoff. This solves coverability for finite Petri nets, with unbounded
natural markings; exact reachability and its causal-search integration
remain separate work.

`PetriReversal` exchanges consumption and production and reverses actual
execution words. `PetriPumping` decides whether a word can preserve an
entire finite source marking while increasing every selected coordinate,
using one coverability call. Its witnesses repeat with exact affine
endpoints; reverse-net witnesses also give original-net backward executions.
A negative answer does not establish boundedness of the selected places.
Partial endpoints and general reachability refinement are not supplied by
these tests.

`PetriControl` compiles a finite transition graph by adding one control
place per state, while retaining unbounded counter values. From a single
encoded control token, it preserves and reflects exact enabled executions
with the same word and decodes every reachable compiled endpoint. Its
coverability correspondence fixes the target control state exactly and
allows only counter overshoot. Arbitrary markings with several control
tokens have no claimed single-state meaning. This is a semantic compiler
bridge, without a new search.

`PetriControlCoverability` returns the existing classifier's result in the
original controlled counter space: the same word, an actual counter
endpoint and its exact target-state execution, or a proof excluding every
covering word. Its conversion decodes the arbitrary compiled endpoint.

`PetriPartialCoverability` finds a covering word from a partially specified
source by scanning the existing witnessed basis. Fixed source counters are
preserved exactly. A successful scan supplies finite values for the remaining
counters, a word and an actual endpoint. `PetriControlPartialCoverability`
uses the same procedure with exact initial and final control states.

`PetriControlReversal` reverses both the counter tables and the control edges,
commuting with compilation and retaining exact reversed words and endpoints.
`PetriControlPumping` decides returning growth at a supplied control state,
with original counter witnesses, exact affine repetition and backward words
obtained from the reversed system. Every counter must be preserved; only the
selected ones must strictly grow. An empty selection permits the empty word.
Failure still does not bound later reachable counters: moving once to another
state may enable unlimited growth without a returning pump. Partial-endpoint
queries and general exact reachability remain separate work.

## Modal, counterfactual and mode-theory interfaces

`Modalities`, `Structural` and `EndpointSemantics` describe actual edit paths,
current beliefs and accumulated interventions. `ModalRealization`,
`ModalCounterfactual` and `EndpointAgreement` connect executions to queries.
`ModeTheory` packages the named states and paths.
`ExtensionalMode` is the finished public mode (SCM and current belief);
records remain the workspace for compact `do` and stack inverses.
`ModeIndexedIdentification` separates the population observational law from
the current-belief law and restricts queries to declared interventions.
`CertifiedQuery` retains the actual source, model class and local support
domain. `Thesis.CausalTransport.CertifiedModeInference` connects these
certificates to guarded graphical identification; a graph-identified query
may still be mode-unsupported. `CurrentBelief` constructs a shared-response
SCM preserving every hard-intervention event law of any current belief.
Its complete bidirected projection makes the possible loss of source
independence explicit. `CurrentBeliefCounterfactual` also preserves the
coupling across worlds supplied by that belief and those mechanisms, with
undefined conditioning retained. `IndependentBeliefUpdate` proves a narrower update
class that does preserve independent sources: rectangular evidence, with
positive support in every factor. Compact workspace `do` does not declare
the allowed query family.

`Counterfactual`, `Multiworld` and `ExecutedMultiworld` own finite
counterfactual and shared-noise world evaluation. Their model classes,
support conditions and world-family hypotheses are stated at those owners.

`FiniteSymmetry` supplies finite group actions and their inverse-bearing
relabelings. `ModelSymmetry` checks coherence on node and value names,
latent inputs, and local structural equations. It derives interventional
equivariance after transforming both the forced values and the outcome
event. Invariance of a particular fixed experiment requires an additional
condition on that experiment.
-/
