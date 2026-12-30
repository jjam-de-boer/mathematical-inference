# Lean project instructions

## Working rules and publish checks

**Every applied edit to this file requires prior explicit user approval.**
Show the exact proposed changes in chat and wait for approval before
applying them. This applies to all sections. Approval of a task does not
constitute approval of future edits to this file. Distinguish proposed
changes from approved changes.

- Only `propext` and `Quot.sound` are permitted transitive kernel axioms.
  No choice, general propositional excluded middle, `sorryAx`,
  `Lean.ofReduceBool` or additional assumed axiom. Supplied finite
  decidability and Boolean/Nat case analysis are allowed.

Use the toolchain pinned by `code/lean/lean-toolchain`. Run these checks
from the repository root before publishing Lean changes:

```sh
python3 -B -m unittest discover -s code/lean/tools -p 'test_*.py'
cd code/lean
export LEAN_NUM_THREADS=1
lake build
lake build Thesis.AxiomAudit
```

Keep Python checks for build-tool behavior, audit coverage and meaningful
dependency boundaries. Keep mathematical statements and numerical
regressions checked in Lean. Use exact source snapshots only when the
historical text itself is the regression fixture. Compilation and Python
tests do not replace the kernel axiom audit.

## Scope and main results

This Lean 4 library is a constructive (Martin-Löf type theory) finitary
probability theory with finite rational weights, explicit zeros and
support-aware conditionals. Its qualitative requirements have distinct scopes.

State foundational rules in this order.

1. **Question.** Say what answer is sought and what evidence or settings
   the question uses.
2. **Domain.** Give an explicit presentation of the cases and distinctions
   the question can inspect.
3. **Transformations and composition.** State which changes of description
   preserve answers and how combined cases or measurements are evaluated.
4. **Relations.** State the order, dependence and agreement requirements
   that constrain the answer.
5. **Calibration.** State the reference points or unit used for numerical
   answers.

### Probability

- **Question.** How plausible is a claim among the cases that remain open
  given the evidence?
- **Domain.** The basic cases have an explicit `Fin n` presentation.
  Claims are decidable tests, and distinct cases may carry the same label.
- **Transformations and composition.** A permutation of interchangeable
  tickets preserves the judgment. Adding the same nonempty side choice to
  each ticket preserves every claim about the original ticket.
- **Relations.** Ties and strict comparisons are coherent. A claim is
  strictly more plausible when it gains an open case and retains all its
  previous cases. Equal counts tie by permutation symmetry.
- **Calibration.** Count ratios give zero to the empty event and one to
  the whole supported urn. Filtering gives conditioning and Bayes' rule.
  An empty filter gives no conditional.

### Causality and scale

- **Question.** What will an allowed hard setting produce, possibly given
  supported evidence in that experiment?
- **Domain.** Each supplied experimental urn has tickets carrying complete
  assignments of the declared variables, including unrecorded variables.
- **Transformations and composition.** Transport the full problem when
  renaming it. Coarse readouts add the masses of tickets they identify.
  Exact scale change preserves retained laws at corresponding covered
  settings. Replacement separately checks that each compatible original
  law has an installation and that every admitted installation passes the
  declared host tests and tolerances.
- **Relations.** A variable can read only inputs from strictly earlier
  stages, so directed cycles are impossible. A hard setting takes effect.
  For an unset variable, its parents suffice in each supported complete
  earlier history. Within one declared causal regime, settings that leave
  it unset agree at parent values supported in both. These rules
  characterize causal urn realization of the supplied experimental laws.
  Pearl's rules follow under their graph and local support conditions.
- **Calibration.** Use the same calibrated probability scale in all the
  covered settings. A replacement tolerance is a decision threshold.

### Information and entropy

- **Question.** How much information does a likelihood ratio express, or
  how many bits per position distinguish ordered records with specified
  label proportions?
- **Domain.** Use positive rational ratios or finite labelled urn laws.
  Record counts at each chosen length are finite.
- **Transformations and composition.** Scores add when ratios multiply.
  A grouped record is specified by its group sequence and the sequence
  within each group. The counts multiply, and each group's contribution
  per original position is weighted by its share of positions.
- **Relations.** Scores respect ratio order. The finite Wallis bound
  identifies the calibrated ordered-record rate with Shannon entropy.
  Grouping accounts for the coarse choice and the remaining uncertainty.
- **Calibration.** Doubling is one bit. A neutral ratio has zero score,
  and a certain label has zero uncertainty. Sharing this unit does not
  select a prior. Entropy, coding cost and learnability are declared
  selection criteria, separate from agreement across compatible laws.

A finished public mode is an SCM plus current belief. Compact
intervention and the modal stack stay on workspace records.

The main implemented results are:

- Finite probability laws, named distributions, moments and related inequalities.
  Explicit node-law recipes generate rational tables. A table may be a node's
  independent noise, or one table at each listed parent configuration of a
  child, giving the local kernel P(child | parents). Constraint recipes
  return certified feasibility or refutation. If any listed parent
  configuration is infeasible there is no kernel and no invented fallback
  row. Recipes do not identify a joint from observations and do not
  construct a graph posterior.
- When every graph parent configuration of a child is listed and the
  tables exist, those rows are the child's mechanism: independent noise
  per node, no extra confounding. Given parents = pa, the child's law
  is that row, zeros included. A missing graph parent configuration
  yields no model, not a uniform or maximum-entropy default.
- Entropy and information inequalities and continuity; Shannon characterization
  from explicit uncertainty requirements on finite rational vectors, recorded
  in exact logarithms (`ExactLog`).
  Constructive ideal maximum-entropy existence and uniqueness, and certified
  exactly feasible rational approximation. Selecting maximum entropy remains a
  further inference principle.
  Finite group averaging preserves orbit masses. Its exact entropy gain
  equals KL divergence from the original law to its average. Among
  invariant references with finite divergence, the average is the unique
  minimizing law. Missing reference support has its own outcome. Pinsker
  in bits gives certified rational bounds on every event change.
  Action-stable rational moment problems reduce to orbit masses, with
  mean log orbit size added to the reduced entropy. The exchangeable-bit
  fit uses `n+1` count cells and binomial weights. Its checker certifies
  an exact feasible rational law on full bit strings, including forced
  zeros. The objective gap covers every full law satisfying the declared
  count moments, including asymmetric laws.
  For independent Bernoulli bits conditional on a finite rational seed,
  a fixed Hamming-slice test trades acceptance rate against unconditional
  seed entropy per proposal. Certain acceptance and zero seed cost have
  sharp bounds. The two-bit slice has an exact frontier at every positive
  rational threshold, with rational attaining protocols. For binary
  acceptance sets excluding single flips, sharp quadratic and cubic
  terms have explicit quartic error. The converse covers every finite
  seed law meeting the at-least threshold. Rational witnesses give exact
  uniformity after acceptance. Given the code size, the exact cubic
  coefficient determines the largest local double-flip clique. Every
  input graph with an edge has a polynomial-size encoding of this kind.
  Positive rational targets with a unique heaviest word have a sharp
  log-weighted distance correction to the exact one-flip saving,
  with an explicit remainder of the next degree. For the code
  `00000`, `11000`, `00111` at masses `2/5`, `2/5`, `1/5`,
  the cubic coefficient is `25/16` in nats, with quartic error
  over every feasible rejection allocation. An earlier CLIQUE reduction
  uses shrinking rejection budgets and has vanishing saving. A second
  one-query CLIQUE reduction fixes the rejection budget at `1/3`, admits
  acceptance at least `2/3`, and requires an exactly uniform accepted law
  on an explicit binary codebook. A rational clique witness and an
  all-seed bound separate consecutive clique sizes at inverse-polynomial
  additive error in nats. The encoded decision is correct for every
  rational reply within tolerance of the supremum over all finite
  rational seed laws, including an unattained supremum. Binary range
  reduction and exact rational series give certified logarithm rounding.
  The reduction has polynomial bit-time bounds for parsing, query
  construction, rounding, and decision serialization, including the full
  serialized reply. See
  `Thesis.Probability.Distros.SharedSeedFixedRateReduction` and
  `Thesis.Probability.Distros.SharedSeedFixedRateReductionCost`.
  Fixed additive error remains open.
  In a three-bit hard-switch SCM, one seed law serves both settings.
  For the stated parity targets at certainty, the sharp seed cost rises
  from `3/2` to `2` bits when the first bit cannot read the switch.
  Through rejection `1/160`, the restricted cost is at least `7/4` bits.
  A responsive rational witness costs `3/2` bits and attains that
  positive rejection rate in both settings.
- Finite microcanonical, canonical and grand-canonical ensembles, physical
  degeneracy corrections and heat/work variation.
- Under explicit equilibrium, temperature calibration and a uniform Clausius
  heat-temperature law, independently specified thermodynamic entropy agrees
  with statistical entropy up to a reference constant along admitted
  quantitatively regular positive probability paths.
- Soundness of the three do-calculus rules and supported derivations.
  Once those identities hold numerically for a finite SCM, they also hold
  as qualitative equality of supported interventional conditionals, by
  the Clayton–Waddington fact that finite-urn comparisons are cell-count
  ratios.
- Number-free comparison of experimental claims (a hard intervention
  together with an observed event), with order axioms and effectiveness:
  after `do(X{=}x)`, the event `X{=}x` matches every-outcome. Every
  finite SCM induces such a comparison from its interventional laws.
  The three do-rules then hold of that inducing SCM as qualitative
  equalities of supported conditionals; d-separation is used in the
  proof, not as an assumption of the comparison, and not as a second
  identification engine. This is not causality from qualitative axioms
  (Clayton recovers probability ratios from event comparisons). The
  unrestricted converse, that every such comparison on two Boolean
  nodes arises from some finite SCM, is false: an indiscrete scale
  (everything equivalent) satisfies those order and effectiveness
  axioms and cannot match empty versus sure under any positive urn.
- Finite causal urn games have recorded and unrecorded variables, nonempty
  recipes, acyclic influences and fresh uniform draws. One common finite
  ticket urn serves every recorded hard setting; setting skips selected
  draws and preserves other instructions. Their recorded laws agree with
  a constructed full hidden-DAG SCM. On supplied finite alphabets, the full
  acyclic graph and ordinary finite rational experimental urns, Effectiveness,
  Parent sufficiency and Experimental stability characterize representation
  by such games on a shared faithful Clayton scale. Supported rows are
  extracted by finite search; arbitrary completions of rows never exercised
  by a draw preserve every admitted experimental law. Both representation
  round trips, full interventional factorization and independence of the
  compatible evaluation order hold at the level of full laws, including
  hidden values, zeros and support-aware conditionals. Pearl's three rules
  follow for the abstract interface under their graphical and local support
  conditions, without a supplied game, SCM or soundness certificate.
  Consistent renaming preserves laws; fixed tickets and settings determine
  a unique completed assignment. Response tables choose a coupling across
  hypothetical experiments, without determining a unique counterfactual law
  or reconstructing the graph.
  For unary plausibility ties, the graph consists of disjoint directed
  edges and isolated recorded bits. Each tie compares two events under
  observation or a single-bit setting. Component-local ties are decided
  by exact rational linear feasibility. Allowing cross-component ties
  gives many-one equivalence with rational zero testing for sparse integer
  polynomials with binary coefficients and exponents. Both reductions
  and the local checker have polynomial bit-cost bounds in the stated
  binary-word model, from raw decoding through serialized output.
  Malformed reduction inputs map to fixed encoded no-instances. The
  local checker returns distinct malformed, cross-component, infeasible
  and feasible tags. A decoded feasible rate table realizes the original
  ties, including settings on parent values of zero observational mass.
  On one edge with an isolated reference bit, four ties force the
  irrational bias `1/√2`. Each experiment alone has a rational urn, and
  the four ties share an exact quadratic-rate realization.
- Joint and conditional identification completeness for the stated positive
  model classes, original finite hidden-DAG transfer, and supported-zero
  certificates on each formula's used-conditional domain (the primitive
  tests that formula actually performs). Completeness uses hedge
  countermodels (Pearl–Shpitser forest obstructions); a restricted
  route-ready hedge family is not universal. Observed domains supply two
  distinct values; hidden and private-noise alphabets may be any finite size.
- A supplied partition of a child's labels on which that kernel is
  constant equates those singleton probabilities. Dropping a conditioner
  the kernel does not distinguish is a rewrite of the query, licensed by
  that same-kernel fact. If identification succeeds on both the original
  and the rewritten query, then on any model and reference where that
  same-kernel license holds, the identified values agree. Failure of the
  original is not rewritten into success. The partition is supplied, not
  inferred from data. Completeness still needs two observed values per
  node and support of used conditionals; merging equivalent labels does
  not transfer those hypotheses. This rewrite does not select a unique DAG.
- Finite causal coarse-graining merges disjoint observed-node clusters with
  explicit, possibly partial, intervention maps. The AND/copy example
  preserves full laws on every unique-preimage surgery; AND/swap data
  construct the merge. Exact maps compose along a depth-capped three-grain
  chain. An event-wise rational remainder compares declared interventional
  laws: exact comparisons have zero remainder on every event; the matched
  OR macro has remainder `2/3` (micro probability `1`, macro `1/3`).
  A separate constructor adds coarse-only coordinates. Forcing the new
  coordinate has no representative under its declared micro lift, although
  either coordinate value can occur. Model-pair exactness alone does not
  transfer identification between whole graph model classes. A positive
  Boolean copy-aggregation is exact on every micro intervention, with
  representatives on whole clusters for every macro action, yet the fine
  query is identified and the merged confounded-arrow graph has a hedge
  (a forest witness of non-identifiability). This example permits declared
  shared noise ignored by the actual equations. A catalogue client compares
  actual fine/coarse SCMs with declared protocols and complexity priors.
  For a supplied finite target signature, aggregation and intervention
  protocol, exact rational response-table feasibility constructs a macro
  SCM or refutes every model of that signature. Invalid protocols have a
  separate result. Coverage requires observation and a representative for
  each required macro action. The target allows arbitrary shared latent
  dependence with no hidden-alphabet or rational-denominator cutoff.
  Conversely, exact coarse experimental laws constrain fine response
  tables. Fine interventional and shared-unit multiworld queries have
  certified infeasibility or attained bounds, with undefined conditional
  evidence reported separately. Rational row-span membership characterizes
  uniform identification over the full simplex. Fixed datasets can
  identify extra queries on their feasible face. For finite feed-forward
  contexts with exposed shared sources, supported tests of joint boundary
  transcripts characterize replacement, including plans that reuse a unit.
  In native staged SCMs with partial access, the joint signal and same-unit
  transcript laws characterize the allowed host tests. Finite disagreement
  yields a distinguishing host, and replacement preserves definedness and
  values of conditionals. Adjacent replacements compose with output-dependent
  routing when both units and the common outside draw are independent.
  With a declared link between old and new units, an exact ledger of
  single and paired host observations constrains the remaining joint
  couplings. For a supplied finite test suite, attained bounds on signed
  risk changes certify a tolerance or return an attaining coupling and
  a violating native test. Inconsistent evidence has its own result.
  The pointwise stabilizer of the retained rows and query responses gives
  orbit-mass bounds and witnesses. Conditional tests retain both numerator
  and evidence mass. The current reduction still enumerates all tables.
  A finite scale search minimizes declared cost subject to experiment
  coverage, exact compatibility and query-width requirements.
  One exact fine experiment ledger supplies all candidate measurements with
  provenance. The selector checks colliding coarse laws and source feasibility.
  Admitted candidates preserve every source-compatible model, with a separate
  entailment proof required for unrecorded representatives. A current-belief
  mode can supply exact predictions conditional on its model and belief.
  Executable scale selection also requires a macro SCM on the declared
  directed signature, allowing arbitrary finite shared noise. Its
  retained laws agree with every compatible fine model at the covered
  intervention representatives.
  Host-safe selection ranks supplied executable installations by cost.
  The ledger-linked selector checks host settings and readouts against
  the abstraction maps and certifies coverage and safety for one macro
  across a supplied nonempty family of fine SCMs fitting one ledger.
  For a fixed macro, exact projection checks coverage across the whole
  declared evidence class. Certification lifts every compatible original
  joint law to an installed law and guarantees that every admitted
  installed law passes the declared host tests. Inconsistent evidence,
  an original law with no extension, and an installed law with a
  violating test have separate outcomes.
  Whole-class selection ranges over rational joint laws of tagged fine
  response tables, outside environments and downstream units. Exact
  synthesis finds a single shared-response macro on a supplied signature,
  with an executable full-law lift for each compatible original and safety
  for every allowed installation, or refutes existence in that class.
  Single and same-unit paired interval observations constrain a common
  population law. Retained agreement requires exact entailment. For a
  fixed installation the checker distinguishes inconsistent evidence,
  guaranteed safety, guaranteed violation, and an unresolved verdict with
  both a safe and a violating compatible host. A fixed IID categorical
  cohort yields simultaneous rational confidence bands. The checked
  report requires exactly one count per outcome and the declared cohort
  total. Malformed counts and inconsistent evidence have distinct
  outcomes. Paired outcomes are recorded as joint categories for each
  unit. Under the declared IID law, the confidence budget bounds false
  safety and false universal-violation verdicts. For selection from
  sampled original evidence, simultaneous coverage ensures that a
  selected macro covers the true original law and is safe across all
  its admitted installations.
  The fixed-macro assessment uses one installed class for coverage and
  the four-way safety verdict, including when some original laws have
  no extension. Compatible native hosts enter the same class through
  their response law, preserving the old joint law and signed tests.
  For a fixed installation, minimum-cost experiment design separates
  compatible populations with opposite tolerance decisions. A failed
  design returns two such populations with identical proposed readings.
  Each compatible exact result of a deciding design determines the decision.
  When safety meets the relative interior of the compatible laws, a
  design decides exactly when its readings identify every risk change
  tight at a safe relative-interior law. For safety confined to a proper
  face, the checker constructs the smallest face containing the safe laws.
  The readings must determine membership in that face and settle safety
  within it. The complete two-population check remains available.
  For whole-class macro synthesis, exact projection checks every
  attainable rational pre-installation reading. At each reading one macro
  must retain the declared laws, lift every surviving original law and
  pass the host tests for every admitted coupling. A failed design returns
  an attainable reading that excludes every common macro. A finite menu
  gives a least-cost successful design, or an obstruction for each option.
  Checked finite-sample reports restrict the original class by bands and
  can leave the synthesis decision unresolved.
  A native report center and common radius generate clipped bands for
  every category of each declared trial, including joint categories for
  paired trials. The ledger admits exactly the original laws in the
  compiled band and constrains installations through their full old
  projection. Successful synthesis supplies a macro and a full-law lift.
  The design checker and menu validate the protocol and ports before
  certifying a design. The safe-witness search propagates one-signed
  zero bounds in either direction and reconstructs witnesses on the
  original grid. Coverage and violation checks use the full admitted
  class.
  If a retained or linked quantity must match exactly and varies over
  the original class, every strictly positive band at an attainable
  center admits two rational laws with conflicting values. The finite
  rational precision checker projects over compatible bands in a
  declared center domain. It returns an exact supremum of passing radii
  in the unit interval, tests the endpoint, and returns a compatible
  center and a no-common-macro certificate when a radius fails.
  The on-demand search projects qualifying regions as needed. Checked
  restriction and reproduction of reports can shorten the search while
  replaying its certificates on the full declared report domain.
  At a fixed compatible band, checked affine risk forms on the full old
  and macro margins give a convex search. In `d` affine coordinates,
  at most `d + 1` compatible original laws suffice to refute all common
  macros whenever the band has no solution. In a native parity example
  with coupling-sensitive risk, every coupling at either vertex meets
  the tolerance, while a coupling at their midpoint violates it.
  The native checker uses the product of the declared categorical
  simplexes and agrees with exact design checking at radius zero.
  For one declared IID cohort at a passing precision, the confidence
  budget bounds failure to return a macro that preserves the required
  laws, covers the true original joint law and is safe under every
  admitted installation. A native binary trial has sharp radius `1/4`,
  including the endpoint, where distinct original laws remain compatible.
  These results do not establish a general renormalization-group flow or
  a physical length scale.
- Three nested support-aware relations on finite SCMs. Observational
  agreement is equality of the actual joints, zeros included: a
  conditioner undefined in one joint and defined-zero in the other
  already disagrees. Interventional agreement is equality of
  `P(· | do(a))` on a declared family of hard interventions. Exact
  abstraction is a (possibly one-way) preservation of the full finite
  law along an assignment map, using a partial map ω from micro to
  macro interventions; a `none` entry excludes that micro surgery.
  Exact ω implies interventional agreement on the image of ω; empty
  `do` is observational agreement when it is in that image. Converses
  fail: an observationally matched OR merge of two parents still gives
  macro `1/3` versus micro double-surgery `1`; a copy-chain (`Y` copies
  `X`) can share the observational joint with a bow (confounded `X→Y`)
  and still disagree on `P(Y | do(X))`. This is not classical Markov
  equivalence and does not recover a unique DAG.
- Public finished modes are an SCM plus current belief. Compact `do` (the
  workspace intervention field) and the modal stack live only on workspace
  records. Population query adapters read the generative prior. Guarded ID
  and IDC certificates use the declared projected graph class and the
  printed formula's local support. Conditional answers also require the
  original causal conditioner's support. Where an adapter accepts a supplied
  replacement formula or bound, the certificate must apply to the specific
  query, model and reference within its own class and application domain.
  Any current belief has a
  shared-response SCM preserving every hard-intervention event law,
  with a complete bidirected projection. The representation also preserves
  the supplied shared-unit coupling for finite counterfactual queries,
  including undefined conditions. Direct evaluation under that belief is
  distinguished from identification in the represented class.
  Public 1-cells (edit morphisms) wrap existing operations that
  keep compact `do` empty. Mode-indexed realizations connect identification
  proofs to those executions: the proof can be run; they do not say which
  interventions the mode may perform. Identification of a query may also be
  restricted to a mode's declared allowed interventions, supplied as data,
  not read off the belief table and not taken from compact `do`. A query
  can be identified from the graph and still unaskable in that mode. That
  restriction of the query language is not a hedge (a Pearl–Shpitser
  non-identifiability witness), not a completeness theorem for all modes,
  and not a posterior over graphs.
- Sharp bounds for binary bow queries (confounded `X→Y`), and complete
  rational attainable sets for binary instrumental-variable treatment
  risks and the signed average treatment effect.
- Finite structural representation of a fixed DAG or a projection, not a
  general decision procedure for arbitrary rational weights.
- Exact checking of supplied polynomial bound certificates, and exact
  feasibility and coordinate classification for integer linear equations
  over natural unknowns, with no supplied cutoff. Feasibility computes a
  solution or proves infeasibility. If there is no natural solution, that
  is reported first. Otherwise each selected coordinate is either bounded,
  with a computed solution and an explicit (not necessarily least) bound,
  or unbounded, with a computed base and a nonnegative integer solution
  `h` of the homogeneous equations `A h = 0` that increases that
  coordinate. Finite Petri-net coverability has a terminating constructive
  procedure with unbounded natural token counts and no supplied word
  cutoff, returning an actual covering execution or a proof of
  non-coverability. Coverability also accepts partially specified sources.
  It preserves fixed counter values and returns completed counters and a
  covering word, or proves that no completion works. Controlled queries
  fix both endpoint states. Finite control compiles to one extra place per state.
  From encoded sources with one control token, compilation preserves and
  reflects executions with the same word and decodes every reachable
  endpoint. For encoded targets, coverability fixes the target control
  state exactly. Markings with several control tokens are outside this
  correspondence. At a supplied finite marking, a separate test decides
  whether a word preserves every counter and strictly increases every
  selected counter. For finite control the word must also return to the
  supplied control state. Positive words repeat with exact affine endpoints;
  reversing the counter tables, control edges and word order supplies
  backward executions and tests. A negative pumping answer does not bound
  selected counters: a one-time switch can enable unbounded later growth
  without restoring the source marking or control state
  (`Thesis.Examples.PetriPumping` and
  `Thesis.Examples.PetriControlPumping`). For any supplied finite transition
  word, the least enabled counter source and its actual endpoint are
  computed. Every execution along that word adds the same nonnegative
  surplus to both endpoints, retaining consumption guards. For the same supplied
  word, an exact partial-endpoint checker returns actual matching endpoints
  and an enabled execution or proves no completion exists. A fixed zero is
  distinct from an unspecified coordinate. For fixed initial and final control
  states, the controlled checker also validates the whole literal control path
  and retains actual counter endpoints. State-changing paths are allowed.
  A finite supply
  for each repetition need not give one finite supply for all repetitions
  (`Thesis.Examples.PetriWordRequirements`,
  `Thesis.Examples.PetriWordCompletion` and
  `Thesis.Examples.PetriControlWordCompletion`). Partial exact endpoints
  reduce to ordinary exact reachability, including fixed initial and final
  control states. Setup and cleanup change only unspecified counters.
  Encoding followed by decoding recovers the literal original word and both
  concrete markings (`Thesis.Examples.PetriExactEndpoints`). The reduction
  requires a separate exact-reachability solver. For finite sequences of
  controlled segments, characteristic equations retain token balance,
  control flow and exact guards on joining transitions. Every run gives a
  natural solution. Infeasibility refutes all runs, and arithmetic count
  bounds apply to actual occurrences. Feasible equations and successful
  coverability can coexist with failure of exact reachability
  (`Thesis.Examples.PetriCharacteristic`).
  A proved occurrence bound gives a finite family of run-preserving
  refinements. Splitting at strongly connected control-component
  boundaries requires fewer crossings than there are control states.
  Each new block stays in one component, and rejoining recovers the
  original transition words and counter markings. Termination of
  repeated refinement remains open.
- Exact undefined/zero/positive support analysis for the current formula and
  guard languages, finite causal support-profile coverage, and checked bounded
  proof enumeration and formula selection. A supplied checked query trace
  reconstructs an existing certificate; it does not decide that a witness
  exists.
- Exact attained bounds and point-identification tests for unconditional
  intervention events in the complete-bidirected finite hidden-DAG class
  (every pair of distinct observed nodes is confounded), without fixed
  hidden-alphabet or rational-denominator bounds. Supported conditional
  queries also have exact attained ranges and witnesses for every
  intermediate rational value; evidence support is reported separately.
  For graphs whose bidirected districts are cliques, every finite hidden
  DAG has a representation by one independent response law per district,
  preserving all hard-intervention event probabilities. District-local
  linear equations on observed prefixes characterize the full observed law,
  including zero-probability cells. Exact rational feasibility returns a
  fitting native model or a district certificate ruling out every model
  in that projected class.
  For each district, a finite catalogue of feasible response laws
  attains both extrema of every rational linear objective on its weights.
  At compatible data, combining these catalogues yields exact attained
  bounds for unconditional hard-intervention events throughout the
  supplied projection. The conditional bounds are also attained. Every
  rational probability in the closed conditional interval has a fitted
  witness at the same observed law with positive evidence. Equal
  endpoints characterize point identification in each case. At
  compatible data, conditional evidence support is reported separately
  as always null, mixed or always positive.
- Auxiliary constructive analytic values, including real arithmetic,
  logarithms, exponentials and differentiation with explicit error control.
  Probability weights remain finite and rational.
- Observational and interventional Shannon entropy of original hidden-DAG
  assignment records. In the finite shared-latent response-table class,
  outcome entropy is point-identified exactly when the whole outcome law
  is, for each nonempty compatible family. With declared exact evidence,
  the range solver reports infeasibility or encloses both endpoints and
  returns compatible rational witnesses within the requested tolerance.
  Shannon inequalities are sound exclusion tests.
  In the exact clique-district product class, a finite catalogue attains
  the supported conditional entropy minimum for a declared intervention,
  evidence event and finite readout. A search over positive weight
  patterns and logarithmic bins returns rational endpoints for the
  supported supremum and a fitted witness within the requested positive
  rational tolerance. Coverage allows evidence probabilities to approach
  zero. Both solvers distinguish incompatible data, always-null evidence,
  mixed support and universal support. Rational power paths toward a
  specified leading face have certified readout and entropy error.
  Two independent switches exhibit an unattained supremum as evidence
  vanishes.
- Finite Bayesian inference updates a declared catalogue prior. Exact laws
  use compatibility, while sampled counts use a declared fixed-SCM IID
  law or an integrated parameter prior. Competing priors score the same
  joint histogram, including zero cells. Supported Dirichlet predictions
  use prior parameters plus counts. An exhausted catalogue returns no
  posterior. Posterior laws retain disagreement over model-conditional
  causal values and preserve the query and model indices of certified
  formulas or bounds. Raw proposals and pooled tree scores are estimates
  or diagnostics. Complexity scores affect prior mass. Separate raw
  invariance screens may exclude a hypothesis on declared experiments.
  This procedure ranges over the supplied catalogue and does not discover
  or select a unique causal graph of the world.
  Supplied finite group actions coherently relabel hypotheses, graph and
  value labels, latent inputs and interventions. Local mechanism and prior
  transport give equivariance of every interventional event law. Invariant
  complexity weights preserve invariant priors. Relabelling actual IID
  cohorts transports their complete histograms, likelihoods and posterior,
  including exhausted evidence. Reusing the prior requires prior invariance.
  Dense structural costs respect vertex and separate latent relabellings.
  Rational-law costs on a declared alphabet score reduced singleton masses
  and respect relabelling, equivalent fractions and repeated atoms.
  Complexity can reweight classes before their masses are split uniformly
  among declared encodings. Aggregation commutes with updating when
  likelihoods depend only on the class.
  Finite KL separates class masses from within-class proportions. With
  the pushed-forward reference, class constraints lift by retaining the
  reference conditionals, coherently across successive refinements.
  Prefix codes sum fair-bit mass across equivalent native SCM encodings.
  Calibrated ticket order and independent composition force the local
  log score. Its expected value is supported KL. IID urn histograms have
  explicit conditional concentration bounds from feasible types. The
  finite Wallis theorem bounds the gap between empirical entropy and
  log ordered-word multiplicity per draw by `m log₂(n+1) / n` for
  `n > 0` draws on `m` outcomes, including zero counts.
  At a fixed IID cohort size, a histogram report yields a supported
  empirical KL minimizer or a null-evidence certificate. The exact
  conditional word law gives sharp event errors for predictions using
  that selected law. For an exact histogram, ordered prefixes sample
  without replacement, with error bounded by the repeat probability
  of sampling labelled tickets with replacement.
  Hard events use supported joint conditioning. Exact class masses and
  preserved within-class odds determine a reference-relative lift.
  For separate marginal reports, product optimality in the stated smooth
  separable class forces the normalized objective to agree with KL up to
  a constant on positive tables. The reference law is supplied.
  Closed rational catalogue prior constraints give attained posterior
  bounds, with separate incompatible and unsupported cases.
- A declared finite family of hard interventions (set some coordinates
  to a value; empty `do` is observation), optionally the host's full
  finite list with an explicit cap on number of targets, can be searched
  by increasing subset size. That returns a shortest subset that pairwise
  separates listed generative SCMs, with no shorter subset of the same
  family, or reports an inseparable pair with the same predicted laws on
  that family. This is not a unique DAG and not constraint-based graph
  search from conditional independences.
  Permitted transcript protocols can separate target-disagreeing pairs
  or certify an indistinguishable pair. Fixed rational kernels admit
  certified information-gain optimization. Repeated independent blocks
  separating the classes give explicit bounds toward uniform class
  masses for information-maximizing priors. Within-class splits remain free.
  Native bounded adaptive protocols distinguish fresh draws from reuse
  of a held unit. Observable same-unit blocks characterize every bounded
  adaptive transcript law and give an all-depth finite test. A differing
  block compiles to a legal probe. The block quotient preserves the target,
  transcript laws, supported conditioning and KL fits.
  On a declared directed signature with arbitrary finite shared noise,
  uniform exact macro synthesis checks consistency of the exact or interval
  response-table ledger. It distinguishes disagreement among compatible
  populations from common block laws that the signature cannot realize.
  The minimax solver attains the least uniform block total variation.
  Fixed adaptive policies and terminal rules have a certified transcript
  error bound. Conditional bounds require support and scale inversely
  with the evidence mass floor.
  Bounded design jointly chooses the least-cost policy and deterministic
  terminal rule. Posterior unanimity remains available. Wrong decisions
  and abstentions count against per-model success. The block quotient
  prunes redundant checks. An opposite-decision pair agreeing at every
  depth rules out uniform success above one half.

## Living-document maintenance

Keep this file concise and current when important results, useful lessons
from unsuccessful approaches, or project instructions change. Consolidate
or remove outdated entries rather than continually appending details.
Results bullets are theorem-level claims and their qualifications, not
module APIs. Pitfall entries are only approaches another agent might
repeat: status, evidence module, and what would justify revisiting.

This file must stay self-contained. A new agent on a new task should
understand the results, pitfalls and working rules from these pages
alone, without the Lean facades, the thesis text, or extra Markdown.
When a name is required, gloss it in the same bullet (what it is, and
what it is not). Do not add a glossary, a diary, or a second brief.

**Before treating landed work as done** (including marking a `/goal`
complete), either show a short proposed diff for this file, or state
`No AGENTS.md change.` Do not treat the work as done until that proposal
or that sentence is in the same turn. Propose an update when a main
result, scoped refutation, superseded approach, or working rule changed;
rewrite or merge an existing bullet rather than appending a sibling.
Add or rewrite a results bullet only for a theorem-level claim and its
qualifications. Add a pitfall only for a substantive approach another
agent might repeat: one status, one evidence module, and what would
justify revisiting. If the finding is a limit of a published result,
merge it into that result rather than opening a sibling pitfall.

Before changing shared directory paths, notify reachable active project
agents of the old and new paths and coordinate a pause in affected writes
and builds. Preserve their pending changes. After the move, announce the
new paths and ask them to reread `code/lean/AGENTS.md` before resuming.
After other approved edits to this file, notify reachable active project
agents and quote the approved change.

## Mathematical and working principles

- Preserve the main results and their meaning, not every historical proof
  script or helper. Prefer shorter, clearer proofs when they establish the
  same result. Obsolete proofs may be removed after checking retained
  end-results and callers; update affected tests to reflect the justified
  replacement rather than freezing the old proof text.
- Do not silently weaken conclusions, add assumptions, or lose supported-zero
  cases or computational guarantees.
- Stay within the requested task. Small supporting extensions to existing
  files are welcome when they are necessary and well justified; ask before
  materially expanding the mathematical scope.
- Read the relevant implementation, question incorrect proposals, clarify
  genuinely unclear tasks, and double-check both changes and conclusions.
- Preserve concurrent changes.
- Distinguish completing an agreed investigation from proving its unresolved
  mathematical claims. State open questions explicitly.

## Structure, comments and documentation

The Lean Lake project lives in `code/lean/`. Repository-root commands
below use that path; module names and paths within the Lake project
remain `Thesis.*` and `Thesis/...`. Keep Lean-specific instructions here.

The main entry points are `Thesis.Probability`, `Thesis.Causality` and
`Thesis.CausalTransport`. Use focused foundational imports in implementations;
keep graph/probability foundations below semantic proof assemblies, and do not
use examples as production foundations.
Keep current identification implementations independent of historical
completeness facades; reuse the extracted graph/search foundations.

Kernel axiom policy lives under `Thesis.AxiomPolicy.*` (audit-only; never
import those modules from production or examples). Prefix wrappers walk
`Thesis.Probability.Distros`, the rest of `Thesis.Probability`,
`Thesis.Causality`, `Thesis.CausalTransport`, and the root `Thesis`
facade plus `Thesis.Examples` and coverage. `Thesis.AxiomAudit` collects those wrappers; it does not run a
second full-tree axiom walk. Add a prefix audit only when a substack is
independently imported and worth checking before the next layer. Every
`Thesis.*` production or example module maps to exactly one owning prefix.
Do not add a prefix per long file or per theorem family, and do not add
Entropy, Soundness, Completeness, or Hedge audits.

Comment mathematical purpose, assumptions, support conditions and important
constructive invariants clearly. Keep implementation details with the code;
this file should summarize main results, not enumerate intermediate lemmas.

## No extra documentation files

**Do not recreate separate reference documents, progress diaries or
completed-task ledgers.**

## Known pitfalls and unsuccessful approaches

Record substantive approaches that future agents might otherwise repeat,
not individual failed tactics or temporary compiler errors. Each entry
should state its scope, evidence and what would justify revisiting it.
State each claim so a new agent can check it directly against the cited
module. Gloss any name the claim needs; do not rely on another document
or on undeclared identifiers to explain the obstruction.

Use the appropriate status:
- **Refuted:** a checked counterexample disproves the stated claim.
- **Unresolved:** the attempt did not finish; the claim may still hold.
- **Resource-limited:** checking exceeded tested resources.
- **Superseded:** another approach replaced the old development.

An unfinished proof or timeout is not a disproof. A counterexample to one
construction does not refute the broader theorem. Keep entries concise,
consolidate overlaps, and request approval before changing this section.

- **Refuted — separate experimental urns as a causal foundation.** The older
  requirements on separately supplied experimental urns are insufficient:
  a Boolean fork satisfies them and observational screening-off but violates
  supported Rule 1 (`1` versus `1/2`). A Boolean chain satisfies them and
  screening-off in every experiment but violates supported Rule 2 (`0` versus
  `1/2`). Evidence: `Thesis.Examples.QualitativeCausalObstruction` and
  `Thesis.Examples.QualitativeExperimentalDrift`. The stronger requirements
  are Effectiveness, Parent sufficiency and Experimental stability on a
  shared faithful Clayton scale. The theorem
  `Thesis.Causality.CausalExperimentData.qualitativeRules_iff_realization`
  proves that these requirements hold exactly when the reconstructed urn
  game preserves every full experimental law on the supplied graph.

- **Refuted — the old identification recursion.** On a positive front-door
  graph (`X→M→Y` with confounding of `X,Y`), its returned formula evaluates
  to `9/16`, while the causal query has value `1/2`. Evidence:
  `Thesis.Examples.IdentificationRegression`.
  Revisit only after changing the incorrect recursion.

- **Refuted — unconditional composition from matching kernel metadata.**
  Matching formula-status (undefined/zero/positive) and conditional-demand
  tables does not justify a proof detour through an undefined conditional.
  Evidence: `Thesis.Examples.NativeKernelInterfaceObstruction`.
  Revisit with an argument accounting for support
  at the active intermediate references; other reconstruction strategies
  are not ruled out.

- **Superseded — fixed-depth failure unpacking as a completeness strategy.**
  Adding further branch nests does not establish the general theorem.
  Current failure extraction handles arbitrary recursion, and the completed
  completeness assembly supplies actual countermodels. Evidence:
  `Thesis.CausalTransport.KernelFailureExtraction` and
  `Thesis.CausalTransport.HedgeChannelCompleteness`. A bounded helper may
  still be useful when required by a concrete caller.

- **Refuted — universal coverage by the tested route-ready hedge family.**
  A hedge is a Pearl–Shpitser forest witness of non-identifiability. The
  tested family requires extra routing hypotheses. A valid hedge exists
  for which even exhaustive alternative-route search finds no member of
  that family. Evidence: `Thesis.Examples.HedgeCarrierRouteObstruction`.
  This limits that construction, not published completeness. Revisit only
  with a changed construction or coverage condition.

- **Refuted — directed-parent channel family as universal conditional
  countermodels.** Every typed small/background parent signal of the
  independent-channel installation can agree on a conditional kernel,
  while a shared-latent pair on the same graph refutes identifiability.
  Evidence: `Thesis.Examples.HedgeChannelLatentBoundary`.
  This limits that construction, not published completeness. Revisit only
  with a changed signal family or coverage condition.

- **Refuted — same-type incoming cut as independent fair noise.** On a
  deterministic copy with degenerate child noise, cutting one parent at
  the same noise type (`cutIncoming`) yields observational entropy 1, not 2.
  Same-type randomization (`randomizeWith`) stays at 1 bit as well.
  Evidence: `Thesis.Examples.CausalEntropy`.
  Extra randomness requires a different noise type, not a same-type
  mechanism rewrite.

- **Refuted — support-only fixed-law classification and finite concrete
  catalogues of every attainable value.** Compatible positive IV laws with
  identical observed support can disagree on point identification. At one
  fixed bow law, an actual model realizes a target value outside any finite
  list of fully weighted models. Evidence:
  `Thesis.Examples.SupportOnlyIdentificationObstruction` and
  `Thesis.Examples.SharedResponseConditionalRanges`. Parameterized structural
  catalogues, endpoint methods and general procedures using rational masses
  are not refuted. Revisit with numerical information or a weaker coverage claim.

- **Refuted — rational constraint data guarantee a rational ideal entropy
  optimizer.** The feasible three-state mean-½ problem has a unique auxiliary
  real optimum that no rational compatible law attains. Evidence:
  `Thesis.Examples.EntropyMeanHalfDiscriminant`.
  Exactly feasible rational approximations and certificates remain available.
  Exact rational attainment requires additional proved hypotheses.

- **Refuted — unrestricted zero-class success equivalence.** Guarded joint ID
  can succeed on an unconfounded `X -> Y` while `do(X)` at an unobserved action
  value is not identified in the class of all finite hidden-DAG models (zeros
  allowed). Evidence: `Thesis.Examples.GuardedHiddenDAGZeroBoundary`. The
  support-qualified soundness/completeness package is unaffected. Revisit
  only with a changed zero-class claim.

- **Refuted — primitive/external action tests as a zero-class repair.**
  Guarded joint ID can succeed on a front-door graph where both models
  have positive observed action probability everywhere, yet `do(X)` is
  still not identified. Evidence:
  `Thesis.Examples.AdmissibleFrontDoorBoundary`.
  Used-conditional qualifications of the printed formula remain essential.
  The support-qualified package is unaffected. Revisit only with a changed
  admissible-domain claim.

- **Unresolved — universal semantic alternative-formula coverage.**
  Finite saturation returns a checked observational formula or refutes
  every available native certificate for a supplied literal kernel and
  observable cell, without an expression-size or proof-length cutoff
  (`Thesis.CausalTransport.NativeTerminalFormulaSelection`).
  An exact IV law admits a fixed-law observational formula that the
  projection-wide selector cannot certify. A different law with the
  same support has causal disagreement
  (`Thesis.Examples.IVFormulaCoverageObstruction`).
  Coverage under numerical applicability conditions remains open.

- **Unresolved — unrestricted arbitrary-graph fixed-law rational identification.**
  A finite family of integer-polynomial zero tests over the rationals
  exactly characterizes compatibility and the existence of a fitting model
  with null or positive causal evidence, or a pair of supported fitting
  models with different conditional values. A rational zero reconstructs
  the model or pair, with no denominator bound.
  Restricted-class and bounded-model procedures do not decide the general case.
  Evidence: `Thesis.CausalTransport.ProjectionConditionalZeroTests`.
  With supplied Boolean measurement mechanisms, an integer polynomial
  has a rational zero exactly when two native fits of one compiled
  observed law disagree on the intervention risk. The constant-zero
  formula applies to every fit exactly when there is no rational zero.
  Allowing arbitrary mechanisms on the same graph admits risks 0 and 1
  for every input polynomial (Thesis.CausalTransport.FixedMeasurementNative).
  On declared measurement graphs, supported settings and zero report
  violations force the all-pass mass to equal a product of independent
  response rates in every native fit. Factual input copies with an
  independent setting driver let one hard intervention measure a rate.
  For a shared menu with supported entries, admissible reports and both
  input levels at each tested arm, native fitting is equivalent to honest
  finite allocations sharing one independent parity law. Each test can
  select its own response coordinates. For three tested arms on a common
  count scale, singleton and pair capacity checks plus the total exactly
  characterize failure-label routing. Two overlapping tests with the
  same positive all-pass frequency force multiplication of the native
  response rates. A fixed observed law with all-pass probability 1/4096
  realizes every rational operand pair in [1/16, 1/8] and its product.
  Addition, calibrated scaling, fixed rates, and closed intervals
  with rational endpoints 0 ≤ L ≤ U < 1 can share one observed menu.
  Every native fit on the declared projection obeys the gate equations
  and interval inequalities on the same response rates. A common factor
  bank with valid routing constructs a full fit. The standalone interval
  gate attains every rational rate in its interval, including zero and
  singleton cases. A fixed affine conversion maps the full multiplication
  output interval onto the input interval.
  The encoding x ↦ (1+x)/16 is reversible on the rational unit
  interval. One fixed observed law realizes exactly the encoded
  addition triples whose decoded values satisfy z = x + y, including
  zero operands and sums equal to one. A second fixed observed law
  realizes exactly the encoded multiplication triples, including zero.
  Bounded arithmetic programs compile to one native observation with
  shared registers and exact witnesses in both directions. An integer
  polynomial has a rational zero exactly when its compiled observation
  has a finite rational fit on the declared projection. A switched
  version with a copied output always fits. Its split intervention
  attains risk 1/16 and also attains 1/8 exactly when the polynomial has
  a rational zero. These results impose no rational denominator cutoff.
  For a fixed polynomial and designated input, one observed calibration
  varies the report weights while preserving the graph, full observed
  support and literal intervention query. The query always attains
  1/32 and attains 1/16 exactly when a rational root matches the
  calibration. Point identification and existence of an action-free
  formula at the exact observed law both hold exactly when no such
  root exists.
  A rational observed law on a bidirected four-cycle has a finite
  quadratic-rate realization. No rational model on any finite hidden DAG
  of that projection fits it (`Thesis.Examples.FourCycleRationalFit`).
  At every positive rational tolerance, a finite rational model
  approximates all observed events simultaneously and has exactly the
  same null events (`Thesis.Examples.FourCycleApproximation`).
  Real feasibility and arbitrary-precision, support-preserving rational
  approximation are insufficient for exact rational compatibility.
  On the four-cycle with two opposite directed arrows, the constructed
  rational family shares the same eight supported cells. For
  1/32 ≤ s ≤ 1/8, the risk of B under do(A = 0) is point-identified
  exactly when s is nonsquare. At square parameters exactly two risks
  are attained, and at s = 1/16 they are 15/56 and 3/7. This covers
  every finite hidden DAG of the declared projection
  (Thesis.Examples.OppositeBowPointIdentification).
  Finite polynomial sign tests on observed event probabilities cannot
  decide the full applicability domain of P(A ≠ B)/2 on this family.
  The obstruction includes guarded polynomial quotients with explicit
  undefined outcomes (Thesis.Examples.OppositeBowPolynomialGuards).
  For fixed-parity binary laws on triangle-free purely bidirected graphs,
  exact cut moments recover products of edge means after grouping vertices
  joined by zero-mean edges. The fit checker constructs a native model
  or refutes every finite hidden DAG of the projection. For a compatible
  law, each finite conditional multiworld query has either null evidence
  throughout the fitted class or one common rational value
  (`Thesis.CausalTransport.CliqueParityFixedLawIdentification`).
  On purely bidirected clique forests with supplied cuts, fixed-parity
  binary fitting uses uniquely recovered even clique responses. Exact
  product replay constructs a native model or refutes every finite
  hidden DAG of the projection (`Thesis.CausalTransport.CliqueForestParityChecker`).
  For fixed-parity binary laws on purely bidirected graphs, a finite
  search finds proper articulation splits. Exact replay of the recovered
  regional laws reduces fitting to the two sides. Each split removes
  edges. Given exact solvers for the regions with no further split, the
  dispatcher reconstructs a native model or refutes every fit.
  Matching the two regional marginals alone is insufficient
  (Thesis.Examples.ArticulationParityReduction).
  On any graph a query whose atoms read forced or structurally unaltered
  nodes has an observational formula that also determines evidence support.
  Revisit with a rational feasibility or uniqueness procedure, or an
  impossibility reduction for the stated causal model class.

## Local build options

Ordinary native builds need no Python wrapper.

`lake build` compiles the ordinary library (`Thesis`, `Main`, and the
rest of the default Lake target). `Thesis.AxiomAudit` is the collection
gate: it imports the prefix audits, extra coverage, and the removed-ID-name
check. Kernel axiom policy is the union of those prefix scans (private
proofs included). Distros is compiled as part of ordinary `lake build`;
`Thesis.AxiomPolicy.Distros` only adds the axiom walk for that prefix.

The optional monitored full build, from the repository root, is:

```sh
python3 -B code/lean/tools/build_local_sequential.py --profile extended --check
```

That helper still only final-gates `lake build` and `Thesis.AxiomAudit`.
For a targeted check with its prerequisites, including an optional
substack axiom prefix that is **not** a publish gate:

```sh
python3 -B code/lean/tools/build_local_sequential.py --profile extended --phase lean --target Thesis.CausalTransport.Soundness --check
python3 -B code/lean/tools/build_local_sequential.py --profile extended --phase lean --target Thesis.AxiomPolicy.Distros --check
```

Replace `Thesis.AxiomPolicy.Distros` with `Thesis.AxiomPolicy.Probability`,
`Thesis.AxiomPolicy.Causality`, `Thesis.AxiomPolicy.CausalTransport`, or
`Thesis.AxiomPolicy.Examples` as needed.

Run one compiler family at a time. Use the existing resource limits; ask before
raising them, clearing shared caches or stopping another agent's build. The
monitored route adds memory/time safeguards that ordinary Lake does not.

Check affected modules first. Run the publish checks for the exact revision,
inspect the final diff, and preserve concurrent work when committing or
pushing.
