"""Guard the dependency boundaries of the current causal foundations.

The historical ID program is an exact counterexample fixture. The rest of
the mathematical development is checked by Lean and the full axiom audit.
"""

import hashlib
from pathlib import Path
import re
import unittest

from test_example_coverage import initial_project_imports, reachable


class CausalFoundationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parents[1]
        paths = [cls.root / "Thesis.lean", *(cls.root / "Thesis").rglob("*.lean")]
        cls.graph = {".".join(path.relative_to(cls.root).with_suffix("").parts):
                     initial_project_imports(path.read_text()) for path in paths}

    def source(self, module):
        return (self.root / (module.replace(".", "/") + ".lean")).read_text()

    def test_consecutive_implication_stays_in_the_generic_walk_foundation(self):
        owner = "Thesis.Causality.ReachabilityCorrectness"
        graph_layer = "Thesis.CausalTransport.DSeparationCorrectness"
        source = self.source(owner)
        self.assertIn("theorem Consecutive.mono ", source)
        self.assertNotIn("theorem Consecutive.mono ", self.source(graph_layer))
        self.assertIn(owner, reachable(self.graph, graph_layer))
        for module in ("Hedge.ReadoutGeometry", "Hedge.Models", "Hedge.Parity",
                       "HedgeChannelCharacters", "HedgeChannelCounterexample"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, "Thesis.CausalTransport." + module)
                self.assertIn(owner, dependencies)
                self.assertNotIn(graph_layer, dependencies)
                self.assertNotIn("Thesis.CausalTransport.DSeparation", dependencies)

    def test_generic_path_helpers_are_owned_by_the_walk_foundation(self):
        # Keep the generic walks usable without graph-specific correctness.
        owner = "Thesis.Causality.ReachabilityCorrectness"
        old = "Thesis.CausalTransport.DSeparationCorrectness"
        source = self.source(owner)
        names = ("Consecutive.pair_of_append", "Consecutive.prefix_append",
                 "Consecutive.drop", "Consecutive.append", "Consecutive.delete_middle",
                 "Consecutive.map", "Consecutive.snoc", "Consecutive.reverse",
                 "FiniteReachability.Reachable.of_consecutive", "getLast?_suffix_append")
        prior_owner = self.source(old)
        for name in names:
            with self.subTest(name=name):
                declaration = rf"(?m)^theorem {re.escape(name)}(?=\s|:)"
                self.assertRegex(source, declaration)
                self.assertNotRegex(prior_owner, declaration)
        self.assertIn(owner, reachable(self.graph, old))
        for module in ("HedgeChannelFlowDirection", "HedgeChannelEnvironmentIncidence"):
            dependencies = reachable(self.graph, "Thesis.CausalTransport." + module)
            self.assertIn(owner, dependencies)
            self.assertNotIn(old, dependencies)

    def test_current_foundations_and_selected_clients_avoid_legacy_completeness(self):
        for module in ("Causality.TermSupport", "Causality.InterventionalCounterexample",
                       "Causality.IdentificationOutcomeTraces", "Causality.CForestConstruction",
                       "CausalTransport.ActionDeletion",
                       "CausalTransport.Hedge.ReadoutGeometry", "CausalTransport.Hedge.Models",
                       "CausalTransport.Hedge.Parity", "CausalTransport.HedgePartialIncidence",
                       "CausalTransport.Hedge.Countermodels", "CausalTransport.HedgePositive",
                       "CausalTransport.HedgeOutcomeFlow", "CausalTransport.ConditionalFailureCarrierCases",
                       "CausalTransport.HedgeChannelCounterexample",
                       "CausalTransport.HedgeChannelEnvironmentIncidence",
                       "CausalTransport.ConditionalBayes", "CausalTransport.CompletenessAssembly",
                       "CausalTransport.ConditionalFailureCore", "CausalTransport.Hedge.WitnessSearch",
                       "CausalTransport.HedgeChannelCompleteness",
                       "CausalTransport.HiddenDAGCorrespondence",
                       "CausalTransport.HiddenDAGSupportedCorrespondence",
                       "CausalTransport.PositiveModal", "CausalTransport.SupportedModal",
                       "CausalTransport.ChainCompilation", "CausalTransport.HedgeChannelCharacters",
                       "CausalTransport.ValueRefinementCounterexample",
                       "CausalTransport.KernelCompilation", "CausalTransport.KernelFailureExtraction"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, "Thesis." + module)
                self.assertNotIn("Thesis.CausalTransport.Completeness", dependencies)
                self.assertFalse(any(".Legacy." in name or ".CompletenessLegacy" in name or ".Historical." in name
                                     for name in dependencies))

    def test_all_current_causal_implementations_avoid_historical_facades(self):
        # These are intentionally broad compatibility/archival entry points,
        # not current semantic implementations. Do not exempt public current
        # end-results merely because their names also contain "Completeness".
        historical = {"Completeness", "CompletenessCertificates", "CompletenessFailureExtraction",
                      "CompletenessLegacyShrinkFailures", "CompletenessLegacyProductFailures",
                      "CompletenessLegacyNestedFailures", "CompletenessHedgeModels",
                      "CompletenessHedgeParity", "CompletenessHedgeCountermodels"}
        prefix = "Thesis.CausalTransport."
        for module in self.graph:
            if not module.startswith(prefix):
                continue
            local = module.removeprefix(prefix)
            if local in historical or local.startswith("Historical."):
                continue
            with self.subTest(module=module):
                dependencies = reachable(self.graph, module)
                forbidden = {name for name in dependencies
                             if name == prefix + "Completeness" or ".Legacy." in name
                             or ".Historical." in name or ".CompletenessLegacy" in name}
                self.assertFalse(forbidden, f"Current implementation imports history: {sorted(forbidden)}")

    def test_production_modules_do_not_use_examples_as_foundations(self):
        # Full facades/policy gates deliberately assemble regression files.
        # Their convenience imports must not become a production dependency.
        for module, dependencies in self.graph.items():
            if (module == "Thesis" or module.startswith("Thesis.Examples.")
                    or module.startswith("Thesis.AxiomPolicy") or module.endswith("Audit")):
                continue
            with self.subTest(module=module):
                self.assertFalse(any(name.startswith("Thesis.Examples.") for name in dependencies))

    def test_current_conditional_extraction_exposes_both_checked_interfaces(self):
        facade = reachable(self.graph, "Thesis.CausalTransport")
        for foundation in ("Thesis.CausalTransport.ConditionalFailureCore",
                           "Thesis.CausalTransport.ConditionalFailureCarrierCases"):
            self.assertIn(foundation, facade)
        completeness = reachable(self.graph, "Thesis.CausalTransport.HedgeChannelCompleteness")
        self.assertIn("Thesis.CausalTransport.ConditionalFailureCore", completeness)
        self.assertNotIn("Thesis.CausalTransport.ConditionalFailureCarrierCases", completeness)
        self.assertNotIn("Thesis.CausalTransport.ConditionalFailureExtraction", self.graph)
        example = reachable(self.graph, "Thesis.Examples.ConditionalFailureExtraction")
        self.assertIn("Thesis.CausalTransport.ConditionalFailureCore", example)
        self.assertIn("Thesis.CausalTransport.ConditionalFailureCarrierCases", example)

    def test_action_deletion_certificate_is_promoted_into_current_mathematics(self):
        owner = "Thesis.CausalTransport.ActionDeletionCertificates"
        dependencies = reachable(self.graph, owner)
        self.assertFalse(any(".Legacy." in name or ".Historical." in name
                             or name.startswith("Thesis.Examples.") for name in dependencies))
        self.assertIn(owner, self.graph["Thesis.Examples.KernelCompilation"])
        source = self.source(owner)
        self.assertIn("PublishedJointCertificate C correct q", source)
        self.assertIn("sourceSupported", source)
        self.assertNotIn("positive : ObservationallyPositive", source)

    def test_retired_legacy_libraries_do_not_return_as_compatibility_imports(self):
        # The project has no external import clients. These obsolete paths
        # were retired, not replaced with another forwarding-file chain.
        retired = (
            "Causality.Legacy.IdentificationSearch", "Causality.Legacy.IdentificationInduction",
            "CausalTransport.Historical.LegacyShrinkFailures",
            "CausalTransport.Historical.LegacyProductFailures",
            "CausalTransport.Historical.LegacyNestedFailures",
            "CausalTransport.Completeness", "CausalTransport.CompletenessCertificates",
            "CausalTransport.CompletenessFailureExtraction",
            "CausalTransport.CompletenessHedgeModels", "CausalTransport.CompletenessHedgeParity",
            "CausalTransport.CompletenessHedgeCountermodels",
            "CausalTransport.CompletenessLegacyShrinkFailures",
            "CausalTransport.CompletenessLegacyProductFailures",
            "CausalTransport.CompletenessLegacyNestedFailures",
            "CausalTransport.ConditionalFailureExtraction")
        for local in retired:
            with self.subTest(module=local):
                name = "Thesis." + local
                self.assertNotIn(name, self.graph)
                self.assertFalse((self.root / (name.replace(".", "/") + ".lean")).exists())
                self.assertFalse(any(name in imports for imports in self.graph.values()))

    def test_modern_frontdoor_clients_do_not_import_the_negative_algorithm(self):
        fixture = "Thesis.Examples.Fixtures.FrontDoor"
        negative = "Thesis.Examples.IdentificationRegression"
        current = "Thesis.Examples.FrontDoorCurrentIdentification"
        for local in ("KernelCompilation", "ComponentCompilation", "ProductCompilation",
                      "KernelRecursionCompilation", "KernelProductCompilation",
                      "KernelSuccessCompilation", "ConditionalCompilation",
                      "HedgeChannelCompleteness", "PositiveModal"):
            with self.subTest(example=local):
                dependencies = reachable(self.graph, "Thesis.Examples." + local)
                self.assertIn(fixture, dependencies)
                self.assertNotIn(negative, dependencies)
        negative_dependencies = reachable(self.graph, negative)
        self.assertIn(fixture, negative_dependencies)
        self.assertNotIn(current, negative_dependencies)
        self.assertNotIn("Thesis.Causality.IdentificationKernel", negative_dependencies)

    def test_negative_example_retains_the_actual_refuted_algorithm(self):
        # Retain this exact old computation so the numerical bug is still
        # demonstrated, rather than substituting a hand-written bad formula.
        source = self.source("Thesis.Examples.IdentificationRegression")
        fuel = source[source.index("def Legacy.identifyFuel"):
                      source.index("def Legacy.identifyJoint")].rstrip()
        joint = source[source.index("def Legacy.identifyJoint"):
                       source.index("/-- A hypothetical certificate")].rstrip()
        self.assertEqual(hashlib.sha256(fuel.encode()).hexdigest(),
                         "b6226859062ea6869283ce4d94604b0798b6074b18b4f937a9b745feaf6aee63")
        self.assertEqual(hashlib.sha256(joint.encode()).hexdigest(),
                         "6aa6e34437ac2501d7e63a968f136d2448188e89583da4b3f52d5a4d27f02fd4")
        self.assertIn("theorem legacyEngineFormula_not_equivalent", source)
        self.assertIn("theorem legacyFormulaCompiler_is_uninhabited", source)


if __name__ == "__main__":
    unittest.main()
