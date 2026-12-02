"""Protect the small graph layer from reimporting historical proof machinery.

This is a source-dependency regression, not proof verification. The complete
Lean build and transitive axiom audit still check every moved theorem. These
tests only guard the dependency boundary that motivates the extraction.
"""

from pathlib import Path
import unittest

from test_example_coverage import initial_project_imports, reachable


class IdentificationLayerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.graph = {".".join(source.relative_to(root).with_suffix("").parts):
                     initial_project_imports(source.read_text())
                     for source in (root / "Thesis").rglob("*.lean")}

    def test_intrinsic_layers_do_not_import_transport_or_legacy(self):
        for module in ("Thesis.Causality.ReachabilityCorrectness", "Thesis.Causality.ComponentConnectivity",
                       "Thesis.Causality.IdentificationRank"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, module)
                forbidden = sorted(name for name in dependencies if
                                   name.startswith(("Thesis.CausalTransport.", "Thesis.Causality.Legacy.")))
                self.assertFalse(forbidden, "Intrinsic graph layer imports: " + ", ".join(forbidden))

    def test_current_clients_do_not_reimport_completeness_or_legacy(self):
        for module in ("Thesis.CausalTransport.KernelIdentification", "Thesis.CausalTransport.KernelSeparation"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, module)
                self.assertNotIn("Thesis.CausalTransport.Completeness", dependencies)
                self.assertFalse(any(name.startswith("Thesis.Causality.Legacy.") for name in dependencies))

    def test_soundness_rules_share_product_laws_without_importing_one_another(self):
        prefix = "Thesis.CausalTransport."
        foundations = prefix + "SoundnessFoundations"
        regions = prefix + "SoundnessRegions"
        facade = prefix + "SoundnessRules"
        product = facade + ".Product"
        rules = {facade + ".Rule" + str(number) for number in (1, 2, 3)}
        assembly = prefix + "Soundness"

        # Check reachability so a small helper between layers need not change
        # this test. Each rule remains usable without the other rule proofs.
        lower = {foundations, regions, product}
        self.assertIn(foundations, reachable(self.graph, regions))
        self.assertTrue({foundations, regions} <= reachable(self.graph, product))
        self.assertTrue(lower | rules <= reachable(self.graph, facade))
        self.assertIn(facade, reachable(self.graph, assembly))
        self.assertFalse(reachable(self.graph, foundations) & {regions, product})
        self.assertNotIn(product, reachable(self.graph, regions))
        for module in lower | rules:
            with self.subTest(module=module):
                dependencies = reachable(self.graph, module)
                self.assertFalse(dependencies & {facade, assembly})
                self.assertFalse(dependencies & (rules - {module}))
                if module in rules:
                    self.assertIn(product, dependencies)

    def test_countermodel_marginals_stay_below_graphical_soundness(self):
        prefix = "Thesis.CausalTransport."
        marginalization = prefix + "KernelMarginalization"
        foundations = prefix + "SoundnessFoundations"
        separation = prefix + "DSeparationCorrectness"
        self.assertIn(marginalization, reachable(self.graph, foundations))
        for module in ("KernelMarginalization", "ConditionalMarginalization", "HedgePositive"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, prefix + module)
                self.assertIn(marginalization, dependencies)
                self.assertFalse(dependencies & {foundations, separation})

    def test_current_completeness_uses_the_current_engine_not_legacy_traces(self):
        for local in ("KernelSuccessCompilation", "KernelFailureExtraction",
                      "HedgeChannelCompleteness", "HiddenDAGCorrespondence",
                      "HiddenDAGSupportedCorrespondence"):
            with self.subTest(module=local):
                dependencies = reachable(self.graph, "Thesis.CausalTransport." + local)
                self.assertFalse(any(".Legacy." in name or ".Historical." in name
                                     or ".CompletenessLegacy" in name for name in dependencies))
                self.assertNotIn("Thesis.Examples.IdentificationRegression", dependencies)

    def test_observational_evaluator_stays_below_causal_completeness(self):
        module = "Thesis.Causality.ObservationalEvaluation"
        self.assertEqual(self.graph[module], ["Thesis.Causality.Semantics"])
        self.assertFalse(any(name.startswith("Thesis.CausalTransport.")
                             for name in reachable(self.graph, module)))
        self.assertIn(module, self.graph["Thesis.CausalTransport.ObservationalFormulaSelection"])

    def test_frontdoor_value_checks_retain_exact_syntax_model_and_branch_bridges(self):
        root = Path(__file__).resolve().parents[1]
        current = (root / "Thesis/Examples/FrontDoorCurrentIdentification.lean").read_text()
        fixture = (root / "Thesis/Examples/Fixtures/FrontDoor.lean").read_text()
        negative = (root / "Thesis/Examples/IdentificationRegression.lean").read_text()
        self.assertIn("kernelEngineFormula = compactKernelEngineFormula", current)
        self.assertIn("private theorem observedTable_agrees", current)
        for name in ("kernelEngineAtReferenceHalf", "mediatorSourceAtReferenceHalf",
                     "kernelMediatorAtReferenceHalf"):
            self.assertIn("def " + name + " :", current)
        self.assertIn("def sourceAtReferenceHalf :", fixture)
        self.assertIn("theorem model_positive :", fixture)
        self.assertIn("def legacyEngineAtReferenceNineSixteenths :", negative)
        value_check = current.split("def kernelEngineAtReferenceHalf :", 1)[1].split("/--", 1)[0]
        self.assertIn("ProbabilityTerm.observationalDenote_congr", value_check)
        self.assertNotIn("publishedSoundness", value_check)
        self.assertNotIn("denotational_sound", value_check)
        self.assertIn("theorem mediatorAdditionalAction_members", current)
        self.assertNotIn("Legacy.", current)
        self.assertNotIn("Legacy.", fixture)


if __name__ == "__main__":
    unittest.main()
