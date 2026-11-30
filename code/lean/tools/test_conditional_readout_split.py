"""Keep graph and engine checks below the conditional readout assemblies.

Lean checks the original queries, their engine failures and the positive
countermodels. Independent imports keep the expensive checks separable.
"""

from pathlib import Path
import unittest

from test_example_coverage import initial_project_imports, reachable


class ConditionalReadoutSplitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[1]
        cls.graph = {".".join(path.relative_to(root).with_suffix("").parts):
                     initial_project_imports(path.read_text())
                     for path in (root / "Thesis").rglob("*.lean")}

    def assert_graph_only(self, assembly, dependencies):
        self.assertNotIn(assembly, dependencies)
        self.assertFalse(any(module.startswith("Thesis.CausalTransport")
                             for module in dependencies))

    def test_exchange_and_failure_build_below_the_readout_assembly(self):
        assembly = "Thesis.Examples.HedgeConditionalReadout"
        graph, exchange, failure = (
            f"{assembly}.{part}" for part in ("Graph", "Exchange", "Failure"))
        for module, predecessor in (
                (graph, "Thesis.Causality.ConditionalIdentificationKernel"),
                (exchange, graph), (failure, exchange)):
            with self.subTest(module=module):
                self.assertIn(module, self.graph)
                dependencies = reachable(self.graph, module)
                self.assertIn(predecessor, dependencies)
                self.assert_graph_only(assembly, dependencies)
        self.assertIn(failure, reachable(self.graph, assembly))

    def test_closed_readout_has_independent_engine_checks(self):
        assembly = "Thesis.Examples.HedgeConditionalClosedReadout"
        graph, primary, earlier = (
            f"{assembly}.{part}" for part in ("Graph", "PrimaryEngine", "EarlierEngine"))
        for module, other_engine in ((primary, earlier), (earlier, primary)):
            with self.subTest(module=module):
                self.assertIn(module, self.graph)
                dependencies = reachable(self.graph, module)
                self.assertIn(graph, dependencies)
                self.assertNotIn(other_engine, dependencies)
                # The graph fixture uses the kernel-failure examples, so
                # only exclude the heavier readout assembly here.
                self.assertNotIn(assembly, dependencies)
                self.assertNotIn("Thesis.CausalTransport.HedgeConditionalCompensatedReadout",
                                 dependencies)
                self.assertFalse(any(".Legacy." in dep or ".Historical." in dep
                                     or ".CompletenessLegacy" in dep for dep in dependencies))
        self.assertTrue({primary, earlier} <= reachable(self.graph, assembly))


if __name__ == "__main__":
    unittest.main()
