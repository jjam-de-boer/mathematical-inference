"""Keep general sampling facts below the specialized urn developments.

The dependency checks leave room for genuine reuse across distribution
families, such as reinforced moment mathematics in hypergeometric proofs.
"""

from pathlib import Path
import unittest

from test_example_coverage import initial_project_imports, reachable


class SamplingFoundationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parents[1]
        cls.graph = {".".join(path.relative_to(cls.root).with_suffix("").parts):
                     initial_project_imports(path.read_text())
                     for path in (cls.root / "Thesis").rglob("*.lean")}
        cls.prefix = "Thesis.Probability.Distros."

    def source(self, module):
        return (self.root / (module.replace(".", "/") + ".lean")).read_text()

    def test_general_owners_avoid_specialized_urns(self):
        for module in (self.prefix + "CategoricalSampling", "Thesis.Probability.FiniteRecordSums"):
            with self.subTest(module=module):
                dependencies = reachable(self.graph, module)
                self.assertFalse(any(".Reinforced" in name or ".Depleting" in name for name in dependencies))

    def test_depleting_clients_do_not_import_reinforced_history_for_general_facts(self):
        unnecessary = {self.prefix + name for name in ("ReinforcedAggregation", "ReinforcedHistory",
                       "ReinforcedConditioning", "ReinforcedExchangeability", "ReinforcedUpdates")}
        for module in self.graph:
            if module.startswith(self.prefix + "Depleting"):
                with self.subTest(module=module):
                    self.assertFalse(reachable(self.graph, module) & unnecessary)
        # This is valid reuse of a factorial-moment theorem, not an accidental
        # path through a general positivity/count helper in an urn history.
        self.assertIn(self.prefix + "ReinforcedMoments",
                      reachable(self.graph, self.prefix + "DepletingUrn"))

    def test_original_defining_imports_reexport_the_moved_results(self):
        owner = self.prefix + "CategoricalSampling"
        for old in ("MultinomialAggregation", "CategoricalAggregation", "ReinforcedUrn", "ReinforcedUpdates",
                    "ReinforcedExchangeability"):
            self.assertIn(owner, reachable(self.graph, self.prefix + old))
        conditioning = self.source(self.prefix + "ReinforcedConditioning")
        self.assertIn("theorem eventMass_factor_sum ", conditioning)
        self.assertIn("FiniteProbRecord.eventMass_factor_sum atoms evidence factor", conditioning)
        updates = self.source(self.prefix + "ReinforcedUpdates")
        self.assertIn("theorem eventMass_positive_witness ", updates)
        self.assertIn("(FiniteProbRecord.eventMass_pos_iff_exists_atom atoms event).mp positive", updates)
        self.assertIn(self.prefix + "CategoricalAggregation",
                      reachable(self.graph, self.prefix + "ReinforcedAggregation"))


if __name__ == "__main__":
    unittest.main()
