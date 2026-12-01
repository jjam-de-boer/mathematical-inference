"""Keep general law and support imports below specialized distributions.

Lean checks the definitions and theorems. These tests guard the dependency
boundaries and the public imports that expose those results.
"""

from pathlib import Path
import unittest

from test_example_coverage import initial_project_imports, reachable


class ProbabilityLayerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(__file__).resolve().parents[1]
        paths = [cls.root / "Thesis.lean", *(cls.root / "Thesis").rglob("*.lean")]
        cls.graph = {".".join(path.relative_to(cls.root).with_suffix("").parts):
                     initial_project_imports(path.read_text()) for path in paths}
        cls.prefix = "Thesis.Probability.Distros."

    def test_law_basics_stays_below_specialized_distribution_results(self):
        dependencies = reachable(self.graph, self.prefix + "LawBasics")
        for name in ("Moments", "LawEquivalence", "SignedCovariance", "Concentration",
                     "SignedConcentration", "Entropy"):
            with self.subTest(name=name):
                self.assertNotIn(self.prefix + name, dependencies)

    def test_general_record_interface_is_below_numeric_distribution_machinery(self):
        dependencies = reachable(self.graph, self.prefix + "Record")
        self.assertIn("Thesis.Probability.FiniteRecord", dependencies)
        self.assertNotIn("Thesis.Probability.Combinatorics", dependencies)
        self.assertNotIn(self.prefix + "Basic", dependencies)
        for client in ("LawBasics", "Entropy", "FinitePresentation"):
            with self.subTest(client=client):
                closure = reachable(self.graph, self.prefix + client)
                self.assertIn(self.prefix + "Record", closure)
                self.assertNotIn(self.prefix + "Basic", closure)

    def test_entropy_does_not_reimport_moments_or_concentration_for_support(self):
        dependencies = reachable(self.graph, self.prefix + "Entropy")
        self.assertIn(self.prefix + "LawBasics", dependencies)
        for name in ("Moments", "SignedCovariance", "Concentration", "SignedConcentration"):
            with self.subTest(name=name):
                self.assertNotIn(self.prefix + name, dependencies)

    def test_old_imports_reexport_the_existing_public_interfaces(self):
        for old in ("LawEquivalence", "SignedConcentration"):
            with self.subTest(old=old):
                self.assertIn(self.prefix + "LawBasics", reachable(self.graph, self.prefix + old))

if __name__ == "__main__":
    unittest.main()
