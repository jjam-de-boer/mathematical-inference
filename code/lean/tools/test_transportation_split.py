"""Keep the public transportation facade above its light construction layer.

The audited Lean examples check exact large-margin and zero-margin tables.
"""

from pathlib import Path
import unittest

from test_example_coverage import initial_project_imports, reachable


class TransportationSplitTests(unittest.TestCase):
    def test_public_boundary_reexports_construction_without_cycle(self):
        root = Path(__file__).resolve().parents[1]
        graph = {".".join(path.relative_to(root).with_suffix("").parts):
                 initial_project_imports(path.read_text())
                 for path in (root / "Thesis").rglob("*.lean")}
        public = "Thesis.Probability.FourLabelTransportation"
        construction = public + "Construction"
        self.assertIn(construction, reachable(graph, public))
        prerequisites = reachable(graph, construction)
        self.assertIn("Thesis.Probability.Core", prerequisites)
        self.assertNotIn(public, prerequisites)


if __name__ == "__main__":
    unittest.main()
