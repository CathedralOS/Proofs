"""Check graph boundaries without downloading either reference."""
import unittest

from landmarks.poincare import inventory as inv


class PoincareImportsTest(unittest.TestCase):
    def setUp(self):
        self.graph = {
            "Submission": [inv.FROZEN, inv.TOPOLOGICAL],
            inv.TOPOLOGICAL: [inv.SMOOTH, "DifferentialGeometry.Moise"],
            inv.SMOOTH: ["DifferentialGeometry.Shared"],
            "DifferentialGeometry.Moise": ["DifferentialGeometry.Shared"],
            "DifferentialGeometry.Shared": ["Init", "Mathlib"],
            "DifferentialGeometry.Unrelated": ["Lean"],
        }

    def test_shared_imports_count_once(self):
        project = inv.inventory(inv.UPSTREAM, self.graph)
        self.assertEqual(project["roots"][inv.SMOOTH]["local_modules"], 2)
        self.assertEqual(project["roots"][inv.TOPOLOGICAL]["local_modules"], 4)
        self.assertNotIn("DifferentialGeometry.Unrelated", project["imports"])
        self.assertEqual(len(inv.inventory(inv.ADAPTER, self.graph)["imports"]), 5)

    def test_missing_local_module(self):
        del self.graph["DifferentialGeometry.Shared"]
        with self.assertRaisesRegex(RuntimeError, "Unresolved import"):
            inv.inventory(inv.UPSTREAM, self.graph)

    def test_adapter_must_import_its_frozen_problem(self):
        self.graph["Submission"].remove(inv.FROZEN)
        with self.assertRaisesRegex(RuntimeError, "MathDB target"):
            inv.inventory(inv.ADAPTER, self.graph)

    def test_smooth_cannot_replace_topological(self):
        self.graph["Submission"] = [inv.FROZEN, inv.SMOOTH]
        with self.assertRaisesRegex(RuntimeError, "Missing Poincaré"):
            inv.inventory(inv.ADAPTER, self.graph)
