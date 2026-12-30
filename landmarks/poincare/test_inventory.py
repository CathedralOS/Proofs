"""Check graph boundaries without downloading either reference."""
import unittest
from unittest.mock import patch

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

    def test_focused_build_reads_only_reachable_headers(self):
        files = {name.replace(".", "/") + ".lean": name for name in self.graph}
        reads = []

        def read_headers(path, lean, batch):
            reads.extend(files[f] for f in batch)
            return {files[f]: self.graph[files[f]] for f in batch}

        with patch.object(inv, "git", return_value="\n".join(files)), \
                patch.object(inv, "read_headers", side_effect=read_headers):
            graph = inv.imports(None, None, [inv.TOPOLOGICAL, inv.SMOOTH])
        self.assertCountEqual(reads, inv.reachable(self.graph, inv.TOPOLOGICAL)[0])
        self.assertEqual(inv.inventory(inv.UPSTREAM, graph), inv.inventory(inv.UPSTREAM, self.graph))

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
