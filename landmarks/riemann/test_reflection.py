"""Check route selection and recorded measurements without building Lean."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent / "reflection"
sys.path.insert(0, str(HERE))
import comparison
import joint
import shared
from baseline import REPO


def recorded(name):
    return json.loads((HERE / "measurements" / f"{name}.json").read_text())


class ReflectionTest(unittest.TestCase):
    def test_dependencies_distinguish_routes(self):
        names = ["DirichletLNonvanishingRightOfHalf", "DirichletLZerosOnLine",
                 "RiemannZetaZerosOnLine", "PrimitiveDirichletLZerosOnLine",
                 "Transported.reflect_zero", "Transported.from_strip"]
        graph = {name: dict(module="Measured", kind="theorem", type_refs=[], body_refs=[],
                            structure_refs=[], type_nodes=1, body_nodes=1)
                 for name in [*names, "New.zeros_on_line", "Joint.both"]}
        root = graph["Joint.both"]
        root["body_refs"] = names[:]
        self.assertEqual(joint.measure(graph, "both", False)["local"]["declarations"], 7)
        root["body_refs"].pop()
        with self.assertRaisesRegex(ValueError, "Transported.from_strip"):
            joint.measure(graph, "both", False)
        root["body_refs"] = [*names, "New.zeros_on_line"]
        with self.assertRaisesRegex(ValueError, "New.zeros_on_line"):
            joint.measure(graph, "both", False)

    def test_recorded_results(self):
        results, resources = recorded("joint"), recorded("resources")
        for key in ("grh_commit", "lean_commit", "mathlib_commit"):
            self.assertEqual(results[key], resources[key])
        self.assertEqual(results["axioms_per_root"], joint.AXIOMS)
        self.assertEqual(set(results["routes"]), set(joint.ROUTES))
        samples = resources["samples"]
        self.assertEqual([row["route"] for row in samples], [*joint.ROUTES, *reversed(joint.ROUTES)])
        article = (HERE / "comparison.md").read_text()
        for name, row in results["routes"].items():
            for key in ("local", "full"):
                size = row[key]
                nodes = size["type_nodes"] + size["body_nodes"]
                self.assertIn(f'| {size["declarations"]:,} | {nodes:,} |', article)
            first, second = (sample for sample in samples if sample["route"] == name)
            for key in ("source_sha256", "source_bytes", "module_bytes"):
                self.assertEqual(first[key], second[key])

    @unittest.skipUnless((REPO / ".git").exists(), "pinned GRH checkout unavailable")
    def test_measured_sources(self):
        digest = lambda data: hashlib.sha256(data).hexdigest()
        self.assertEqual(digest(comparison.source()), recorded("strip")["source_sha256"])
        self.assertEqual(digest(joint.source(joint.ROUTES)), recorded("joint")["source_sha256"])
        for row in recorded("resources")["samples"]:
            self.assertEqual(digest(joint.source([row["route"]])), row["source_sha256"])

    @unittest.skipUnless((REPO / ".git").exists(), "pinned GRH checkout unavailable")
    def test_shared_sources(self):
        self.assertEqual(hashlib.sha256(shared.program()).hexdigest(), recorded("shared")["source_sha256"])
        measurements = recorded("shared_resources")
        rows = measurements["samples"]
        routes = ["upstream", *shared.CANDIDATES]
        self.assertEqual([row["route"] for row in rows], [*routes, *reversed(routes)])
        direct = recorded("direct_resources")["samples"]
        self.assertEqual([row["route"] for row in direct],
                         ["sharedReflection", "direct", "direct", "sharedReflection"])
        for row in rows + direct:
            text = shared.source([row["route"]])
            self.assertEqual(hashlib.sha256(text).hexdigest(), row["source_sha256"])
            self.assertEqual(len(text), row["source_bytes"])

    def test_shared_baselines(self):
        initial = recorded("joint")
        second = recorded("shared")
        for key in ("grh_commit", "mathlib_commit", "lean_commit", "axioms_per_root"):
            self.assertEqual(initial[key], second[key])
        for route in shared.BASELINES:
            self.assertEqual(initial["routes"][route], second["routes"][route])
        article = (HERE / "shared.md").read_text()
        for name, row in second["routes"].items():
            size = lambda field: row[field]["type_nodes"] + row[field]["body_nodes"]
            self.assertIn(f'| `{name}` | {size("local"):,} | {row["full"]["declarations"]:,} | '
                          f'{size("full"):,} |', article)
