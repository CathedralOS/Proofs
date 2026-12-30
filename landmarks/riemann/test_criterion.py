"""Each deeper reduction must use all previously reached Omega definitions."""
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent / "criterion"
sys.path.insert(0, str(HERE))
from saved import ROOT, SOURCES, check, extensions_through
from dependent import parse_omega
from criterion import covolume, divisibility
import batch


class CriterionTest(unittest.TestCase):
    def test_premises_and_nested_proof_dependencies(self):
        requirements = [
            {"Estimate.Existence", "Estimate.Star", "Estimate.WeightedPNT", "New.ZeroCriterion"},
            {"Estimate.Existence", "Estimate.Star", "New.ZeroCriterion"},
            {"Estimate.Existence", "Estimate.Star"},
            {"Inequality.Bounds"},
        ]
        previous = set()
        for depth in check.Depth:
            data = json.loads((HERE / depth.report).read_text())
            self.assertEqual(depth.theorem, data["root"])
            self.assertEqual(set(data["open_premises"]), requirements[depth])
            current = set(data["proof_body_dependencies"][depth.theorem]["omega_translations"])
            self.assertLess(previous, current)
            previous = current

    def test_replay_covers_exactly_the_terms_reached_by_the_endpoint(self):
        for depth in (check.Depth.ANALYTIC, check.Depth.SYSTEMS):
            with self.subTest(route=depth.name):
                data = json.loads((HERE / depth.report).read_text())
                expected = data["proof_body_dependencies"][depth.theorem]["omega_translations"]
                actual = sorted("Transported." + d.signature.name
                                for module in data["source_sha256"]
                                for path in SOURCES[module] for d in parse_omega(path.read_text()))
                self.assertEqual(actual, expected)

    def test_saved_inputs_and_coverage(self):
        previous = {}
        for depth in (check.Depth.ANALYTIC, check.Depth.SYSTEMS):
            source = json.loads((HERE / depth.report).read_text())
            replay = json.loads((HERE / depth.replay_report).read_text())
            self.assertEqual(replay["root"], depth.theorem)
            self.assertEqual(replay["omega"], (ROOT / "omega-revision").read_text().strip())
            self.assertEqual(replay["lean"], source["lean_commit"])
            self.assertEqual(replay["mathlib"], source["mathlib_commit"])
            self.assertEqual(replay["grh_commit"], source["grh_commit"])
            self.assertEqual(replay["generated_sha256"].keys(), source["source_sha256"].keys())
            for name, row in previous.items():
                self.assertEqual(row, replay["proofs"][name])
            previous = replay["proofs"]
            targets = []
            for name, row in previous.items():
                path = ROOT / name
                self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), row["source_sha256"])
                self.assertEqual([d.signature.name for d in parse_omega(path.read_text())], row["definitions"])
                targets.extend(row["independent_targets"])
            self.assertEqual(sorted(targets), ["impossible", "reflect_zero"])
            self.assertEqual(set(previous), {str(path.relative_to(ROOT)) for module in source["source_sha256"]
                                             for path in SOURCES[module]})

    def test_replay_runs_each_required_stage_in_order(self):
        stages = ("places", "moments", "stabilizers", "quadratic", "projectors", "divisibility", "covolume")
        self.assertEqual(extensions_through(None), ())
        self.assertEqual(extensions_through("systems"), ())
        for index, stage in enumerate(stages):
            self.assertEqual(extensions_through(stage), stages[:index + 1])

    def test_each_extension_uses_the_saved_predecessors(self):
        systems = json.loads((HERE / check.Depth.SYSTEMS.replay_report).read_text())
        places = json.loads((HERE / "reports/places.json").read_text())
        moments = json.loads((HERE / "reports/moments.json").read_text())
        stabilizers = json.loads((HERE / "reports/stabilizers.json").read_text())
        quadratic = json.loads((HERE / "reports/quadratic.json").read_text())
        projectors = json.loads((HERE / "reports/projectors.json").read_text())
        index = json.loads((HERE / "reports/divisibility.json").read_text())
        volume = json.loads((HERE / "reports/covolume.json").read_text())
        self.assertEqual(volume["root"], "Criterion.fromCovolume")
        self.assertEqual(volume["inputs_sha256"], {
            **index["quadratic_sha256"], "Projectors": index["projectors_sha256"],
            "Divisibility": index["divisibility_sha256"]})
        self.assertTrue({index["root"], *index["milestones"],
                         "Inequality.Covolume.long", "Inequality.Covolume.rational_product",
                         "Inequality.Covolume.Twists.at_prime"} <= set(volume["milestones"]))
        self.assertEqual(index["root"], "Criterion.fromDivisibility")
        self.assertIn(projectors["root"], index["milestones"])
        self.assertTrue(set(projectors["milestones"]) <= set(index["milestones"]))
        self.assertEqual(index["projectors_sha256"], projectors["projectors_sha256"])
        self.assertEqual(index["quadratic_sha256"], projectors["quadratic_sha256"])
        self.assertIn("Inequality.Divisibility.single", index["milestones"])
        divisor, = index["divisibility"].values()
        self.assertEqual(divisor["definitions"], ["divisor_bound", "index_budget"])
        self.assertEqual(projectors["root"], "Criterion.fromProjectors")
        self.assertIn(quadratic["root"], projectors["milestones"])
        product, = projectors["projectors"].values()
        self.assertEqual(product["independent_targets"], ["product_idempotent", "product_symmetric"])
        self.assertEqual(product["independent_targets"], product["definitions"])
        self.assertEqual(projectors["quadratic_sha256"], quadratic["generated_sha256"])
        self.assertEqual(stabilizers["averaging_sha256"], moments["averaging_sha256"])
        self.assertEqual(quadratic["stabilizers_sha256"], stabilizers["stabilizers_sha256"])
        self.assertEqual(places["system_modules_sha256"], systems["generated_sha256"])
        self.assertEqual(moments["model_sha256"], places["model_sha256"])
        expected = {n for r in systems["proofs"].values() for n in r["definitions"]}
        for report, key in ((places, "projection"), (moments, "selection"),
                            (stabilizers, "stabilizers"), (quadratic, "quadratic"),
                            (projectors, "projectors"), (index, "divisibility"),
                            (volume, "covolume")):
            for path, row in report[key].items():
                self.assertEqual(hashlib.sha256((ROOT / path).read_bytes()).hexdigest(), row["source_sha256"])
                program = parse_omega((ROOT / path).read_text())
                self.assertEqual([item.signature.name for item in program], row["definitions"])
                self.assertTrue(expected.isdisjoint(row["definitions"]))
                expected.update(row["definitions"])
            self.assertEqual(sorted("Transported." + n for n in expected), report["omega_translations"])

    def test_divisibility_refuses_changed_projectors_before_extraction(self):
        parent = json.loads((HERE / "reports/projectors.json").read_text())
        with TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "Projectors.lean").write_text("import Realize")
            with self.assertRaisesRegex(ValueError, "Changed input module Projectors"):
                divisibility.replay(work, parent)

    def test_covolume_rejects_a_replaced_matrix_argument(self):
        parent = json.loads((HERE / "reports/divisibility.json").read_text())
        with TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "Divisibility.lean").write_text("import Projectors")
            with self.assertRaisesRegex(ValueError, "Changed input module Divisibility"):
                covolume.replay(work, parent)

    def test_batch_refuses_an_unrelated_number_field_proof(self):
        read_report = batch.report
        pin = read_report("systems-saved")["omega"]

        def unrelated(name):
            data = read_report(name)
            if name == "projectors":
                data["quadratic_sha256"]["Realize"] = "0" * 64
            return data

        with patch.object(batch, "report", unrelated):
            with self.assertRaisesRegex(ValueError, "Inconsistent projectors extension"):
                batch.inputs(pin, "projectors")

    def test_batch_requires_every_inherited_height_input(self):
        matrix = batch.report("divisibility")
        height = batch.report("covolume")
        for module in height["inputs_sha256"]:
            with self.subTest(module=module):
                changed = {**height["inputs_sha256"], module: "0" * 64}
                with self.assertRaisesRegex(ValueError, "Inconsistent covolume extension"):
                    batch.check_parent("covolume", matrix, {**height, "inputs_sha256": changed})
        for key, bad in (("quadratic_sha256", {}), ("projectors_sha256", "0" * 64)):
            with self.subTest(key=key):
                with self.assertRaisesRegex(ValueError, "Inconsistent divisibility extension"):
                    batch.check_parent("divisibility", batch.report("projectors"), {**matrix, key: bad})

    def test_batch_measurements_match_the_replayed_modules(self):
        def report(name):
            return json.loads((HERE / "reports" / (name + ".json")).read_text())

        systems = report("systems-saved")
        modules = {**systems["proofs"], **report("places")["projection"], **report("moments")["selection"]}
        targets = {"reflect_zero", "impossible"}
        for name, stage in (("batch", "moments"), ("quadratic-batch", "quadratic"),
                            ("projectors-batch", "projectors"), ("covolume-batch", "covolume")):
            if stage == "quadratic":
                for extension in ("stabilizers", "quadratic"):
                    modules.update(report(extension)[extension])
            if stage == "projectors":
                modules.update(report(stage)[stage])
                targets.update(("product_idempotent", "product_symmetric"))
            if stage == "covolume":
                for extension in ("divisibility", "covolume"):
                    modules.update(report(extension)[extension])
            measurement = report(name)
            endpoint = report(stage)
            selected, _, root = batch.inputs(measurement["omega"], stage)
            self.assertEqual(selected, modules)
            self.assertEqual(root, endpoint["root"])
            self.assertEqual(measurement["root"], endpoint["root"])
            self.assertEqual(measurement["modules"], len(modules))
            original = measurement["original"]
            self.assertEqual(original["standalone_psi_bytes"], sum(m["psi_bytes"] for m in modules.values()))
            self.assertEqual(original["declarations"], len(endpoint["omega_translations"]))
            for variant in ("original", "three_inlined", "compact"):
                if variant == "three_inlined" and stage == "moments":
                    continue
                row = measurement[variant]
                self.assertEqual(row["total_bytes"], row["psi_bytes"] + row["index_bytes"])
                self.assertEqual(row["declarations"] + len(row["inlined"]), original["declarations"])
                self.assertEqual(set(row["extracted_certificate_bytes"]), targets)
