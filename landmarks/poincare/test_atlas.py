"""Each replay must reach the saved definitions it actually uses."""
import hashlib
import json
from pathlib import Path
import re
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class AtlasTest(unittest.TestCase):
    def check_paths(self, report, root):
        for key in ("mathlib", "omega"):
            self.assertEqual(report[key], (ROOT / f"{key}-revision").read_text().strip())
        targets, names = [], []
        for source, record in report["proofs"].items():
            data = (ROOT / source).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), record["source_sha256"])
            actual = re.findall(r"^(?:public )?let (\w+)", data.decode(), re.MULTILINE)
            self.assertEqual(actual, record["definitions"])
            names.extend("Transported." + n for n in actual)
            targets.extend(record["independent_targets"])
        self.assertEqual(targets, ["avoid"])
        self.assertEqual(sorted(names), sorted(report["paths"]))
        for name, path in report["paths"].items():
            self.assertEqual(path[0], root)
            self.assertEqual(path[-1], name)
            self.assertEqual(len(set(path)), len(path))

    def test_presentation_adds_exactly_the_rank_one_argument(self):
        atlas = json.loads((HERE / "atlas/saved.json").read_text())
        transport = json.loads((HERE / "transport/saved.json").read_text())
        self.check_paths(atlas, "Poincare.from_atlas")
        self.check_paths(transport, "Poincare.from_presentation")
        for pin in ("lean", "geometry", "problem"):
            self.assertEqual(transport[pin], atlas[pin])
        for source, proof in atlas["proofs"].items():
            self.assertEqual(transport["proofs"][source], proof)
        self.assertEqual(set(transport["paths"]) - set(atlas["paths"]), {"Transported.rank_one"})
        self.assertIn("Poincare.Transport.unit", transport["paths"]["Transported.rank_one"])
        files = transport["proofs"]
        self.assertEqual(transport["sizes"]["source_bytes"], sum((ROOT / path).stat().st_size for path in files))
        self.assertEqual(transport["sizes"]["psi_bytes"], sum(row["psi_bytes"] for row in files.values()))
