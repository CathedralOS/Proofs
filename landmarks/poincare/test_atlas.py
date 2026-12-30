"""The recorded atlas paths must cover the definitions in the pinned files."""
import hashlib
import json
from pathlib import Path
import re
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class AtlasTest(unittest.TestCase):
    def test_all_saved_definitions_reached(self):
        report = json.loads((HERE / "atlas/saved.json").read_text())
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
            self.assertEqual(path[0], "Poincare.from_atlas")
            self.assertEqual(path[-1], name)
            self.assertEqual(len(set(path)), len(path))
