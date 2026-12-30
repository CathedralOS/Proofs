"""A finished run distinguishes source checking, execution and proof replay."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from verification.model import Port
from verification.report import record_run


class ReportTest(unittest.TestCase):
    def test_index_requires_saved_evidence_and_marks_focused_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "out"
            folder = root / "mathematics/logic"
            folder.mkdir(parents=True)
            (folder / "law.omg").write_text("law")
            (folder / "main.omg").write_text("caller")
            (root / "lean").mkdir()
            (root / "lean/Ref.lean").write_text("reference")
            ports = [
                Port("Source", "Ref", "a", [], source_directory="logic", replay=False),
                Port("Replay", "Ref", "b", [], source_directory="logic"),
            ]
            for port in ports:
                negative = out / port.name / "negative-1"
                negative.mkdir(parents=True)
                (negative / "omega-refusal.log").write_text("refused")
            with self.assertRaises(FileNotFoundError):
                record_run(root, out, ports, "lean", "omega", None, full=False)
            self.assertFalse((out / "report.json").exists())
            (out / "Replay/theorem.psi").write_bytes(b"certificate")
            record_run(root, out, ports, "lean", "omega", None, full=False)
            report = json.loads((out / "report.json").read_text())
            replay, source = report["ports"]
            self.assertFalse(report["cross_artifact_substitutions"])
            self.assertFalse(source["executed"])
            self.assertNotIn("artifact_sha256", source)
            self.assertEqual(source["refusals"], 1)
            self.assertTrue(replay["replayed"])
            self.assertEqual(replay["artifact_sha256"], hashlib.sha256(b"certificate").hexdigest())
            self.assertEqual(len(report["inputs_sha256"]), 3)
