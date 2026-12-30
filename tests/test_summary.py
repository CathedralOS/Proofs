"""The public counts come from disjoint, intact runs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from verification.model import Port
from verification.report import record_run
from verification.summary import summarize


class SummaryTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "omega-revision").write_text("pin")
        (self.root / "lean").mkdir()
        (self.root / "lean/Ref.lean").write_text("statement")
        folder = self.root / "mathematics/logic"
        folder.mkdir(parents=True)
        for name in ("law.omg", "main.omg"):
            (folder / name).write_text("proof")
        self.ports = [Port("A", "Ref", "first", [], replay=False, source_directory="logic"),
                      Port("B", "Ref", "second", [], source_directory="logic")]
        self.runs = []
        for port in self.ports:
            run = self.root / f"run-{port.name}"
            self.runs.append(run)
            entry = run / port.name
            (entry / "negative-1").mkdir(parents=True)
            (entry / "negative-1/omega-refusal.log").write_text("rejected")
            (entry / "lean.log").write_text("version\n")
            (entry / "omega-check.log").write_text("compiled law")
            if port.replay:
                (entry / "theorem.psi").write_bytes(b"proof")
                (entry / "omega-run.log").write_text("Psi exit 0")
                (entry / "omega-replay.log").write_text(
                    "B: saved proof accepted with no axioms; same proof refused on a different goal")
            record_run(self.root, run, [port], "version", "pin", None, full=False)

    def test_count_shared_files_once_and_distinguish_replay(self):
        counts = summarize(self.root, self.runs, self.ports)
        self.assertEqual(counts["negative_controls"], 2)
        self.assertEqual(counts["replayed"], 1)
        self.assertEqual(counts["source_only"], 1)
        self.assertEqual(counts["omega_source_files"], 1)
        self.assertEqual(counts["uncovered"], 0)
        self.assertEqual(summarize(self.root, self.runs[:1], self.ports)["uncovered"], 1)

    def test_duplicate_and_modified_evidence(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            summarize(self.root, self.runs * 2, self.ports)
        (self.runs[1] / "B/theorem.psi").write_bytes(b"other")
        with self.assertRaisesRegex(ValueError, "Changed artifact"):
            summarize(self.root, self.runs, self.ports)
        (self.root / "lean/Ref.lean").write_text("different")
        with self.assertRaisesRegex(ValueError, "Changed source"):
            summarize(self.root, self.runs, self.ports)

    def test_missing_controls(self):
        (self.runs[0] / "A/negative-1/omega-refusal.log").unlink()
        with self.assertRaisesRegex(ValueError, "Missing refusal"):
            summarize(self.root, self.runs, self.ports)
