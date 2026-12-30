"""Test replay boundaries without invoking the compilers or downloading sources."""
import json
from pathlib import Path
import tempfile
import unittest

from landmarks.poincare.extinction import saved


class VerifiedInputsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.script = self.root / "TransportTarget.lean"
        self.module = self.root / "PoincareTransport/RankOne.lean"
        self.module.parent.mkdir()
        self.script.write_text("import PoincareTransport.RankOne\n")
        self.module.write_text("theorem rank_one : True := True.intro\n")
        self.base = {"generated_sha256": {
            "TransportTarget": saved.digest(self.script.read_bytes()),
            "PoincareTransport.RankOne": saved.digest(self.module.read_bytes()),
        }}

    def recover(self):
        return saved.inputs(self.script, self.base, self.root)

    def test_exact(self):
        self.assertEqual(self.recover(), (self.script.read_text(),
                         {"PoincareTransport.RankOne": self.module.read_text()}))

    def test_changed_script(self):
        self.script.write_text(self.script.read_text() + "axiom extra : False\n")
        with self.assertRaisesRegex(ValueError, "TransportTarget.lean"):
            self.recover()

    def test_changed_valid_proof(self):
        self.module.write_text("theorem rank_one : True := id True.intro\n")
        with self.assertRaisesRegex(ValueError, "RankOne.lean"):
            self.recover()


class ProofPathTest(unittest.TestCase):
    name = "Transported.rank_one"
    prior = "Poincare.from_presentation"
    base = {"paths": {name: [prior, name]}}
    old = f"Omega path {prior} -> {name}\n"
    new = f"Omega path {saved.TARGET} -> Poincare.Transport.unit -> {name}\n"

    def test_missing_new_path(self):
        with self.assertRaisesRegex(ValueError, "Changed extinction dependencies"):
            saved.paths(self.old, self.base)

    def test_duplicate(self):
        with self.assertRaisesRegex(ValueError, "Omega path"):
            saved.paths(self.old + self.new * 2, self.base)

    def test_changed_prior(self):
        with self.assertRaisesRegex(ValueError, "Transport proof paths changed"):
            saved.paths(self.new, self.base)

    def test_manifest(self):
        report = json.loads((saved.HERE / "saved.json").read_text())
        self.assertEqual(report["transport_sha256"], saved.digest(saved.BASE.read_bytes()))
        prior = json.loads(saved.BASE.read_text())
        self.assertEqual(set(prior["paths"]), set(report["paths"]))
        for name, path in report["paths"].items():
            self.assertEqual((path[0], path[-1]), (saved.TARGET, name))
        self.assertEqual(report["paths"][self.name][:6], [
            saved.TARGET, "Poincare.Extinction.smooth", "Poincare.Extinction.stages",
            "Poincare.Extinction.backward", "Poincare.Extinction.recognize_sum",
            "Poincare.Transport.unit"])
