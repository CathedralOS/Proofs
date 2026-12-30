"""Lean-origin height arithmetic, including well-typed replacements of the claim."""
import tempfile
import unittest
from pathlib import Path

from authored import extract_program, interfaces_only
from dependent import parse_omega
from height import BINDINGS, NATIVE, SOURCE
from translate import pinned_tools


class HeightTest(unittest.TestCase):
    def extract(self, source):
        interfaces = interfaces_only(NATIVE.read_text())
        with self.assertRaises(ValueError):
            parse_omega(interfaces)
        with tempfile.TemporaryDirectory() as directory:
            return extract_program(pinned_tools(), Path(directory), source, interfaces, BINDINGS)

    def test_reconstruct_with_renamed_binders(self):
        source = SOURCE.read_text().replace("twisted", "changedForm").replace("subtotal", "charge")
        self.assertEqual(self.extract(source), parse_omega(NATIVE.read_text()))

    def test_scaled_height_alone_cannot_replace_the_conclusion(self):
        prefix, _ = SOURCE.read_text().split("    height original (add")
        weaker = prefix + "    height (mul scale twisted) index := integral\nend Determinant\n"
        with self.assertRaisesRegex(RuntimeError, "Type mismatch") as refused:
            self.extract(weaker)
        self.assertIn("Determinant.recover", str(refused.exception))

    def test_cannot_assume_the_desired_height(self):
        prefix, _ = SOURCE.read_text().split("(comparison :")
        target = "height original (add (add denominator index) volume)"
        stronger = prefix + f"(comparison : {target}) : {target} := comparison\nend Determinant\n"
        with self.assertRaisesRegex(RuntimeError, "Type mismatch") as refused:
            self.extract(stronger)
        self.assertIn("Determinant.recover", str(refused.exception))


if __name__ == "__main__":
    unittest.main()
