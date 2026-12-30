"""Check structural round trips and mutations independent of proof-body names."""

import tempfile
import unittest
from pathlib import Path

from dependent import FOUNDATION, parse_lean, parse_omega, render
from landmarks import EXAMPLES, MATHLIB, challenge_source
from translate import check_omega, pinned_tools, run


def signatures(program):
    return [d.signature for d in program]


class DependentTest(unittest.TestCase):
    def test_round_trip(self):
        for name, source in EXAMPLES.items():
            with self.subTest(name=name):
                program = parse_omega(source.read_text())
                lean = render(program, True)
                inverted = parse_lean(lean, signatures(program))
                self.assertEqual(inverted, program)
                self.assertEqual(parse_omega(render(inverted, False)), program)

    def test_lean_input_replaces_a_proof(self):
        # Select a different witness while keeping the telescope unchanged.
        program = parse_omega(FOUNDATION + """
public let pick<v: |proof|::Level>(P: |proof|::Strict<v>, a: P, b: P): P = a;
""")
        lean = render(program, True).replace(":=\n  x_a", ":=\n  x_b")
        inverted = parse_lean(lean, signatures(program))
        omega = render(inverted, False)
        self.assertIn("=\n  b;", omega)
        lean_bin = pinned_tools()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            check_omega(omega, path)
            (path / "Pick.lean").write_text(lean)
            run([lean_bin, "Pick.lean"], path)

    def test_carrier_permutation_needs_matching_levels(self):
        source = EXAMPLES["poincare"].read_text()
        bad = source.replace("::<w, v, u, r, s, C", "::<u, v, w, r, s, C")
        with self.assertRaisesRegex(ValueError, "universe instantiation"):
            parse_omega(bad)

    def test_refuse_signature_or_scope_change(self):
        source = EXAMPLES["cantor"].read_text()
        program = parse_omega(source)
        lean = render(program, True)
        for changed in (
            lean.replace("x_F : Prop", "x_F : Type"),
            lean.replace("x_forward x_p x_p", "x_forward x_p sorry"),
            lean + "\naxiom extra : False",
        ):
            with self.subTest(source=changed), self.assertRaises(ValueError):
                parse_lean(changed, signatures(program))
        with self.assertRaises(ValueError):
            parse_omega(source.replace("Strict<v>", "Strict<u>"))

    def test_type_correct_weaker_claim_fails_cantor_challenge(self):
        source = EXAMPLES["cantor"].read_text()
        prefix, _ = source.split("): F = diagonal::<")
        weaker = prefix + "): rows(a, a) -> rows(a, a) -> F = forward(a);"
        generated = render(parse_omega(weaker), True)
        lean_bin = pinned_tools()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            check_omega(weaker, path)
            module = path / "Weaker.lean"
            module.write_text(generated)
            run([lean_bin, module], path)
            module.write_text(challenge_source("cantor", generated))
            with self.assertRaisesRegex(ValueError, "error: Type mismatch") as refused:
                run([lean_bin.with_name("lake"), "env", lean_bin, module], MATHLIB, timeout=180)
            self.assertIn("Transported.missing", str(refused.exception))
            self.assertIn("Missing rows", str(refused.exception))


if __name__ == "__main__":
    unittest.main()
