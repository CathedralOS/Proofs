"""Proof correspondence tests, including runs of both independent checkers."""

import unittest
from pathlib import Path

from translate import Claim, check, tokens, translate

EXAMPLES = Path(__file__).parent / "examples"
COMPOSITION = Claim.parse((EXAMPLES / "composition.claim").read_text())
OMEGA = (EXAMPLES / "composition.omg").read_text()
BRANCH = Claim.parse((EXAMPLES / "branch.claim").read_text())
LEAN = (EXAMPLES / "branch.lean").read_text()


class TranslationTest(unittest.TestCase):
    def test_lean_to_omega(self):
        generated = translate(BRANCH, LEAN, ".lean")
        self.assertIn("combine(p, pq(p))", generated)
        self.assertEqual(tokens(translate(BRANCH, generated, ".omg")), tokens(LEAN))
        check(BRANCH, LEAN, generated)

    def test_omega_to_lean(self):
        generated = translate(COMPOSITION, OMEGA, ".omg")
        self.assertIn("qr (pq p)", generated)
        self.assertEqual(tokens(translate(COMPOSITION, generated, ".lean")), tokens(OMEGA))
        check(COMPOSITION, generated, OMEGA)

    def test_alternate_proofs_keep_the_selected_witness(self):
        statement = "selectproof (P : Prop) (first : P) (second : P) : P"
        claim = Claim.parse(statement)
        for witness in ("first", "second"):
            lean = f"import Init.Prelude\ntheorem {statement} := {witness}"
            self.assertTrue(translate(claim, lean, ".lean").endswith(f"= {witness};\n"))

    def test_weaker_valid_statement_is_refused(self):
        weaker = OMEGA.replace(": R = qr(pq(p));", ": Q = pq(p);")
        with self.assertRaisesRegex(ValueError, "expected 'R'"):
            translate(COMPOSITION, weaker, ".omg")

    def test_unsupported_or_malformed_source(self):
        for source in (
            LEAN.replace("import Init.Prelude", "import Mathlib"),
            LEAN.replace("(p : P)", "(p : P) (r : R)"),
            LEAN.replace("combine p (pq p)", "sorry"),
            LEAN.replace("(pq p)", "pq p"),
            LEAN + "axiom extra : False",
            LEAN.replace("combine p (pq p)", "combine p p"),
        ):
            with self.subTest(source=source), self.assertRaises(ValueError):
                translate(BRANCH, source, ".lean")
        for source in (OMEGA.replace("Strict<0>", "Strict<1>"), OMEGA.replace("qr(pq(p))", "qr(p)")):
            with self.subTest(source=source), self.assertRaises(ValueError):
                translate(COMPOSITION, source, ".omg")

    def test_ambiguous_challenge_is_refused(self):
        for claim in ("f (P : Prop) (P : Prop) (p : P) : P",
                      "f (P : Prop) (p : P) (p : P) : P",
                      "f (P : Prop) (p : Q) : P"):
            with self.subTest(claim=claim), self.assertRaises(ValueError):
                Claim.parse(claim)

    def test_compilers_reject_wrong_argument_without_parser(self):
        omega = translate(BRANCH, LEAN, ".lean")
        with self.assertRaisesRegex(ValueError, "Application type mismatch"):
            check(BRANCH, LEAN.replace("combine p (pq p)", "combine p p"), omega)
        with self.assertRaisesRegex(ValueError, "ArgumentTypeMismatch"):
            check(BRANCH, LEAN, omega.replace("combine(p, pq(p))", "combine(p, p)"))


if __name__ == "__main__":
    unittest.main()
