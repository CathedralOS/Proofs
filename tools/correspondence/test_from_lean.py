"""Exercise extraction from elaborated human-written Lean proofs."""

import unittest

from dependent import declarations, parse_omega
from from_lean import SOURCES, checked_translation, extract
from landmarks import EXAMPLES
from lower import Lowering, lower_extracted


CANTOR = SOURCES["cantor"].read_text()
# Keep the complete statement and proof, excluding downstream users of missing.
MISSING = CANTOR.split("theorem fromMissing ", 1)[0] + "\nend OmegaProofs.Cantor\n"


class AuthoredLeanTest(unittest.TestCase):
    def test_interfaces_ignore_omega_proof_bodies(self):
        source = EXAMPLES["cantor"].read_text()
        stripped = "use {omega}/language/core/foundation.omg as proof;\n" + "\n".join(
            f"{sig.omega} ?;" for sig, _ in declarations(source))
        with self.assertRaises(ValueError):
            parse_omega(stripped)
        self.assertEqual([sig for sig, _ in declarations(stripped)],
                         [d.signature for d in parse_omega(source)])

    def test_tactic_proof_lifts_local_lambda(self):
        _, omega = checked_translation("cantor", CANTOR)
        lifted, endpoint = parse_omega(omega)
        self.assertEqual(lifted.body.head, "forward")
        self.assertEqual([a.head for a in lifted.body.args], ["a", "lifted_arg", "lifted_arg"])
        self.assertEqual(endpoint.body.head, lifted.signature.name)
        self.assertNotIn("backward", lifted.signature.scope)
        self.assertEqual(endpoint.signature, parse_omega(EXAMPLES["cantor"].read_text())[-1].signature)

    def test_proof_and_binder_changes_are_read_from_lean(self):
        alternate = MISSING.replace("exact refute (backward a refute)",
                                    "exact forward a (backward a refute) (backward a refute)")
        alternate = alternate.replace("forward", "direction").replace("backward", "converse")
        _, omega = checked_translation("cantor", alternate)
        endpoint = parse_omega(omega)[-1]
        self.assertEqual(endpoint.body.head, "forward")
        self.assertEqual([a.head for a in endpoint.body.args], ["a", "backward", "backward"])

    def test_strip_recovers_both_reference_applications(self):
        _, omega = checked_translation("strip", SOURCES["strip"].read_text())
        self.assertEqual(parse_omega(omega), parse_omega(EXAMPLES["strip"].read_text())[:2])

    def test_valid_proof_with_stronger_premise_is_refused(self):
        # Make a diagonal witness available unconditionally. The modified proof
        # typechecks against the modified Missing, but the required caller fails.
        weaker = MISSING.replace("(x ∈ rows x → F) → x ∈ rows a", "x ∈ rows a")
        weaker = weaker.replace("exact refute (backward a refute)", "exact refute (backward a)")
        with self.assertRaisesRegex(ValueError, "Type mismatch") as refused:
            extract("cantor", weaker)
        self.assertIn("OmegaProofs.Cantor.missing", str(refused.exception))

    def test_placeholder_refused(self):
        with self.assertRaisesRegex(ValueError, "axiom-free"):
            extract("cantor", MISSING.replace("exact refute (backward a refute)", "sorry"))

    def test_missing_or_duplicate_extractor_output_is_refused(self):
        theorem = {"Example.proof": "proof"}
        line = 'proof-term Example.proof {"var":0}\n'
        for report in ("", line * 2):
            with self.subTest(report=report), self.assertRaisesRegex(ValueError, "exactly one"):
                lower_extracted(report, theorem, {})

    def test_unmapped_constant_and_bad_local_are_refused(self):
        lowering = Lowering()
        with self.assertRaisesRegex(ValueError, "unsupported global"):
            lowering.term(None, {"const": "Classical.choice"}, ())
        with self.assertRaisesRegex(ValueError, "out-of-scope"):
            lowering.term(None, {"var": 0}, ())


if __name__ == "__main__":
    unittest.main()
