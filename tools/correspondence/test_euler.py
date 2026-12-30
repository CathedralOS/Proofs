"""Lean-first Euler-factor extraction and polymorphic helper controls."""
import tempfile
import unittest
from pathlib import Path

from carriers import CarrierLowering
from dependent import FOUNDATION, declarations, parse_omega
from euler import LEAN, NATIVE, from_lean
from lower import var
from translate import pinned_tools


class CarrierTest(unittest.TestCase):
    def setUp(self):
        self.helper = parse_omega(NATIVE.read_text())[0]
        self.sig = self.helper.signature
        self.lowering = CarrierLowering()
        self.lowering.add(self.sig, self.helper.body)
        self.lowering.globals["Source.apart"] = self.sig.name

    def call(self, *args):
        scope = tuple(map(var, self.sig.variables))
        return self.lowering.term(self.sig, {"fn": {"const": "Source.apart"}, "args": args}, scope)

    def test_partial_application_retains_its_carrier(self):
        application = self.call({"var": 0}, {"var": 1})
        self.assertEqual(application.head, "separate")
        self.assertEqual(application.types, ("X",))
        self.assertEqual(application.args, (var("same"),))

    def test_rejects_missing_carrier_value_and_compound_argument(self):
        with self.assertRaisesRegex(ValueError, "wrong helper type arguments"):
            self.call()
        with self.assertRaisesRegex(ValueError, "wrong helper type arguments"):
            self.call({"var": 1})
        with self.assertRaisesRegex(ValueError, "plain carrier"):
            self.call({"fn": {"var": 0}, "args": [{"var": 1}]})


class AuthoredEulerTest(unittest.TestCase):
    def extract(self, source):
        # These bodies cannot be parsed. The only usable proof is the one in Lean.
        interfaces = FOUNDATION + "\n" + "\n".join(
            f"{sig.omega} ?;" for sig, _ in declarations(NATIVE.read_text()))
        with tempfile.TemporaryDirectory() as directory:
            return from_lean(pinned_tools(), Path(directory), source, interfaces)

    def test_lean_proof_and_partial_call_without_omega_bodies(self):
        helper, root = self.extract(LEAN.read_text())
        self.assertEqual(helper.signature.name, "separate")
        self.assertEqual(root.signature.name, "impossible")
        self.assertEqual(root.body.head, helper.signature.name)
        self.assertEqual(root.body.types, ("X",))
        self.assertEqual(root.body.args[-1].head, "chain")
        self.assertEqual(root.signature, parse_omega(NATIVE.read_text())[2].signature)

    def test_valid_proof_requiring_the_conclusion_is_refused(self):
        prefix, _ = LEAN.read_text().split("    (vanish :")
        changed = prefix + "    (vanish : F) : F := vanish\nend Euler\n"
        with self.assertRaisesRegex(RuntimeError, "Type mismatch") as refused:
            self.extract(changed)
        self.assertIn("Euler.impossible", str(refused.exception))

    def test_placeholder_is_refused(self):
        prefix, _ = LEAN.read_text().split("  have nonzero")
        with self.assertRaisesRegex(RuntimeError, "axiom-free"):
            self.extract(prefix + "  sorry\nend Euler\n")


if __name__ == "__main__":
    unittest.main()
