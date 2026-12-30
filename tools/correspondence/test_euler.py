"""Lean-first Euler-factor extraction and polymorphic helper controls."""
import tempfile
import unittest
from pathlib import Path

from dependent import parse_omega
from euler import FULL, LEAN, NATIVE, THEOREMS, from_lean, interfaces_only, product_source
from inline import compact
from lower import Lowering, var
from translate import pinned_tools


class CarrierTest(unittest.TestCase):
    def setUp(self):
        self.helper = parse_omega(NATIVE.read_text())[0]
        self.sig = self.helper.signature
        self.lowering = Lowering()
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
    def extract(self, source, theorems=THEOREMS):
        # These bodies cannot be parsed. The only usable proof is the one in Lean.
        interfaces = interfaces_only()
        with self.assertRaises(ValueError):
            parse_omega(interfaces)
        with tempfile.TemporaryDirectory() as directory:
            return from_lean(pinned_tools(), Path(directory), source, interfaces, theorems=theorems)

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

    def test_product_reconstructs_the_factor_and_induction(self):
        program = self.extract(product_source(), FULL)
        self.assertEqual([d.signature.name for d in program], list(FULL.values()))
        reference = compact(parse_omega(NATIVE.read_text()), keep=("impossible",))
        self.assertEqual(program[2:], reference[2:])
        self.assertEqual(program[-1].body.head, "induction")
        self.assertEqual(program[-1].body.args[0].types, ("X", "I"))
        self.assertEqual(program[-1].body.args[-1].head, "at_index")

    def test_nonzero_unit_does_not_prove_nonzero_product(self):
        prefix, _ = product_source().split("    nz (product (factor")
        changed = prefix + "    nz one := unitNZ\nend Euler\n"
        with self.assertRaisesRegex(RuntimeError, "Type mismatch") as refused:
            self.extract(changed, FULL)
        self.assertIn("Euler.productNonzero", str(refused.exception))

    def test_opaque_factor_is_refused(self):
        prefix, _ = product_source().split("/-- Apply the single-factor")
        changed = prefix.replace("def factor ", "opaque factor ") + "end Euler\n"
        with self.assertRaisesRegex(RuntimeError, "expected definition Euler.factor"):
            self.extract(changed, {"Euler.factor": "factor"})


if __name__ == "__main__":
    unittest.main()
