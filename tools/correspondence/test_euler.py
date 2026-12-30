"""Keep the original carrier controls for the Python translation fragment."""
import unittest
from pathlib import Path

from dependent import parse_omega
from lower import Lowering, var


class CarrierTest(unittest.TestCase):
    def setUp(self):
        source = Path(__file__).resolve().parents[2] / "landmarks/riemann/reflection/factors/product.omg"
        self.helper = parse_omega(source.read_text())[0]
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


if __name__ == "__main__":
    unittest.main()
