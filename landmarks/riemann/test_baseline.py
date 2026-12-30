"""Local tests for import accounting, with no Lean or upstream checkout."""
import unittest
from graphlib import CycleError

from baseline import measure


class BaselineTest(unittest.TestCase):
    def test_shared_dependency_counted_once(self):
        result = measure({
            "Main": b"import New.A\nimport New.B\n",
            "New.A": b"import Lib.Base\n",
            "New.B": b"import Lib.Base\n",
            "Lib.Base": b"import Mathlib\n",
            "Unused": b"-- unreachable\n",
        })
        self.assertEqual(result["all"]["modules"], 5)
        self.assertEqual(result["main_closure"]["modules"], 4)
        self.assertEqual(result["main_closure"]["lines"], 5)
        self.assertEqual(result["sections"]["Lib"]["bytes"], 15)
        self.assertEqual(result["local_edges"], 4)
        self.assertEqual(result["longest_chain_modules"], 3)

    def test_missing_import(self):
        with self.assertRaisesRegex(ValueError, "unknown import New.Missing"):
            measure({"Main": b"import New.Missing\n"})

    def test_cycle(self):
        with self.assertRaises(CycleError):
            measure({"Main": b"import Lib.A\n", "Lib.A": b"import Main\n"})
