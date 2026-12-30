"""Each proof has a stable name and an explicit home in the subject tree."""
from pathlib import Path
import shlex
import subprocess
import sys
import unittest

import verify


class CatalogTest(unittest.TestCase):
    def test_all_sources_are_registered(self):
        math = verify.ROOT / "mathematics"
        lean = verify.ROOT / "lean"
        sources, wrappers, names = set(), set(), set()
        for port in verify.PORTS:
            with self.subTest(port=port.name):
                self.assertNotIn(port.name, names)
                names.add(port.name)
                for part in Path(port.source_directory).parts:
                    self.assertRegex(part, r"^[a-z][a-z0-9_]*$")
                self.assertTrue(port.source_directory)
                folder = math / port.source_directory
                sources.update(folder / f for f in (port.source_name, *port.source_dependencies))
                if port.replay and not port.run_source:
                    sources.add(folder / port.saved_caller)
                wrappers.add(lean / (port.lean_file + ".lean"))
        self.assertEqual(sources, set(math.rglob("*.omg")))
        self.assertEqual(wrappers, set(lean.rglob("*.lean")))

    def test_focused_run_selects_unique_exact_names(self):
        names = ["Bool.and_comm", "Function.cantor_surjective"]
        self.assertCountEqual([p.name for p in verify.select_ports(names + names)], names)
        with self.assertRaisesRegex(ValueError, "Unknown port"):
            verify.select_ports(names + ["Bool"])
        with self.assertRaises(ValueError):
            verify.select_ports([])

    def test_match_by_subject_file_declaration_and_import(self):
        for query in (" Logic/DIAGONAL ", "Cantor.lean", "OmegaProofs.Cantor.cantor",
                      "Mathlib.Logic.Function.Basic"):
            with self.subTest(query=query):
                self.assertIn("Function.cantor_surjective", verify.matching_names(verify.PORTS, query))
        self.assertIn("mul_left_comm.Bool", verify.matching_names(verify.PORTS, "left_projection.omg"))
        self.assertEqual(verify.matching_names(verify.PORTS), sorted(port.name for port in verify.PORTS))

    def test_description_names_the_actual_lean_declaration(self):
        for name, declaration in (("Int8.add_assoc", "Int8.add_assoc"),
                                  ("Bool.not_false", "Bool.not_false"),
                                  ("Function.cantor_surjective", "OmegaProofs.Cantor.cantor")):
            with self.subTest(name=name):
                port, = verify.select_ports([name])
                self.assertIn(f"Theorem   {declaration}\n", verify.describe(port))

    def test_descriptions_distinguish_checks(self):
        local, = verify.select_ports(["OmegaProofs.commonDividesRemainder"])
        self.assertIn("Reference local", verify.describe(local))
        self.assertNotIn("Execute", verify.describe(local))
        executed, = verify.select_ports(["mul_left_comm.Bool"])
        self.assertIn("Psi execution", verify.describe(executed))
        self.assertNotIn("saved proof replay", verify.describe(executed))
        replay, = verify.select_ports(["Bool.and_comm"])
        self.assertIn("and_comm/main.omg", verify.describe(replay))
        self.assertIn("saved proof replay", verify.describe(replay))

    def test_command_round_trips_a_prime_in_the_name(self):
        port, = verify.select_ports(["Nat.pow_succ'"])
        command = verify.describe(port).splitlines()[-1]
        self.assertEqual(shlex.split(command), ["python", "-B", "verify.py", "--port", port.name])

    def test_invalid_lookups_do_not_start_a_build(self):
        for args in [("--find", "  "), ("--find", "no_such_subject"),
                     ("--show", "missing"), ("--show", "Bool.and_comm", "--list")]:
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, "-B", "verify.py", *args], cwd=verify.ROOT,
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 2)
                self.assertIn("usage:", result.stderr)
                self.assertEqual(result.stdout, "")
