"""Each proof has a stable name and an explicit home in the subject tree."""
from pathlib import Path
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
