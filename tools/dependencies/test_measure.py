"""Exercise the compiled walker, including assumptions omitted by a body-only scan."""

import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from measure import HERE, compile_graph, emit, follow_local, graph_from_lines, local_modules, reachable, summarize, verify


class ClosureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # A deliberately unfinished theorem is appended only to the disposable input.
        source = (HERE / "Example.lean").read_bytes() + b"\ntheorem unfinished : True := by sorry\n"
        cls.graph = compile_graph(source, ["Example.typeOnly", "Example.viaOpaque",
                                           "Example.clean", "unfinished"])

    def test_local_body_path_excludes_type_only_references(self):
        graph = {n: row for n, row in self.graph.items() if n.startswith("Example.")}
        self.assertNotIn("Example.witness", follow_local(graph, "Example.typeOnly"))
        with self.assertRaisesRegex(ValueError, "Unexpected local axiom Example.witness"):
            follow_local(graph, "Example.typeOnly", full=True)
        with self.assertRaisesRegex(ValueError, "Unexpected local axiom Example.witness"):
            follow_local(graph, "Example.viaOpaque")
        with self.assertRaisesRegex(ValueError, "Missing local root"):
            follow_local(graph, "Example.absent")

    def test_signature_only_assumption(self):
        row = self.graph["Example.typeOnly"]
        self.assertIn("Example.witness", row["type_refs"])
        self.assertNotIn("Example.witness", row["body_refs"])
        self.assertEqual(summarize(self.graph, row["name"])["refused"], ["Example.witness"])

    def test_opaque_body_is_followed(self):
        self.assertIn("Example.witness", self.graph["Example.evidence"]["body_refs"])
        row = summarize(self.graph, "Example.viaOpaque", ["Example.witness"])
        self.assertEqual(row["axioms"], ["Example.witness"])
        self.assertEqual(row["refused"], [])

    def test_unrelated_axiom_and_hole_are_excluded(self):
        row = summarize(self.graph, "Example.clean")
        self.assertEqual(row["axioms"], [])
        self.assertEqual(row["same_module"], row["root_only"])
        self.assertEqual(row["full"]["declarations"], 3)  # clean, True, True.intro
        self.assertIn("True.intro", self.graph["True"]["structure_refs"])

    def test_sorry_always_refused(self):
        row = summarize(self.graph, "unfinished", ["sorryAx"])
        self.assertIn("sorryAx", row["refused"])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(emit({"roots": [row]}), 1)

    def test_local_read_keeps_import_edges_and_matches_full_counts(self):
        local = compile_graph((HERE / "Example.lean").read_bytes(), [], local=True)
        self.assertEqual(local["Example.typeOnly"], self.graph["Example.typeOnly"])
        self.assertNotIn("True.intro", local)
        self.assertIn("True.intro", local["Example.typeOnly"]["body_refs"])
        with self.assertRaisesRegex(ValueError, "missing True.intro"):
            reachable(local, ["Example.typeOnly"])

    def test_missing_and_duplicate_declarations_fail(self):
        graph = self.graph.copy()
        del graph["Example.witness"]
        with self.assertRaisesRegex(ValueError, "missing Example.witness"):
            reachable(graph, ["Example.typeOnly"])
        with self.assertRaisesRegex(ValueError, "Ambiguous"):
            graph_from_lines('{"name":"x"}\n{"name":"x"}')


if __name__ == "__main__":
    unittest.main()

    def test_local_modules_preserve_ownership_and_reject_collisions(self):
        lean, _ = verify.lean_toolchain()
        with TemporaryDirectory() as directory:
            work = Path(directory)
            for name in ("First", "Second"):
                source = work / f"{name}.lean"
                source.write_text(f"theorem {name}.exampleProof : True := True.intro\n")
                verify.run([lean, "-j1", "-R", work, "-o", source.with_suffix(".olean"), source])
            combined = local_modules(work, lean, ("First", "Second"))
            for name in ("First", "Second"):
                self.assertEqual(combined[f"{name}.exampleProof"]["module"], name)
            self.assertNotIn("True.intro", combined)
            with self.assertRaisesRegex(ValueError, "Ambiguous"):
                local_modules(work, lean, ("First", "First"))
