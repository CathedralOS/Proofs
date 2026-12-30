"""Compare two proofs of the same uniform determinant bound, stopping at Mathlib."""
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, lines

sys.path.insert(0, str(ROOT / "tools/dependencies"))
from measure import count, compile_graph, verify
from baseline import PIN


ORIGINAL = "New.norm_det_formGram_le"
DIRECT = "New.trace_det_formGram_le"


def source():
    gaussian = "Lib/General/Analysis/GaussianIntegral"
    minor = "Lib/General/LinearAlgebra/MinorProducts"
    gram = "Lib/General/LinearAlgebra/GramDeterminant"
    direct = lines(gram, 116, 118).replace("norm_det_formGram_le", "trace_det_formGram_le")
    return "\n\n".join([
        "import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs",
        "import Mathlib.Analysis.CStarAlgebra.Matrix",
        "import Mathlib.Analysis.Complex.Polynomial.Basic",
        (HERE / "Gram.lean").read_text(),
        lines(gaussian, 33, 37), lines(gaussian, 56, 94),
        lines(minor, 238, 257), lines(minor, 274, 294),
        "namespace New\nopen Real Matrix\nopen scoped ComplexOrder",
        lines(gram, 95, 124).replace("formGram, mul_apply", "formGram, Matrix.mul_apply, Function.swap"),
        direct + "\n  exact Inequality.uniformGram (posSemidef_formGram hG v) hv",
        "end FormGram\nend New",
        f"#print axioms {ORIGINAL}", f"#print axioms {DIRECT}",
    ]).encode()


def compare():
    text = source()
    roots = [ORIGINAL, DIRECT]
    required = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in roots]
    graph = compile_graph(text, roots, mathlib=True, local=True, required_reports=required)

    def local(root):
        pending, reached = [root], set()
        while pending:
            name = pending.pop()
            if name in reached or name not in graph:
                continue
            reached.add(name)
            row = graph[name]
            if row["kind"] == "axiom":
                raise RuntimeError(f"Unexpected local axiom {name}")
            for field in ("type_refs", "body_refs", "structure_refs"):
                pending.extend(row[field])
        return reached

    old, new = map(local, roots)
    if not {"New.hadamard_det_inequality", "New.fischer_det_inequality",
            "New.ostrowski_taussky"}.issubset(old - new):
        raise RuntimeError("Missing original determinant proof dependencies")
    if not {"Inequality.uniformGram", "Inequality.traceBound"}.issubset(new - old):
        raise RuntimeError("Missing trace proof dependencies")
    if "New.posSemidef_formGram" not in old & new:
        raise RuntimeError("Missing common Gram construction")
    return {
        "scope": "local declarations, excluding imported Mathlib and Lean",
        "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "upstream_commit": PIN,
        "source_sha256": hashlib.sha256(text).hexdigest(),
        ORIGINAL: count(graph, old), DIRECT: count(graph, new), "common": count(graph, old & new),
    }


if __name__ == "__main__":
    os.environ["LEAN_NUM_THREADS"] = "1"
    report = compare()
    print(json.dumps(report, indent=2, sort_keys=True))
