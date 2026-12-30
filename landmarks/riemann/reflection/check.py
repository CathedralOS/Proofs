"""Check the single primitive-character premise against all five endpoints."""
from pathlib import Path
import os
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "tools/correspondence"), str(HERE.parent)]
import verify
from baseline import sources
from dependent import parse_lean, parse_omega, render
from landmarks import challenge_source


def translate(path, work, compiler):
    source = path.read_text()
    original = parse_omega(source)
    generated = render(original, True)
    back = parse_lean(generated, [d.signature for d in original])
    restored = render(back, False)
    if back != original or parse_omega(restored) != original:
        raise RuntimeError(f"Proof changed in translation of {path}")

    def check(text, status):
        (work / "term.omg").write_text(text)
        env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library"))
        return verify.run(["mbx", "exec", compiler, "--check", "term.omg"],
                          cwd=work, env=env, expected=(status,))

    check(source, 0)
    check(restored, 0)
    if path.name == "primitive.omg":
        for step, incorrect in (("direct(descend(zero))", "direct(zero)"),
                                ("divide(reflect(complete(descend(zero))))", "descend(zero)")):
            refusal = check(source.replace(step, incorrect), 1)
            if "declaration `reflect_zero`" not in refusal or "ArgumentTypeMismatch" not in refusal:
                raise RuntimeError(refusal)
    return generated


def main(work):
    lean, _ = verify.lean_toolchain()
    compiler = verify.prepare_compiler()
    checkout, lake, env = verify.prepare_mathlib(lean, {"Mathlib.NumberTheory.LSeries.Nonvanishing"})
    primitive = translate(HERE / "primitive.omg", work, compiler)
    strip = translate(HERE.parent / "from_strip.omg", work, compiler)
    # Only the upstream definitions enter this challenge, never the theorems.
    definitions = sources("grh")["Statements"].decode().removeprefix("import Mathlib\n")
    imports, body = (HERE / "Primitive.lean").read_text().split("\n", 1)
    reference = challenge_source("strip", strip)
    if not reference.startswith(imports + "\n"):
        raise RuntimeError("Expected the same Mathlib import for both reductions")
    module = "\n".join([reference, primitive.removeprefix("import Init.Prelude\n"), body,
                         definitions, (HERE.parent / "Endpoints.lean").read_text(),
                         (HERE / "Equivalence.lean").read_text(), "#print axioms Transported.reflect_zero"])

    def run(text, status):
        path = work / "Reflection.lean"
        path.write_text(text)
        return verify.run([lake, "env", lean, path], cwd=checkout, env=env, expected=(status,))

    result = run(module, 0)
    expected = ["'Transported.reflect_zero' does not depend on any axioms"]
    for name in ("strip", "equivalent", "endpoints"):
        expected.append(f"'Reflection.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not set(expected).issubset(result.splitlines()):
        raise RuntimeError(result)
    print(*expected, sep="\n")
    # The weaker bound only covers the region to the right of 2/3.
    refusal = run(module.replace("1 / 2 < s.re → s.re < 1", "2 / 3 < s.re → s.re < 1"), 1)
    if not all(part in refusal for part in ("mismatch", "2 / 3", "1 / 2")):
        raise RuntimeError(refusal)
    print("Both Omega mutations and the weakened Lean bound were refused.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(directory))
