"""Translate a saved, verified Omega proof into Lean and compare compiled bodies."""
import argparse
import json
import re
from pathlib import Path
import sys
import tempfile

from dependent import parse_omega, render
from translate import ROOT, pinned_tools

sys.path.insert(0, str(ROOT))
import verify
from receiver import definitions


def universes(indices):
    return ".{" + ", ".join(f"u{i}" for i in indices) + "}" if indices else ""


def saved_module(rows, *, wrap_root=False):
    """Use the kernel terms alone. Retain carrier levels and interpret Strict as Prop."""
    lines = ["import Init.Prelude", "namespace Saved"]
    helpers = {}
    for row in rows:
        index, count = row["index"], row["levels"]
        if type(index) is not int or index < 0 or (helpers and index <= max(helpers)):
            raise ValueError("expected an ordered declaration prefix")
        types, strict = set(), set()

        def level(i):
            if type(i) is not int or not 0 <= i < count:
                raise ValueError("unknown level")
            return i

        def term(node, depth=0):
            kind, *args = node
            if kind == "type":
                u = level(*args)
                types.add(u)
                return f"(Type u{u})"
            if kind == "strict":
                strict.add(level(*args))
                return "Prop"
            if kind == "var":
                i, = args
                if type(i) is not int or not 0 <= i < depth:
                    raise ValueError("unbound variable")
                return f"v{depth - 1 - i}"
            if kind == "const":
                key, actual = args
                if type(key) is not int or key not in helpers:
                    raise ValueError("unknown helper")
                arity, carriers, propositions = helpers[key]
                if len(actual) != arity:
                    raise ValueError("wrong helper universe arity")
                inst = [level(i) for i in actual]
                strict.update(inst[i] for i in propositions)
                levels = [inst[i] for i in carriers]
                types.update(levels)
                return f"d{key}" + universes(levels)
            if kind == "apply":
                fn, arg = args
                return f"({term(fn, depth)} {term(arg, depth)})"
            if kind in ("lambda", "pi"):
                domain, body = args
                binder = f"(v{depth} : {term(domain, depth)})"
                head = f"fun {binder} =>" if kind == "lambda" else f"∀ {binder},"
                return f"({head} {term(body, depth + 1)})"
            raise ValueError(f"unsupported node {kind}")

        ty, proof = term(row["type"]), term(row["body"])
        if types & strict or len(strict) > 1 or len(types | strict) != count:
            raise ValueError("expected separate, fully accounted universes")
        carriers = sorted(types)
        helpers[index] = count, carriers, strict
        if wrap_root and row is rows[-1]:
            proof = f"id ({proof})"
        lines.append(f"def d{index}{universes(carriers)} : {ty} :=\n  {proof}")
    if not helpers:
        raise ValueError("missing root")
    return "\n\n".join([*lines, "end Saved"]) + "\n"


def compare(lean, rows, source, target):
    program = parse_omega(source)
    if len(rows) != len(program) or program[-1].signature.name != target:
        raise ValueError("expected the complete ordered dependency slice")
    saved = saved_module(rows)
    pairs = [(f'Saved.d{row["index"]}', f"Transported.{decl.signature.name}")
             for row, decl in zip(rows, program)]
    checks = ", ".join(f"(`{a}, `{b})" for a, b in pairs)
    prelude = "import Init.Prelude\n"
    header = Path(__file__).with_name("Compare.lean").read_text()
    def module(export):
        imports = header + "\n" + render(program, True).removeprefix(prelude)
        return imports + "\n" + export.removeprefix(prelude) + f"\nrun_meta Compare.check [{checks}]\n"

    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Check.lean"
        path.write_text(module(saved))
        report = verify.run([lean, "-j1", path], cwd=path.parent)
        if not all(f"matched {a} with {b}" in report.splitlines() for a, b in pairs):
            raise ValueError(report)
        # The same proposition still has a proof, but its root term has changed.
        path.write_text(module(saved_module(rows, wrap_root=True)))
        rejected = verify.run([lean, "-j1", path], cwd=path.parent, expected=(1,))
        if f"different compiled proof body for Transported.{target}" not in rejected:
            raise ValueError(rejected)
    return saved


def substitute(lean, receiver, target, path, module):
    """Insert only a verified proof prefix, keeping the surrounding Lean callers."""
    source = definitions.EXAMPLES[target].slice(target)
    program = parse_omega(source)
    text = definitions.receive(receiver, target, "terms", path.resolve())
    rows = json.loads(text)
    saved = compare(lean, rows, source, target)
    print(f"Replayed {target} from {path}. Verified {len(rows)} proof bodies.")
    return replace_program(module, program, rows, saved)


def replace_program(module, program, rows, saved):
    """Replace one translated block using the names of its matched declarations."""
    names = {f'd{row["index"]}': decl.signature.name for row, decl in zip(rows, program)}
    # Rebind the generated names after the compiled-body comparison.
    # The downstream caller and its original type stay unchanged.
    body = saved.split("namespace Saved", 1)[1].rsplit("end Saved", 1)[0].strip()
    renamed = re.sub(r"\bd[0-9]+\b", lambda m: names[m.group()], body)
    original = render(program, True).split("namespace Transported", 1)[1].rsplit("end Transported", 1)[0].strip()
    if module.count(original) != 1:
        raise ValueError(f"Expected one translation of {program[-1].signature.name}")
    return module.replace(original, renamed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=definitions.EXAMPLES)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    lean = pinned_tools()
    receiver = verify.build_executable("definitions", "--locked", "--manifest-path",
                                       ROOT / "receiver/Cargo.toml", "--example", "definitions")
    data = definitions.receive(receiver, args.target, "terms", args.certificate.resolve())
    source = definitions.EXAMPLES[args.target].slice(args.target)
    sys.stdout.write(compare(lean, json.loads(data), source, args.target))


if __name__ == "__main__":
    main()
