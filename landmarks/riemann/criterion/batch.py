"""Replay the Omega modules reached from a conditional theorem in one Psi file."""
import argparse
import hashlib
import json

from compress import names
from saved import HERE, ROOT, evidence, extensions_through, tools, verify
from certificate import definitions, saved_module
from dependent import FOUNDATION, parse_omega, render
from inline import compact
from module_replay import emit_psi, extract, target_rows


def digest(data):
    return hashlib.sha256(data).hexdigest()


def report(name):
    return json.loads((HERE / "reports" / f"{name}.json").read_text())


def check_endpoint(modules, data, root):
    terms = sorted("Transported." + n for r in modules.values() for n in r["definitions"])
    if (data["root"] != root or data["omega_translations"] != terms
            or len(set(terms)) != len(terms)):
        raise ValueError(f"Changed compiled dependencies for {root}")


# Compare the complete set of parent hashes carried by each extension.
LINKS = {
    "stabilizers": ("averaging_sha256", "averaging_sha256", "Criterion.fromStabilizers"),
    "quadratic": ("stabilizers_sha256", "stabilizers_sha256", "Criterion.fromQuadratic"),
    "projectors": ("generated_sha256", "quadratic_sha256", "Criterion.fromProjectors"),
    "divisibility": ("projectors_sha256", "projectors_sha256", "Criterion.fromDivisibility"),
}


def check_parent(name, previous, stage):
    if name == "covolume":
        expected = {**previous["quadratic_sha256"], "Projectors": previous["projectors_sha256"],
                    "Divisibility": previous["divisibility_sha256"]}
        if stage["inputs_sha256"] != expected:
            raise ValueError("Inconsistent covolume extension")
        return "Criterion.fromCovolume"
    parent_key, child_key, root = LINKS[name]
    if previous[parent_key] != stage[child_key] or (
            name == "divisibility" and previous["quadratic_sha256"] != stage["quadratic_sha256"]):
        raise ValueError(f"Inconsistent {name} extension")
    return root


def inputs(pin, endpoint):
    systems, places, moments = report("systems-saved"), report("places"), report("moments")
    smaller = report("compact")
    for data in (systems, smaller):
        if data["omega"] != pin or data["lean"] != verify.LEAN_COMMIT:
            raise ValueError("Changed compiler pins")
    if (systems["generated_sha256"] != places["system_modules_sha256"]
            or places["model_sha256"] != moments["model_sha256"]):
        raise ValueError("Inconsistent replay reports")
    modules = {**systems["proofs"], **places["projection"], **moments["selection"]}
    check_endpoint(modules, moments, "Criterion.fromMoments")
    previous = moments
    for name in extensions_through(endpoint):
        if name in ("places", "moments"):
            continue
        stage = report(name)
        root = check_parent(name, previous, stage)
        if modules.keys() & stage[name].keys():
            raise ValueError(f"Inconsistent {name} extension")
        modules.update(stage[name])
        check_endpoint(modules, stage, root)
        previous = stage
    # Independent certificates retain all earlier declarations. Put their modules first.
    order = sorted(modules, key=lambda p: not modules[p]["independent_targets"])
    return {p: modules[p] for p in order}, smaller["changes"], previous["root"]


def standalone(receiver, work, source, record):
    """Rebuild the baseline. Check the exact bytes and the saved Lean interpretation."""
    source_hash = digest(source.encode())
    if source_hash != record["source_sha256"]:
        raise ValueError(f"Source changed for {record['definitions']}")
    psi = emit_psi(work / source_hash / "main.omg", source)
    if digest(psi.read_bytes()) != record["psi_sha256"] or psi.stat().st_size != record["psi_bytes"]:
        raise ValueError(f"Standalone Psi changed for {record['definitions']}")
    rows = json.loads(definitions.receive(receiver, "module", psi))
    if digest(saved_module(rows).encode()) != record["lean_sha256"]:
        raise ValueError(f"Changed standalone interpretation for {record['definitions']}")
    return rows


def relocate(rows, indices):
    """Change only the declaration numbers. A reference outside this module is an error."""
    mapping = dict(zip((r["index"] for r in rows), indices, strict=True))

    def term(node):
        tag, *args = node
        if tag == "const":
            key, levels = args
            return [tag, mapping[key], levels]
        if tag in ("apply", "lambda", "pi"):
            return [tag, *map(term, args)]
        return node

    return [{**r, "index": mapping[r["index"]], "type": term(r["type"]), "body": term(r["body"])}
            for r in rows]


def layout(modules):
    return [[path, data["definitions"]] for path, data in modules.items()]


def check_members(index, rows, modules, references):
    """Recover the original file boundaries and match every kernel term in each slice."""
    if index != layout(modules):
        raise ValueError("Changed module index")
    groups = {}
    for path, exported in index:
        group, rows = rows[:len(exported)], rows[len(exported):]
        original = references[path]
        if relocate(group, [r["index"] for r in original]) != original:
            raise ValueError(f"Changed kernel terms for {path}")
        groups[path] = group
    if rows:
        raise ValueError("Unindexed proofs")
    return groups


def check_archive(manifest, rows, modules, references):
    index = json.loads(manifest.read_bytes())
    groups = check_members(index, rows, modules, references)
    # Each control still has a valid Psi signature. Damage only the module assignment.
    for damaged, terms in [(index[::-1], rows), (index, rows[:-1]), (index, rows + rows[:1])]:
        try:
            check_members(damaged, terms, modules, references)
        except ValueError:
            continue
        raise ValueError("Accepted a changed index, omitted proof or extra proof")
    return groups


def check_targets(receiver, psi, modules, groups):
    sizes = {}
    for path, data in modules.items():
        for name in data["independent_targets"]:
            if definitions.EXAMPLES[name].path != path:
                raise ValueError(f"Changed independent target {name}")
            cert = psi.with_name(f"{name}.certificate")
            definitions.receive(receiver, name, "extract", psi, cert)
            definitions.receive(receiver, name, "controls", cert)
            reached = json.loads(definitions.receive(receiver, name, "terms", cert))
            if reached != target_rows(groups[path], data["definitions"], name):
                raise ValueError(f"Changed independent proof of {name}")
            sizes[name] = cert.stat().st_size
    expected = {name for name, example in definitions.EXAMPLES.items() if example.path in modules}
    if set(sizes) != expected:
        raise ValueError("Missing independent targets")
    return sizes


def check_lean(lean, directory, programs, removed, groups):
    """Match the batch directly with the original, unshortened source declarations."""
    lib = ROOT / "tools/correspondence"
    source = (lib / "Compare.lean").read_text() + (lib / "Inline.lean").read_text()
    pairs, rows = [], []
    for path, original in programs.items():
        source += render(original, True).removeprefix("import Init.Prelude")
        retained = [n for n in names(original) if n not in removed]
        for row, name in zip(groups[path], retained, strict=True):
            pairs.append((f"Saved.d{row['index']}", f"Transported.{name}"))
            rows.append(row)
    invocation = "\nrun_meta Compare.check [" + ", ".join(f"(`{a}, `{b})" for a, b in pairs) + "]"

    def run(file, unfold, wrap_root, status):
        deleted = ", ".join(f"`Transported.{n}" for n in unfold)
        expand = f" (Compare.expand [{deleted}])" if unfold else ""
        saved = saved_module(rows, wrap_root=wrap_root).removeprefix("import Init.Prelude")
        file.write_text(source + saved + invocation + expand + "\n")
        return verify.run([lean, "-j1", file], cwd=directory, expected=(status,))

    checked = run(directory / "Compare.lean", removed, False, 0)
    if not all(f"matched {a} with {b}" in checked.splitlines() for a, b in pairs):
        raise ValueError(checked)
    # Both controls still have the right statement. Body comparison must detect the changes.
    conjugation = "subtract_pair" in removed
    partial = [n for n in removed if n != "subtract_pair"] if conjugation else []
    rejected = run(directory / "Control.lean", partial, not removed, 1)
    failed = "different compiled proof body"
    if conjugation:
        failed += " for Transported.conjugate_difference"
    if failed not in rejected:
        raise ValueError(rejected)


def batch(lean, receiver, directory, programs, modules, references, removed):
    blocks = []
    for path, data in modules.items():
        program = programs[path]
        if set(removed).intersection(names(program)):
            program = compact(program, keep=data["independent_targets"])
        if names(program) != data["definitions"]:
            raise ValueError(f"Changed interfaces for {path}")
        blocks.append(render(program, False).removeprefix(FOUNDATION))
    psi = emit_psi(directory / "main.omg", FOUNDATION + "".join(blocks))
    manifest = directory / "index.json"
    manifest.write_text(json.dumps(layout(modules), separators=(",", ":")) + "\n")
    rows = json.loads(definitions.receive(receiver, "module", psi))
    groups = check_archive(manifest, rows, modules, references)
    sizes = check_targets(receiver, psi, modules, groups)
    check_lean(lean, directory, programs, removed, groups)
    return {"declarations": len(rows), "inlined": removed,
            "standalone_psi_bytes": sum(r["psi_bytes"] for r in modules.values()),
            "psi_bytes": psi.stat().st_size, "psi_sha256": digest(psi.read_bytes()),
            "index_bytes": manifest.stat().st_size, "index_sha256": digest(manifest.read_bytes()),
            "total_bytes": psi.stat().st_size + manifest.stat().st_size,
            "extracted_certificate_bytes": sizes}


def measure(work, endpoint):
    lean, pin, receiver = tools()
    modules, changes, root = inputs(pin, endpoint)
    includes_fields = "quadratic" in extensions_through(endpoint)
    programs, references = {}, {}
    for path, data in modules.items():
        source = (ROOT / path).read_text()
        programs[path] = parse_omega(source)
        references[path] = standalone(receiver, work, source, data)
    print(f"Rebuilt {len(programs)} standalone modules", flush=True)
    original = batch(lean, receiver, work / "original", programs, modules, references, [])
    print(f"Checked {original['declarations']} declarations without inlining", flush=True)
    removed = []
    for path, change in changes.items():
        program = programs[path]
        smaller = compact(program, keep=modules[path]["independent_targets"])
        deleted = [n for n in names(program) if n not in names(smaller)]
        if (deleted != change["removed"] or change["compact"]["independent_targets"]
                != modules[path]["independent_targets"]):
            raise ValueError(f"Changed inlining or receiver targets in {path}")
        removed.extend(deleted)
        modules[path] = change["compact"]
        references[path] = standalone(receiver, work, render(smaller, False), modules[path])

    if includes_fields:
        # Isolate the marginal saving of the conjugation lemma on this same endpoint.
        prior = batch(lean, receiver, work / "three", programs, modules, references, removed.copy())
        path, = report("quadratic")["quadratic"]
        smaller = compact(programs[path], keep=modules[path]["independent_targets"])
        deleted = [n for n in names(programs[path]) if n not in names(smaller)]
        record, (_, rows, _) = extract(lean, receiver, work, ROOT / path, source=render(smaller, False))
        if (deleted != ["subtract_pair"] or names(smaller) != ["keep", "conjugate_difference"]
                or record["independent_targets"] != modules[path]["independent_targets"]
                or record["psi_bytes"] >= modules[path]["psi_bytes"]):
            raise ValueError("Changed conjugation inlining or no standalone saving")
        removed.extend(deleted)
        modules[path], references[path] = record, rows

    reduced = batch(lean, receiver, work / "compact", programs, modules, references, removed)
    result = {"omega": pin, "lean": verify.LEAN_COMMIT, "root": root,
              "modules": len(programs), "original": original, "compact": reduced}
    if includes_fields:
        if prior["total_bytes"] <= reduced["total_bytes"]:
            raise ValueError("Conjugation inlining did not reduce the batch")
        result["three_inlined"] = prior
        result["additional_inlining"] = {path: {"removed": deleted, "compact": record}}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    parser.set_defaults(endpoint="moments")
    mode.add_argument("--quadratic", action="store_const", dest="endpoint", const="quadratic",
                      help="include the stabilizer and field proofs")
    mode.add_argument("--projectors", action="store_const", dest="endpoint", const="projectors",
                      help="also include the commuting projectors")
    mode.add_argument("--covolume", action="store_const", dest="endpoint", const="covolume",
                      help="also include the local matrices and height recovery")
    parser.add_argument("--check", action="store_true", help="verify the recorded measurement")
    args = parser.parse_args()
    directory = evidence("batch-")
    result = measure(directory, args.endpoint)
    (directory / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    name = "batch" if args.endpoint == "moments" else f"{args.endpoint}-batch"
    if args.check and result != report(name):
        raise SystemExit("Changed batch measurement")
    print(f"{result['original']['standalone_psi_bytes']} standalone bytes, "
          f"{result['original']['total_bytes']} batched, {result['compact']['total_bytes']} with inlining.")
