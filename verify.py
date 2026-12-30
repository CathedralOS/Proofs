"""Verify the Lean declarations and their Omega ports against the pinned compilers and upstream libraries."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from threading import Lock

from verification.catalog import describe, matching_names
from verification.model import NegativeControl, Port
from verification.ports import PORTS
from verification.ports.fixed_width import INTEGER_WIDTHS, check_integer_statement, fixed_width_comparison_ports
from verification.ports.logic import check_boolean_statement
from verification.report import record_run


ROOT = Path(__file__).resolve().parent
COMPILER = ROOT / ".omega"
PROGRESS_LOCK = Lock()
LEAN_COMMIT = (ROOT / "lean-revision").read_text().strip()


def run(args, *, cwd=ROOT, env=None, expected=(0,)):
    result = subprocess.run(
        args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        encoding="utf-8", errors="replace",
    )
    if result.returncode not in expected:
        raise RuntimeError(
            f"{subprocess.list2cmdline([str(x) for x in args])} exited "
            f"{result.returncode} (expected {expected})\n{result.stdout}"
        )
    return result.stdout


def lean_toolchain():
    lean = shutil.which(os.environ.get("LEAN") or "lean")
    if not lean:
        raise RuntimeError("Install elan or set LEAN to the pinned lean executable.")
    lean = os.path.abspath(lean)
    version = run([lean, "--version"])
    if LEAN_COMMIT not in version:
        raise RuntimeError(f"Expected Lean commit {LEAN_COMMIT}. Got {version.strip()}")
    print(version.strip(), flush=True)
    return lean, version.strip()


def pinned_checkout(checkout, url, revision):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise RuntimeError(f"Expected a full Git commit hash for {checkout.name}.")
    if not checkout.exists():
        checkout.parent.mkdir(parents=True, exist_ok=True)
        run(["git", "init", checkout])
        run(["git", "remote", "add", "origin", url], cwd=checkout)
    root = Path(run(["git", "rev-parse", "--show-toplevel"], cwd=checkout).strip())
    if root.resolve() != checkout.resolve():
        raise RuntimeError(f"Expected a separate Git checkout at {checkout}.")
    if run(["git", "status", "--porcelain"], cwd=checkout).strip():
        raise RuntimeError(f"The checkout at {checkout} has local changes. Preserve them before verification.")
    current = run(["git", "rev-parse", "--verify", "--quiet", "HEAD"], cwd=checkout, expected=(0, 1))
    if current.strip() != revision:
        available = run(["git", "rev-parse", "--verify", "--quiet", revision + "^{commit}"],
                        cwd=checkout, expected=(0, 1))
        if available.strip() != revision:
            run(["git", "fetch", "--depth=1", "origin", revision], cwd=checkout)
        run(["git", "checkout", "--detach", revision], cwd=checkout)
    return revision


def prepare_mathlib(lean, modules):
    checkout = ROOT / ".out" / "upstream" / "mathlib4"
    revision = pinned_checkout(checkout, "https://github.com/leanprover-community/mathlib4.git",
                               (ROOT / "mathlib-revision").read_text().strip())
    if (checkout / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise RuntimeError("The mathlib checkout requires a different Lean toolchain.")
    tools = Path(run([lean, "--print-prefix"]).strip()) / "bin"
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    lake = tools / ("lake.exe" if os.name == "nt" else "lake")
    print(f"Preparing mathlib {revision}", flush=True)
    run([lake, "exe", "cache", "get", *sorted(modules)], cwd=checkout, env=env)
    return checkout, lake, env


def prepare_compiler(revision=None):
    if revision is None:
        revision = (ROOT / "omega-revision").read_text().strip()
    pinned_checkout(COMPILER, "https://github.com/CathedralOS/Omega.git", revision)
    print(f"Building Omega {revision}", flush=True)
    return build_executable("omega", "-p", "omega")


def build_executable(name, *options):
    build = run(["mbx", "build", *options, "--message-format=json"], cwd=COMPILER)
    for line in build.splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if (item.get("reason") == "compiler-artifact" and item["target"]["name"] == name
                    and item.get("executable")):
                return Path(item["executable"])
    raise RuntimeError(f"The build did not report the {name} executable.\n{build[-3000:]}")


def prepare_receiver():
    return build_executable(
        "omega-proof-receiver", "--locked", "--manifest-path", ROOT / "receiver" / "Cargo.toml",
        "--bin", "omega-proof-receiver",
    )


def source_tree_inputs(root):
    """Fingerprint the local files Omega can read, including unnamed sibling imports."""
    files = []
    pending = [root]
    while pending:
        entry = pending.pop()
        if entry.is_symlink():
            return None
        if entry.is_dir():
            files.append((entry.relative_to(root), entry.stat().st_ctime_ns, None))
            pending.extend(entry.iterdir())
        elif entry.is_file():
            files.append((entry.relative_to(root), entry.stat().st_ctime_ns, hashlib.sha256(entry.read_bytes()).digest()))
        else:
            return None
    return tuple(sorted(files))


def executable_identity(path):
    stat = path.stat()
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


class PositiveSourceChecks:
    def __init__(self, omega, library):
        self.omega = omega
        self.library = library
        self.library_inputs = source_tree_inputs(library)
        self.executable = executable_identity(omega)
        self.reports = {}
        self.invocations = 0
        self.reused = 0

    def check_compiler(self):
        if executable_identity(self.omega) != self.executable:
            raise RuntimeError(f"The Omega executable changed during verification: {self.omega}")

    def finish(self):
        self.check_compiler()
        if self.library_inputs != source_tree_inputs(self.library):
            raise RuntimeError(f"The Omega library changed during verification: {self.library}")
        print(f"Omega positive source checks: {self.invocations} executed, {self.reused} reused.")

    def check(self, omega, source, dependencies, env):
        self.check_compiler()
        args = ("mbx", "exec", str(omega), "--check", source.name)
        cwd = source.parent
        # An authored Build or a lock can admit dependencies outside the case and SDK.
        cacheable = (omega == self.omega and Path(env["OMEGA_LIBRARY_ROOT"]) == self.library
                     and self.library_inputs is not None
                     and all(not Path(dep).is_absolute() and ".." not in Path(dep).parts for dep in dependencies)
                     and not any((cwd / name).exists() for name in ("build.omg", "omega.lock")))
        local = source_tree_inputs(cwd) if cacheable else None
        key = (args, cwd, tuple(sorted(env.items())), dependencies, local)
        if local is not None and key in self.reports:
            self.reused += 1
            return self.reports[key]
        self.invocations += 1
        report = run(args, cwd=cwd, env=env)
        if local is not None:
            if source_tree_inputs(cwd) != local:
                raise RuntimeError(f"Inputs changed during Omega's positive check of {source}.")
            self.reports[key] = report
        return report


def report_progress(message):
    with PROGRESS_LOCK:
        print(message, flush=True)


def verify_port(port, lean, version, omega, out, mathlib=None, lean_reports=None, positive_checks=None, receiver=None, *, lean_lock=None):
    source = ROOT / port.omega_path
    wrapper = ROOT / port.lean_path
    if lean_reports is None:
        lean_reports = {}
    if port.mathlib_module and mathlib is None:
        raise RuntimeError(f"{port.name} requires the pinned mathlib checkout.")
    lean_environment = None
    if port.mathlib_module:
        checkout, lake, env = mathlib
        lean_environment = (checkout, lake, tuple(sorted(env.items())))
    with lean_lock if lean_lock is not None else nullcontext():
        key = (wrapper, wrapper.read_bytes(), lean, version, lean_environment)
        if key not in lean_reports:
            if port.mathlib_module:
                lean_report = run([lake, "env", lean, wrapper], cwd=checkout, env=env)
            else:
                lean_report = run([lean, wrapper])
            lean_reports[key] = lean_report
        lean_report = lean_reports[key]
    (out / "lean.log").write_text(f"{version}\n{lean_report}", encoding="utf-8")
    if port.lean_type:
        signature = f"{port.lean_declaration} : {port.lean_type}"
        if not any(line.removeprefix("@") == signature for line in lean_report.splitlines()):
            raise RuntimeError(f"Unexpected Lean type for {port.name}. Expected {signature}")
    text = source.read_text(encoding="utf-8")
    controls = port.controls
    if port.compiled_boolean_form:
        controls = check_boolean_statement(port, lean_report, text)
    elif port.compiled_integer_form:
        controls = check_integer_statement(port, lean_report, text)
    else:
        dependencies = ("depends on axioms: [" + ", ".join(port.axiom_dependencies) + "]"
                        if port.axiom_dependencies else "does not depend on any axioms")
        if f"'{port.lean_declaration}' {dependencies}" not in lean_report.splitlines():
            raise RuntimeError(f"Unexpected Lean axiom report for {port.name}:\n{lean_report}")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source" / "library"))

    def compiler(*args, expected=(0,)):
        return run(["mbx", "exec", str(omega), *args], cwd=source.parent, env=env, expected=expected)

    if positive_checks is None:
        report = compiler("--check", source.name)
    else:
        report = positive_checks.check(omega, source, port.source_dependencies, env)
        if source.read_text(encoding="utf-8") != text:
            raise RuntimeError(f"Source changed during verification of {port.name}: {source}")
    (out / "omega-check.log").write_text(report, encoding="utf-8")
    for index, control in enumerate(controls, 1):
        if text.count(control.original) != 1:
            raise RuntimeError(f"Expected one occurrence of {control.original!r} in {source}.")
        negative = out / f"negative-{index}"
        negative.mkdir()
        for dependency in port.source_dependencies:
            shutil.copyfile(source.parent / dependency, negative / dependency)
        twin = negative / source.name
        twin.write_text(text.replace(control.original, control.replacement), encoding="utf-8")
        refusal = compiler("--check", str(twin), expected=(1, 2))
        (negative / "omega-refusal.log").write_text(refusal, encoding="utf-8")
        if not all(fragment in refusal for fragment in control.refusal):
            raise RuntimeError(f"Unexpected negative-control diagnostic for {twin}.\n{refusal}")
    execution_path = port.execution_path
    if execution_path is None:
        report_progress(f"{port.name} passed Lean and Omega source checks and its negative controls. "
              f"Evidence: {out}")
        return
    artifact = out / "theorem.psi"
    compiler("--emit-psi", str(artifact), str(execution_path.relative_to(port.omega_path.parent)))
    execution = compiler("run", str(artifact))
    (out / "omega-run.log").write_text(execution, encoding="utf-8")
    if "Psi exit 0" not in execution.splitlines():
        raise RuntimeError(f"The saved caller did not exit successfully:\n{execution}")
    if not port.replay:
        report_progress(f"{port.name} passed Lean, Omega and its negative controls. Its saved caller returned Psi exit 0. "
              f"Evidence: {out}")
        return
    if receiver is None:
        receiver = prepare_receiver()
    replay = run(["mbx", "exec", receiver, port.name, artifact], cwd=COMPILER, env=env)
    (out / "omega-replay.log").write_text(replay, encoding="utf-8")
    report_progress(f"{port.name} passed Lean verification, Psi execution, saved-proof replay, "
          f"and its negative controls. Evidence: {out}")


def source_batches(ports, jobs):
    if jobs < 1:
        raise ValueError("jobs must be positive")
    if jobs == 1 or not ports:
        return [ports]
    groups = {}
    for port in ports:
        key = port.omega_path
        groups.setdefault(key, []).append(port)
    batches = [[] for _ in range(min(jobs, len(groups)))]
    for group in sorted(groups.values(), key=len, reverse=True):
        min(batches, key=len).extend(group)
    return batches


def select_ports(names):
    if names is None:
        return PORTS
    requested = set(names)
    if not requested:
        raise ValueError("Select at least one port")
    missing = requested.difference(port.name for port in PORTS)
    if missing:
        raise ValueError("Unknown port: " + ", ".join(sorted(missing)))
    return tuple(port for port in PORTS if port.name in requested)


def verify(omega_revision=None, jobs=1, names=None):
    selected = select_ports(names)
    if names is not None:
        print(f"Focused run of {len(selected)} ports. Full-corpus artifact substitutions are omitted.", flush=True)
    lean, version = lean_toolchain()
    omega = prepare_compiler(omega_revision)
    receiver = prepare_receiver() if any(p.replay for p in selected) else None
    receiver_identity = executable_identity(receiver) if receiver else None
    modules = {port.mathlib_module for port in selected if port.mathlib_module}
    mathlib = prepare_mathlib(lean, modules) if modules else None
    output_base = ROOT / ".out"
    output_base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="verification-", dir=output_base))
    batches = source_batches(selected, jobs)
    # One lock per wrapper lets independent Lean modules compile concurrently.
    upstream = {name: ({}, Lock()) for name in {port.lean_file for port in selected}}
    checks = [PositiveSourceChecks(omega, COMPILER / "source" / "library") for _ in batches]

    def check_batch(ports, positive_checks):
        for port in ports:
            directory = out / port.name
            directory.mkdir()
            reports, lock = upstream[port.lean_file]
            verify_port(port, lean, version, omega, directory, mathlib, reports, positive_checks, receiver,
                        lean_lock=lock)

    if len(batches) == 1:
        check_batch(batches[0], checks[0])
    else:
        with ThreadPoolExecutor(max_workers=len(batches)) as workers:
            list(workers.map(check_batch, batches, checks))

    if names is None:
        verify_artifact_substitutions(out, receiver)
    if receiver and executable_identity(receiver) != receiver_identity:
        raise RuntimeError(f"The proof receiver changed during verification: {receiver}")
    for cache in checks:
        cache.finish()
    record_run(ROOT, out, selected, version,
               omega_revision or (ROOT / "omega-revision").read_text().strip(),
               (ROOT / "mathlib-revision").read_text().strip() if mathlib else None,
               full=names is None)
    report_progress(f"Verified {len(selected)} ports. Evidence index: {out / 'report.json'}")


def verify_artifact_substitutions(out, receiver=None):
    if receiver is None:
        receiver = prepare_receiver()

    def refuse(requested, supplied, log):
        report = run(
            ["mbx", "exec", receiver, requested, out / supplied / "theorem.psi"],
            cwd=COMPILER, expected=(1,),
        )
        log.write_text(report, encoding="utf-8")
        if "unexpected theorem contract" not in report:
            raise RuntimeError(f"Receiver did not reject {supplied} as {requested}:\n{report}")

    refuse("Eq.trans.Bool", "Bool.and_assoc", out / "cross-theorem-refusal.log")
    for index, width in enumerate(INTEGER_WIDTHS):
        other_width = INTEGER_WIDTHS[(index + 1) % len(INTEGER_WIDTHS)]
        for prefix, other_prefix in (("UInt", "Int"), ("Int", "UInt")):
            for theorem, other_relation in (("lt_trans", "le_trans"), ("le_trans", "lt_trans")):
                port = f"{prefix}{width}.{theorem}"
                for kind, supplied in (
                    ("width", f"{prefix}{other_width}.{theorem}"),
                    ("sign", f"{other_prefix}{width}.{theorem}"),
                    ("relation", f"{prefix}{width}.{other_relation}"),
                ):
                    refuse(port, supplied, out / port / f"cross-{kind}-refusal.log")
    for expected, supplied, label in (
        ("UInt8.left_le_or", "UInt8.and_le_left", "bound-operation"),
        ("UInt64.and_le_left", "UInt8.and_le_left", "bound-width"),
        ("UInt8.and_comm", "UInt8.and_le_left", "bound-relation"),
        ("Int8.or_comm", "Int8.and_comm", "operation"),
        ("UInt8.and_comm", "Int8.and_comm", "signedness"),
        ("Int16.and_comm", "Int8.and_comm", "width"),
        ("Int8.xor_self", "UInt16.xor_self", "carrier"),
    ):
        refuse(expected, supplied, out / supplied / f"word-{label}-refusal.log")
    print("Receiver refused the cross-theorem, cross-width, cross-sign and cross-relation substitutions.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega-revision", metavar="COMMIT",
                        help="Check this full Omega commit hash instead of the repository pin")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--list", action="store_true", help="List registered port names without running either compiler")
    selection.add_argument("--find", metavar="TEXT", help="Find names by theorem, subject, file or module")
    selection.add_argument("--show", metavar="NAME", help="Show the sources and checks for one registration")
    selection.add_argument("--port", action="append", help="Check one exact port name. Repeat to combine ports.")
    parser.add_argument("--jobs", type=int, default=1, help="Number of proof batches to check concurrently")
    args = parser.parse_args()
    if args.list or args.find is not None:
        if args.find is not None and not args.find.strip():
            parser.error("Enter part of a name or path, or use --list")
        matches = matching_names(PORTS, args.find)
        if not matches:
            parser.error(f"No registration matches {args.find!r}")
        print(*matches, sep="\n")
        sys.exit(0)
    if args.show is not None:
        try:
            selected, = select_ports([args.show])
        except ValueError as error:
            parser.error(f"{error}. Use --find TEXT to search.")
        print(describe(selected))
        sys.exit(0)
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        verify(args.omega_revision, args.jobs, args.port)
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(str(error))
