"""Measure fresh, single-worker Lean builds of separate five-endpoint routes on Linux."""
import argparse
import contextlib
import hashlib
import json
import os
import platform
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from comparison import PIN, ROOT, verify
from joint import ROUTES, reports
from shared import CANDIDATES, source


def sample(lean, checkout, env, directory, name):
    text = source([name])
    path = directory / "Measured.lean"
    artifact = directory / "Measured.olean"
    path.write_bytes(text)
    command = [lean, "-j1", "-R", directory, "-o", artifact, path]
    with (directory / "compiler.log").open("w+") as log:
        start = time.monotonic()
        with subprocess.Popen(command, cwd=checkout, env=env, stdin=subprocess.DEVNULL,
                              stdout=log, stderr=subprocess.STDOUT) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - start
        log.seek(0)
        output = log.read()
        if child.returncode != 0 or reports([name])[0] not in output.splitlines():
            raise RuntimeError(output)
    return {
        "route": name, "source_sha256": hashlib.sha256(text).hexdigest(),
        "source_bytes": len(text), "module_bytes": artifact.stat().st_size,
        "wall_seconds": round(elapsed, 3), "user_seconds": round(usage.ru_utime, 3),
        "system_seconds": round(usage.ru_stime, 3), "peak_rss_kib": usage.ru_maxrss,
    }


def measure(routes, rounds):
    if sys.platform != "linux":
        raise RuntimeError("Expected Linux wait4 memory units")
    with contextlib.redirect_stdout(sys.stderr):
        lean, _ = verify.lean_toolchain()
    checkout = ROOT / ".out/upstream/mathlib4"
    pin = (ROOT / "mathlib-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=checkout).strip() != pin:
        raise RuntimeError("Expected the pinned Mathlib checkout")
    tools = Path(verify.run([lean, "--print-prefix"]).strip()) / "bin"
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    env["LEAN_PATH"] = verify.run([tools / "lake", "env", "printenv", "LEAN_PATH"],
                                  cwd=checkout, env=env).strip()
    samples = []
    for index in range(rounds):
        for route in routes if index % 2 == 0 else reversed(routes):
            with tempfile.TemporaryDirectory(dir=ROOT / ".out") as directory:
                row = sample(lean, checkout, env, Path(directory), route)
            samples.append(row)
            print(json.dumps(row), file=sys.stderr, flush=True)
    return {
        "grh_commit": PIN, "lean_commit": verify.LEAN_COMMIT, "mathlib_commit": pin,
        "platform": f"Linux {platform.machine()}", "lean_workers": 1, "samples": samples,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--route", choices=[*ROUTES, *CANDIDATES], action="append")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    print(json.dumps(measure(args.route or list(ROUTES), args.rounds), indent=2))
