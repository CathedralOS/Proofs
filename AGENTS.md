# Working in Proofs

Start at [README.md](README.md) and [native/README.md](native/README.md) for current results.
Build and run the pure-Omega corpus checker and theorem finder:

```text
omega build --build-dir target/native-check native/check/build.omg
./target/native-check/native_check
./target/native-check/native_check --find TEXT
./target/native-check/native_check --show NAME
./target/native-check/native_check --ban-check
```

The [landmark guide](landmarks/README.md) maps historical Lean-spliced work, while
[native/](native/) holds the active Lean-free Omega formalizations tracking modern `Omega` `main`.

## Strict ban on Python and all other scripting languages

- **Python and all other scripting languages are strictly banned in this repository.**
  Do not add, keep, or invoke `.py`, `.sh`, `.bash`, `.js`, `.mjs`, `.cjs`, `.ts`,
  `.rb`, `.pl`, `.lua`, `.awk`, or `.ps1` scripts (whether tracked in Git or used as
  ad-hoc verification/test harnesses).
- **Write every script, checker, verifier, extractor, and repository tool in pure Omega (`.omg`).**
  Use bundled `{omega}` and `{system}` libraries with an explicit `build.omg`, built with
  `omega build` or run with `omega run`. See [native/check/](native/check/) and the
  [second moment extractor](landmarks/riemann/inequality/spread/sources/).
- **Enforcement:** `./target/native-check/native_check --ban-check` (and the default
  `native_check` run) walks the repository and fails closed if any Python or other
  scripting-language file is present.
- Use Lean (`.lean`) only for Lean-specific upstream reference files where needed.

## Proof and repository conventions

- Keep a proof with its subject. Keep a tool with the operation it performs.
  A new folder should explain where to start, how to run its checks and
  which assumptions remain.
- Use descriptive names for program variables, files and proof steps.
  Keep standard mathematical notation where it helps match a statement
  to its reference.
- Put small Lean references for the shared library in `lean/`. Keep a
  landmark's Lean arguments next to the corresponding Omega proof.
  Read upstream sources at their recorded revisions. Keep checkouts and
  generated modules in the ignored work directories.
- Distinguish source checks, translation, execution and saved proof replay.
  Describe the exact conditional theorem that was checked. When golfing a
  proof, keep its assumptions fixed and count imported work separately.
- Never weaken the checker. Every unproved mathematical obligation must be an
  explicit, machine-checked hypothesis or `boundary let` recorded in
  [native/ledger.json](native/ledger.json) with positive checks and negative
  (refusal) controls in [native/corpus.json](native/corpus.json).

Run `./target/native-check/native_check` (and any proof-specific Omega checker)
before committing. When a changed proof invalidates a report, inspect its
dependencies, negative controls and axioms before replacing the recorded evidence.
