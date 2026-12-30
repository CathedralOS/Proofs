# Working in Proofs

Start at [README.md](README.md) for current results. Use
`python -B verify.py --find TEXT` and `python -B verify.py --show NAME`
to locate shared theorems. The [landmark guide](landmarks/README.md)
maps the research projects, statement checks and remaining obligations.

- Keep a proof with its subject. Keep a tool with the operation it performs.
  A new folder should explain where to start, how to run its checks and
  which assumptions remain.
- Prefer Omega for scripts. For a program using the bundled system library,
  run its explicit `build.omg` with `omega run`. See the [second moment extractor](landmarks/riemann/inequality/spread/sources/).
  Use Lean for Lean-specific checks. When replacing a script, compare its output
  and refusal cases before deleting the old implementation.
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

Run the relevant tests in [tests/](tests/) and the proof's own checker.
When a changed proof invalidates a report, inspect its dependencies,
negative controls and axioms before replacing the recorded evidence.
