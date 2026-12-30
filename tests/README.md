# Checking changes

Run these commands from the repository root. Each suite uses its own
Python process so that the imports of one checker cannot affect another.

```sh
set -e
for suite in tests tools/dependencies tools/correspondence landmarks/riemann landmarks/poincare
do
  python -B -m unittest discover -s "$suite"
done
```

| Changed area | Focused check |
| --- | --- |
| [Proof registry](../verification/) and verifier | `python -B -m unittest discover -s tests` |
| [Lean dependencies](../tools/dependencies/) | `python -B -m unittest discover -s tools/dependencies` |
| [Translation](../tools/correspondence/) | `python -B -m unittest discover -s tools/correspondence` |
| [Riemann reports](../landmarks/riemann/) | `python -B -m unittest discover -s landmarks/riemann` |
| [Poincaré reports](../landmarks/poincare/) | `python -B -m unittest discover -s landmarks/poincare` |

[Prepare the tools](../mathematics/README.md#run-the-checks) for the Lean
and translation suites. The report tests check recorded paths, hashes and
declarations. To **rebuild the proofs**, follow the relevant guide above.
Use `python -B verify_soundness.py --help` for the separate kernel checks.
