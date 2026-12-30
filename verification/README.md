# Proof library verification

[The registry](ports/) groups checks by mathematical subject. A registration
can specialize a theorem at one type, or check one of several claims from
the same Omega file. The [landmark arguments](../landmarks/) have their own
statement and dependency checks and do not enter these totals.

## Results at the pinned versions

Two runs covered 1,624 registrations in 188 Omega source files. The first
ran the entire 1,622-entry registry subsequently committed as `45fc726` and included cross-artifact
checks. The second covered the new local references for
[odd squares](../lean/OddSquare.lean) and
[divisibility of a remainder](../lean/CommonDivisor.lean). The original
inputs did not change. We indexed the first run after it finished, checking
each recorded mutation and diagnostic against the registry.

| Strongest check completed for a registration | Upstream reference | Local reference |
| --- | ---: | ---: |
| Lean and Omega source checks | 1,589 | 2 |
| Also executed a saved Psi caller | 3 | 0 |
| Also replayed the saved proof against a separate target | 30 | 0 |

The compiler refused 2,548 changed sources. The receiver rejected 56
cross-artifact substitutions. Among the 30 replays, four used no axioms,
16 matched integer-theory assumptions and ten checked word-decision
assumptions. See the [receiver](../receiver/src/main.rs) for the allowed
judgments. The separate transparent-definition receiver has its own
[controls](../receiver/README.md).

These results use Lean 4.36.0, [Mathlib](../mathlib-revision) at
`fc4f59e5` and [Omega](../omega-revision) at `c891eae4`. The counts measure
the scope of checking. They do not establish mathematical equivalence of
every hand-written reference and Omega statement.

## Reproduce

[Prepare the tools](../mathematics/README.md#run-the-checks), then run the
following from the repository root. Substitute the directory containing
the resulting `report.json` for `DIR`.

```sh
python -B verify.py --jobs 3
python -B -m verification.summary DIR
```

The current registry includes both local references, so a single complete
run now covers both groups. The [index](report.py) records the checked
sources, requested scope, executed artifacts and revisions. The
[summary](summary.py) verifies the file hashes, checks the saved logs
and rejects overlapping registrations. Combining focused runs cannot
substitute for actually trying the cross-artifact controls.
