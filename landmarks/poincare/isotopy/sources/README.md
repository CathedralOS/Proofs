# Extracting a compact sphere isotopy

[main.omg](main.omg) reads five public `DifferentialGeometry` imports
from six full modules in the [dependency list](../modules.txt), followed
by the complete text of three files under `DifferentialGeometry`.

| File | Original lines | Included lines |
| --- | ---: | --- |
| `Analysis/Calculus/Cutoff/Compact.lean` | 342 | 1–4, 6–50, 340 |
| `Topology/Manifold/RelativeCollarIsotopy.lean` | 516 | 14–20, 57–187, 386 |
| `Topology/Diffeomorph/SphereGerm.lean` | 254 | 11–16, 48–114, 229–254 |

The program adjusts four import paths for the local build, supplies six
imports for the new Lean module and copies the selected lines verbatim.
The earlier [derivative replay](../../reparametrize/sources/) already
provides the normal-derivative and convexity lemmas.
No duplicate declarations are needed.

`LocalFlowExtension` uses `exists_bump_compact`. The extraction keeps
that entire proof and drops the import used only by later cutoff
bounds. Consequently this replay makes no claim about the separate
`IteratedDerivative/ResolventBounds.lean` build. A trial build on
Lean 4.36 reported a type mismatch at its line 35.

The [caller](../#replay) puts the imports back in their original places.
The input and output digests cover all six full modules as well as the three
original files or their assembled replacement. The input is 112,563
bytes. The output is 71,827 bytes, including the 13,241-byte
`GermIsotopy.lean`.

The replay runs four refusal cases in the same build. A non-import,
a partial line, an oversized line and a shortened header list must
all return guest status 65. The digest checks catch source changes
that preserve the row counts.
