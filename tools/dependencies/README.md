# Compiled Lean dependencies

A proof can move work into helpers and shrink its last line. To see the
cost of the whole argument, [Closure.lean](Closure.lean) follows compiled
Lean declarations through all their imports.

## Cantor comparison

From the Proofs root with the [pinned tools and Mathlib cache](../correspondence/),
replay both Omega certificates and check the saved proof costs in one run.

```sh
lean --run tools/correspondence/Roundtrip.lean --check
```

Lean checks non-surjectivity from each recovered proof, using the same
[challenge](../correspondence/examples/ReceiveCantor.lean). The driver
then compares both theorem statements and checks the following full
dependency counts against the recorded reports. The measurements use
Lean `611c117b` and Mathlib `fc4f59e5`.

| Proof | Declarations | Type nodes | Body nodes | Total | Axioms |
| --- | ---: | ---: | ---: | ---: | --- |
| [Native Omega → Lean](cantor/native.json) | 30 | 386 | 595 | 981 | none |
| [Lean → Omega → Lean](cantor/translated.json) | 29 | 377 | 579 | 956 | none |
| Mathlib `Function.cantor_surjective` | 30 | 428 | 524 | 952 | none |

Each recovered argument shares 20 declarations with Mathlib's proof.
Both include the reduction from a missing row to non-surjectivity. The
translated proof costs four more nodes than Mathlib, the native one 29
more. These numbers measure the resulting Lean terms. The Omega proof
artifacts have [separate sizes and digests](../correspondence/examples/cantor.json).

## Measure one theorem

For a compiled module in `DIR`, with dependencies on `LEAN_PATH`, run

```sh
lean --run tools/dependencies/Closure.lean DIR MODULE --summary THEOREM
```

This returns one JSON object containing the number of distinct reachable
declarations, nodes in their types and bodies, the total and the axiom names.
The walker follows imports, opaque bodies and structural dependencies. It
rejects a missing root, a non-theorem root and any path to `sorryAx`.
Other axioms are reported for the caller to check. These are counts of
Lean expressions, independent of source formatting. For a full-sized
example, see the [class number and conditional Riemann measurements](../../landmarks/riemann/inequality/ramification/grid/#full-dependency-counts).

## Recheck the dependency graph

Use `--replay` for a theorem in a trusted compiled checkout. This
rebuilds the measured graph in an empty Lean kernel environment at
trust level zero. The walker rejects holes, unsafe or partial dependencies
and all axioms except `propext`, `Classical.choice` and `Quot.sound`.
For those three it checks the types and universe parameters against
the toolchain's own `Init`, loaded without project search paths.

[Lean's replay implementation](https://github.com/leanprover/lean4/blob/611c117b/src/Lean/Replay.lean)
regenerates constructors and recursors and checks them against the
originals. The walker verifies the presence, kind, universes and type of
every declaration afterwards. Success prints the same JSON as
`--summary`. The duration of the kernel replay call alone goes to
standard error. This uses the pinned Lean kernel and its module loader.
It does not independently validate the intended statement, the source
of a compiled module or the semantics of translated Omega terms.

From the Proofs root, compile the walker and run
[the checks](ReplayChecks.lean) in a fresh directory. They include
a type-only assumption, an opaque dependency, an unfinished proof,
a non-theorem and a missing declaration. Paired controls exercise a
shared forbidden axiom and one present on only one side, in both orders.

```bash
set -eu
build=$(mktemp -d "$PWD/.out/recheck.XXXXXXXX")
src=tools/dependencies
lean -j1 -DwarningAsError=true -c "$build/Closure.c" "$src/Closure.lean"
leanc -O3 -o "$build/closure" "$build/Closure.c"
lean -j1 -DwarningAsError=true --run "$src/ReplayChecks.lean" "$build"
"$build/closure" "$build" Example --replay Example.clean
```

For a different theorem run `"$build/closure" DIR MODULE --replay THEOREM`
with its compiled imports on `LEAN_PATH`.

## Check a list of proof dependencies

Use `--audit THEOREM NAMESPACE LIST` to check a local inventory
against every imported module. Supply one fully qualified name per
line in ascending order, including the final newline. An empty list
is an empty file. For example, after building the walker and running
the [family replay](../../landmarks/poincare/families/#replay), use

```sh
"$build/closure" "$PWD/$families" FamilyEndpoints --audit \
  Poincare.Width.Minmax.target Transported "$families/target.txt"
```

The audit walks the compiled values breadth first, including opaque
proofs. For each reachable declaration under the namespace it records
a shortest path by number of references. The root itself is excluded
from the list. A missing or extra name, a duplicate or a different
order fails the check. No list of intermediate modules is required.

The JSON also contains the full graph summary and `other_dependencies`.
These are names under the same namespace that require a type or
structural edge to reach. For instance, [Example.typeOnly](Example.lean)
mentions the witness only in its statement, while `Example.viaOpaque`
reaches it through a proof value. Both traverse the same witness for
the full axiom audit.

A path establishes a syntactic reference. A namespace name alone gives
no evidence of a declaration's origin. For Omega declarations retain
the source, receipt and independent term comparison checks. Use
`--replay` separately for kernel verification.

## Compare two theorem statements

Run `lean --run tools/dependencies/Closure.lean DIR MODULE --compare FIRST SECOND`
with the imports on `LEAN_PATH` and the compiled module in `DIR`. The walker
requires two theorems whose types match by Lean expression equality after
renaming universe parameters in order. It performs no definitional reduction.
It rejects `sorryAx` and lists all other reachable axioms. The caller must
check the reported assumptions and run the underlying proof checks. For a
large example see the [Riemann threshold comparison](../../landmarks/riemann/inequality/threshold/#full-dependency-cost).

For kernel verification of a comparison, use
`"$build/closure" DIR MODULE --replay-pair FIRST SECOND` with the
native walker above. The JSON must match `--compare`. Both roots
are checked under the axiom restrictions of `--replay`.

The common declarations form a closed set, since each dependency of
a common declaration is reachable from both roots. Replay this set
in the empty kernel. Extend that checked environment separately with
the declarations exclusive to each root. Neither extension sees the
other's additions. An extension can be empty, for example if one
proof uses the other. The three times on standard error cover the
kernel calls alone. Add the shared time to each separate time when
estimating the work of checking a root on its own. For two independent
timings from empty environments, use `--replay` twice.

## Estimate what a rewrite can save

Use `--opportunities` with a compiled root and one or more reachable
theorems. For example, after the [record replay](../../landmarks/riemann/construction/record/#use-both-arguments)
use a walker built with Lean 4.35.

```sh
"$work/closure" "$work" Supply --opportunities New.eventually_exists_data \
  New.Parameters.exists_prime_pair_norm New.eq_of_add_mul_eq_of_sum_sq_eq
```

The walker measures the root once. For each candidate separately, it
follows every reference as usual except those in that theorem's proof
body. The theorem and its statement stay in the graph. An imported
lemma still used elsewhere stays too. The operation is a count on
an index of references. It never changes a Lean declaration.

* `body_nodes` counts the candidate's existing proof.
* `exclusive_declarations` counts declarations that became unreachable.
  `exclusive_nodes` counts their types and bodies.
* `upper_bound` adds the body and exclusive nodes. This is the most a
  change confined to this proof could save, even if its replacement
  cost nothing. A replacement can also increase the graph.

Do not add the estimates across candidates. One proof can call another,
and their exclusive dependencies can overlap. Prove the replacement,
then [measure the two complete graphs](#compare-two-theorem-statements)
at the same root statement. The index by itself checks neither proof
validity nor axiom dependencies.
See the [70-theorem scan](../../landmarks/riemann/construction/record/cost/)
for an example with measured savings from direct splitting.

## Inspect a different proof

```sh
d=tools/dependencies
python -B "$d/measure.py" "$d/Example.lean" Example.clean
python -B "$d/measure.py" "$d/Example.lean" Example.typeOnly Example.viaOpaque \
  --allow-axiom Example.witness --graph
python -B "$d/measure.py" lean/Cantor.lean OmegaProofs.Cantor.cantor \
  Function.cantor_surjective --mathlib
```

The input must be a trusted standalone Lean source. The tool compiles it
as `Measured.lean` under a fresh ignored `.out` directory. Roots may include
imported declarations and use ordinary dotted Lean names. Use `--mathlib`
for imports from the prepared Mathlib checkout. Standard output is JSON.
Compiler diagnostics go to standard error.

For a full Mathlib traversal the tool compiles [Closure.lean](Closure.lean)
with the pinned Lean and `leanc` in the temporary directory when available.
It discards the executable after the run. Local measurements and toolchains
without `leanc` run the same walker through `lean --run`. Neither mode
changes elaboration of the measured proof.

The default axiom allowance is empty. Pass `--allow-axiom NAME` once per
permitted declaration. The report lists all reached axioms and exits
nonzero on any refusal. It always refuses `sorryAx`. The tests intentionally
insert a hole into a disposable source to exercise this path.

In [Example.lean](Example.lean), the proof term of `Example.typeOnly`
is just `True.intro`. The target type refers to `Example.witness`.
The graph also follows that axiom through the body of the opaque constant
`Example.evidence` when checking `Example.viaOpaque`.

## Counting rules and limits

- [Closure.lean](Closure.lean) imports private module data and follows
  constant references in types and bodies, including opaque bodies,
  projections and recursor rules. It also follows structural edges linking
  inductive families and constructors. `--graph` includes those three edge
  sets per declaration.
- Each closure includes its root. `same_module` filters the full closure
  to the root's defining module. `union` counts shared declarations only
  once across all requested roots. Module boundaries affect the local figure.
- Node counts use Lean's `Expr.forEach` to visit distinct subexpressions
  within one type, value or recursor rule. Counts sum across components
  without inlining constants or sharing nodes between declarations. They
  exclude universe-level trees, source text and compiler runtime costs.
- The tool trusts the Lean installation, compiled dependencies and local
  build environment. These figures measure the stored Lean representation.
  They do not establish equivalence of statements, measure Omega certificates
  or independently replay the Lean kernel.

## Local measurements for large imports

For several proofs of one statement, use `--within` to read a fixed
set of standalone modules in one directory. Give the first module,
the namespace of interest, any additional modules, then the theorem
names after `--`. For example, after the [record replay](../../landmarks/riemann/construction/record/#compare-just-the-record-construction)

```sh
lean --run tools/dependencies/Closure.lean "$work" Existence \
  --within Transported Supply Direct Sphere Combined -- \
  New.eventually_exists_data Supply.records Direct.records Combined.records
```

All roots must have the same statement up to renaming universes.
The count follows types, values and structural edges inside these
files. A second traversal follows values alone to list reachable
declarations under the requested namespace. Duplicate declarations
are rejected. References to other files are outside the count. A
local comparison cannot certify the axiom set or the cost of imports.

[The reflection experiment](../../landmarks/riemann/reflection/comparison.md)
uses `compile_graph(..., local=True, required_reports=...)` on a standalone
module. This reads every declaration in the generated file while retaining
unresolved references to imported names. Use a traversal that stops at
those edges and label the result local. The ordinary full-closure traversal
rejects unresolved edges. Check full axiom dependencies separately with
Lean's `#print axioms`, as the experiment does.

For a chain of locally compiled modules, `local_modules(work, lean, names)`
reads the named files in one Lean process. It keeps each declaration's
module name and rejects duplicate declarations. Follow the combined graph
with `follow_local` for body references, or pass `full=True` to include
type and structural references within the same boundary.

## Prevent shadowed Lean modules

A flat replay adds its own directory to the front of `LEAN_PATH`. Check
the proposed module names against the prerequisite search path first.

```sh
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean GeneratorBudget ChartMass
```

[Fresh](Fresh.lean) uses Lean's root lookup. It rejects a repeated name,
a qualified name or path, and any root that an import can already resolve.
For example, `Allowance` would hide the [ratios module](../../landmarks/riemann/inequality/places/ratios/Allowance.lean)
when its evidence directory is on the path. That can introduce a cycle
during import. Separate replays can reuse names when their search paths
are disjoint.
