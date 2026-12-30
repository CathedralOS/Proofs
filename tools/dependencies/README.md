# Compiled Lean dependencies

When a proof moves into a helper, the endpoint may shrink while its total
cost grows. This tool measures both from compiled Lean terms. It also checks
the axioms reachable from each named declaration.

Run from the Proofs root with the pinned Lean on `PATH` or set `LEAN`.
The Cantor comparison uses the pinned Omega build and Mathlib cache described
in [proof correspondence](../correspondence/README.md).

```sh
python -B tools/dependencies/cantor.py
python -B -m unittest discover -s tools/dependencies
```

## Cantor comparison

The comparison runs the [transported Cantor challenge](../correspondence/landmarks.py)
and checks Mathlib's theorem at the same non-surjectivity statement. It compiles
the resulting Lean module, then measures both named roots. Results on Lean
`611c117b` with Mathlib `fc4f59e5` follow.

| Root | Endpoint body nodes | Same-module declarations | Full declarations | Full type nodes | Full body nodes | Axioms |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `OmegaProofs.Cantor.transportedCantor` | 15 | 7 | 31 | 397 | 606 | none |
| `Function.cantor_surjective` | 98 | 2 | 30 | 428 | 524 | none |

The transported proof has a smaller endpoint and a **larger** full closure
(1,003 versus 952 nodes). Its cost includes the generated Lean helpers and
the independent reduction to non-surjectivity. Both closures together reach
41 distinct declarations. For comparison, running the separate hand-written
`lean/Cantor.lean` command below gives 28 declarations and 900 nodes
(335 type and 565 body) for `OmegaProofs.Cantor.cantor`, also axiom-free.
The hand-written proof does not measure the translated Omega term.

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
