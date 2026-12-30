# Mathematical definition regression probe

Prepare the [pinned debug compiler and Lean](../../mathematics/README.md#run-the-checks).
Build each candidate compiler first. From the Proofs root, run both
builds or one selected checkout.

```sh
lean --run tools/qualification/Definitions.lean
lean --run tools/qualification/Definitions.lean --checkout .omega --profile debug
lean --run tools/qualification/Definitions.lean --checkout ../Omega --profile release
```

The pinned compiler runs the [Omega generator](definitions/main.omg)
with `omega run`. It has only standard output authority and emits fourteen
NUL-terminated source files. The [Lean adapter](Definitions.lean)
checks normal termination and the [exact output](definitions/frames.sha256),
selects the candidate's foundation import and runs `omega --check give.omg`
in a fresh directory for each file. It checks the compiler diagnostics
and exits unsuccessfully if any selected probe fails. Use `--binary PATH`
with `--checkout` for a custom target directory. The adapter prints the
checkout's HEAD and assumes the binary matches that checkout.

```omega
use {omega}/language/core/proof/foundation.omg as proof;
public let give(P: |proof|::Strict<0>, Q: |proof|::Strict<0>, p: P): Q = p;
```

The pinned compiler uses the older `core/foundation.omg` import. The
`constant` pair uses the example above. The `generic` pair quantifies the
universe level. The `helper` pair uses a local identity definition to supply
the same proof. Select one pair by passing its name to `--case`.
All seven pairs must pass by default.

For the five implication pairs the positive control replaces only the result `Q` with `P`. The probe requires
success on the positive control and a type mismatch for `give` on the
negative control. A missing import or failed compiler invocation fails
qualification.

| First three implication pairs | Positive controls | Negative controls |
| --- | --- | --- |
| `c891eae498eab8d6ab3ee430391c3a6ff5e4a381` debug | accepted | refused with `TypeMismatch` |
| `880393fcec1771ca45caa7750ebfd85cbb1ed369` release | accepted | **incorrectly accepted** |
| `0e9bb2af197da720d89ae7c130a885059f7696a9` optimized release | accepted | refused with `TypeMismatch` |
| `923362846aae97bd7802e1f0f926b8bf9e5ad1ab` release | accepted | refused with `TypeMismatch` |

The [specification](https://github.com/CathedralOS/Omega/blob/880393fcec1771ca45caa7750ebfd85cbb1ed369/wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions)
requires a checked term definition. This probe concerns source acceptance.
It does not establish that the kernel accepted invalid evidence.

[Omega PR #30293](https://github.com/CathedralOS/Omega/pull/30293)
fixed the source checker for this fragment. The tested [submitted
revision](https://github.com/CathedralOS/Omega/commit/0e9bb2af197da720d89ae7c130a885059f7696a9)
landed as [`923362846aae97bd7802e1f0f926b8bf9e5ad1ab`](https://github.com/CathedralOS/Omega/commit/923362846aae97bd7802e1f0f926b8bf9e5ad1ab).
The published patch ID matches the submitted patch. The Omega generator
and Lean adapter also reproduced the six verdicts on the merged revision.
A future pin change needs fresh checks on the selected build.

## Static propositions

The `static` pair moves both propositions into the static parameter list.
A second definition calls the helper, inferring its level from the two
propositions. The `mixed` pair adds a carrier type at an independent level,
as in [the maximal minor proof](../../landmarks/riemann/inequality/ramification/minors/maximal.omg).
Both pairs test the body of `give` with `p : P` and `q : Q` in scope.

| Omega build | Static, valid | Static, wrong result | Mixed, valid | Mixed, wrong result |
| --- | --- | --- | --- | --- |
| `c891eae4` debug | accepted | type mismatch | accepted | type mismatch |
| `92336284` release | accepted | **incorrectly accepted** | **unsupported** | unsupported |

The latter build reports `unsupported construct: type named implication
static parameters` for both mixed cases. Rejecting the invalid example at
this step tells us nothing about checking its proof body. Run just these
probes against a candidate and its bundled library with

```sh
lean --run tools/qualification/Definitions.lean --checkout ../Omega --case static --case mixed
```

## Generic list matches

[Omega #30520](https://github.com/CathedralOS/Omega/issues/30520) tracks
a reduction of the [recursive Euler product](../../landmarks/riemann/reflection/factors/traversal/).
These two pairs share one generic list definition and one function
signature. Only the result of the `Cons` arm changes.

| Case | Valid arm | Invalid arm | Required refusal |
| --- | --- | --- | --- |
| `match` | `head` | `tail` | Argument type mismatch in `fold` |
| `recursion` | `fold::<u, I>(seed, tail)` | `fold::<u, I>(seed, xs)` | Recursive call must use a recursive field |

The pin passes both pairs. Release `880393fc` accepted both recursive
calls. Release `92336284` refused both at the parameter domain, before
checking the recursive argument. Both releases incorrectly refused the
nonrecursive `head` arm with a mismatch between `Type<u>` and `I`.
Changing an unsupported domain into an accepted declaration is only
progress if the invalid branch is rejected for the right reason.

```sh
lean --run tools/qualification/Definitions.lean --checkout .omega --profile debug --case match --case recursion
```

## Exercise the mathematical library

The [Omega mutation generator](mutations/) changes one proof step at a
time in 29 modules. Each of the 62 declarations, including private helpers,
has a [separate control](cases.tsv). The generator checks declaration
order, matches each step exactly once and confines the change to the
expected body. The candidate compiler must accept each original and
report a type mismatch in the named declaration for every mutation.
A parser error or missing library fails qualification.
The [unitary class argument](../../landmarks/riemann/inequality/ramification/frames/)
contributes nine controls. They test cancellation, factor order,
conjugate bounds and the placement of the adjoint.

Prepare the [pinned debug compiler and Lean](../../mathematics/README.md#run-the-checks).
Run from the Proofs root. The first command exercises just the generator.
Each of the other commands includes generation and checks a compiler.

```sh
lean --run tools/qualification/ProofTerms.lean --generate
lean --run tools/qualification/ProofTerms.lean .omega --binary .omega/target/debug/omega
lean --run tools/qualification/ProofTerms.lean ../Omega
```

The [Lean host](ProofTerms.lean) batches the input files for one
`omega run` invocation. It checks the generator's termination statuses
and the [digest](mutations/output.sha256) of the entire output before
launching any compiler probes. It adapts the foundation import for newer
checkouts and invokes each `--check` in a fresh directory with a 120-second
limit using GNU `timeout` (`gtimeout` on macOS). The default candidate
executable is `target/release/omega` in the selected checkout. The generator
always uses the Proofs pin. Inspect the printed evidence directory for
each input, output and termination record.

The previous 24-module batch covered 53 mutations on the Proofs pin and
the optimized build of `0e9bb2af`. To compare the extended batch, run
both compiler probes above. Each run checks 244,934 bytes of framed
sources and 12 invalid generator inputs before the compiler checks.
This covers the listed proof fragment. The [compiler pin](../../omega-revision)
stays unchanged. Use the [landmark checkers](../../landmarks/) for
the interpretations in Lean.

## Diagnosing a refusal

[Omega #30505](https://github.com/CathedralOS/Omega/issues/30505) records a
dependent argument mismatch on both the pin and the merged source-checker
fix. A call requires `P(x)` but receives `P(y)`. Both builds reject the
call and accept the corrected premise. The error reports internal arena
handles. Match the declaration and error kind in regression tests. The
handle numbers vary across builds.
