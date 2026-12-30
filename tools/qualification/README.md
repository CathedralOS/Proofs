# Mathematical definition regression probe

From the Proofs root, run both builds or one selected checkout.

```sh
python -B tools/qualification/mathematical_definition.py
python -B tools/qualification/mathematical_definition.py --checkout .omega --profile debug
python -B tools/qualification/mathematical_definition.py --checkout ../Omega --profile release
```

Build the compiler for each checkout first. The script uses its bundled
library, prints the checkout's HEAD and runs `omega --check give.omg` in
fresh directories. Use `--binary PATH` with `--checkout` for a custom target directory.
It assumes the binaries match the checkouts.

```omega
use {omega}/language/core/proof/foundation.omg as proof;
public let give(P: |proof|::Strict<0>, Q: |proof|::Strict<0>, p: P): Q = p;
```

The pinned compiler uses the older `core/foundation.omg` import. The
`constant` pair uses the example above. The `generic` pair quantifies the
universe level. The `helper` pair uses a local identity definition to supply
the same proof. Run a single pair with `--case constant`, `--case generic` or
`--case helper`. All three must pass for the default probe to succeed.

The positive control replaces only the result `Q` with `P`. The probe requires
success on the positive control and a type mismatch for `give` on the
negative control. A missing import or failed compiler invocation fails
qualification.

| Omega checkout tested | All three positive controls | All three negative controls |
| --- | --- | --- |
| `c891eae498eab8d6ab3ee430391c3a6ff5e4a381` debug | accepted | refused with `TypeMismatch` |
| `880393fcec1771ca45caa7750ebfd85cbb1ed369` release | accepted | **incorrectly accepted** |
| `0e9bb2af197da720d89ae7c130a885059f7696a9` optimized release | accepted | refused with `TypeMismatch` |

The [specification](https://github.com/CathedralOS/Omega/blob/880393fcec1771ca45caa7750ebfd85cbb1ed369/wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions)
requires a checked term definition. This probe concerns source acceptance.
It does not establish that the kernel accepted invalid evidence.

[Omega PR #30293](https://github.com/CathedralOS/Omega/pull/30293)
fixed the source checker for this fragment. The tested [submitted
revision](https://github.com/CathedralOS/Omega/commit/0e9bb2af197da720d89ae7c130a885059f7696a9)
landed as [`923362846aae97bd7802e1f0f926b8bf9e5ad1ab`](https://github.com/CathedralOS/Omega/commit/923362846aae97bd7802e1f0f926b8bf9e5ad1ab).
The published patch ID matches the tested patch. We tested the submitted
revision. A future pin change needs fresh checks on the selected build.

## Exercise the mathematical library

The [Omega mutation generator](mutations/) changes one proof step at a
time in 24 modules. Each of the 53 declarations, including private helpers,
has a [separate control](cases.tsv). The generator checks declaration
order, matches each step exactly once and confines the change to the
expected body. The candidate compiler must accept each original and
report a type mismatch in the named declaration for every mutation.
A parser error or missing library fails qualification.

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

The Proofs pin and the optimized build of `0e9bb2af` both accepted the 24
originals and refused all 53 mutations. This result covers the listed
proof fragment. The [compiler pin](../../omega-revision) stays unchanged.
Use the [landmark checkers](../../landmarks/) for the interpretations in Lean.
