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
| Source of `6b5cecdffe413213d2f70f379d09a5d33e9941c8` with release optimizations disabled | accepted | refused with `TypeMismatch` |

The [specification](https://github.com/CathedralOS/Omega/blob/880393fcec1771ca45caa7750ebfd85cbb1ed369/wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions)
requires a checked term definition. This probe concerns source acceptance.
It does not establish that the kernel accepted invalid evidence.

[Omega PR #30293](https://github.com/CathedralOS/Omega/pull/30293) tracks
the source-checking defect. Re-run every pair on the built revision
before considering a pin change.

## Exercise the mathematical library

[proof_terms.py](proof_terms.py) checks ten complete Omega files. It requires
a separate negative control for every declaration, including private helpers. It adapts the bundled foundation import for the selected
checkout and changes one proof step in a fresh copy. A passing negative
control requires a type mismatch in the expected declaration. A parser error
or missing library fails qualification.

```sh
python -B tools/qualification/proof_terms.py .omega --binary .omega/target/debug/omega
python -B tools/qualification/proof_terms.py ../Omega
```

The Proofs pin and the PR candidate both accepted the ten originals and
refused all 21 mutations. The candidate build used the source subsequently
committed as `6b5cecdf`, with `CARGO_PROFILE_RELEASE_OPT_LEVEL=0` and
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=128` in a separate target directory.
This result covers the listed proof fragment. The compiler pin stays unchanged.
These are source checks. Use the landmark checkers for the interpretations in Lean.
