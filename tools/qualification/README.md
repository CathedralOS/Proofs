# Mathematical definition regression probe

From the Proofs root, run both builds or one selected checkout.

```sh
python -B tools/qualification/mathematical_definition.py
python -B tools/qualification/mathematical_definition.py --checkout .omega --profile debug
python -B tools/qualification/mathematical_definition.py --checkout ../Omega --profile release
```

Build the compiler for each checkout first. The script uses its bundled
library, prints the checkout's HEAD and runs `omega --check give.omg` in
fresh directories. It assumes the binaries match the checkouts.

```omega
use {omega}/language/core/proof/foundation.omg as proof;
public let give(P: |proof|::Strict<0>, Q: |proof|::Strict<0>, p: P): Q = p;
```

The pinned compiler uses the older `core/foundation.omg` import. The
positive control replaces only the result `Q` with `P`. The probe requires
success on the positive control and a type mismatch for `give` on the
negative control. A missing import or failed compiler invocation fails
qualification.

| Omega checkout tested | Positive | Negative |
| --- | --- | --- |
| `c891eae498eab8d6ab3ee430391c3a6ff5e4a381` debug | accepted | refused with `TypeMismatch` |
| `880393fcec1771ca45caa7750ebfd85cbb1ed369` release | accepted | **incorrectly accepted** |

The [specification](https://github.com/CathedralOS/Omega/blob/880393fcec1771ca45caa7750ebfd85cbb1ed369/wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions)
requires a checked term definition. This probe concerns source acceptance.
It does not establish that the kernel accepted invalid evidence.
