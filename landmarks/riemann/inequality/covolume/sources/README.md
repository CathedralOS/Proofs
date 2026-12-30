# Extracting determinant and embedding proofs in Omega

[main.omg](main.omg) selects whole lines from five Git blobs at the
[reference revision](../../../baseline.py). The blobs are concatenated
in this order. Line numbers restart at each file.

| Source | Lines | File length |
| --- | --- | ---: |
| GaussianIntegral | 33–37, 56–94 | 236 |
| MinorProducts | 238–257 | 471 |
| HermitianMatrices | 31–69 | 396 |
| GramDeterminant | 26–50, 95–111, 125–139 | 139 |
| GaloisCovers | 55–99 | 835 |

The program adds imports, closes sections and adapts one simplification
on line 109 of GramDeterminant to the pinned Mathlib. All other selected
lines retain their original bytes. Only standard input, standard output
and process exit are enabled. An invalid byte (NUL or CR) or wrong total
line count exits with code 65. Always check the exit code and digest
before using the output. The scanner alone cannot authenticate the inputs.

## Run

From the Proofs root in Bash with the [tools and reference](../#reproduce)
prepared

```bash
set -e
work=$(mktemp -d)
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
src=landmarks/riemann/inequality/covolume/sources
revision=72fead102f663d5c7a407964a13dc0cf9d977207
prefix="$revision:grh/src/Lib/General"
git -C .out/upstream/grh-lean show "$prefix/Analysis/GaussianIntegral.lean" \
  "$prefix/LinearAlgebra/MinorProducts.lean" "$prefix/LinearAlgebra/HermitianMatrices.lean" \
  "$prefix/LinearAlgebra/GramDeterminant.lean" "$prefix/Geometry/GaloisCovers.lean" > "$work/input"
(cd "$src" && "$omega" run build.omg < "$work/input" > "$work/Pairing.lean")
echo "$(cat "$src/output.sha256")  $work/Pairing.lean" | sha256sum -c -
```

The [shared launcher](../../check.py) checks this 12,322-byte output. The
[covolume replay](../../../criterion/covolume.py) appends the local proof
files, then checks the complete 28,030-byte `HeightBase.lean` against the
[recorded digest](../../../criterion/reports/covolume.json).
