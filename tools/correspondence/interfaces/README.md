# Extract Omega proof interfaces

The [Euler product](../../../landmarks/riemann/reflection/factors/product.omg),
[insertion proof](../../../landmarks/riemann/reflection/factors/induction/insert.omg),
[height bound](../../../landmarks/riemann/inequality/covolume/height.omg),
[conjugate gap](../../../landmarks/riemann/inequality/ramification/stabilizer/gap.omg),
[image recovery](../../../landmarks/riemann/inequality/ramification/images/cancel.omg),
[exponent pooling](../../../landmarks/riemann/inequality/ramification/prices/charge.omg),
[row elimination](../../../landmarks/riemann/inequality/ramification/colength/eliminate.omg),
[nonvanishing of secants](../../../landmarks/poincare/secants/mean.omg),
[Gram comparison](../../../landmarks/riemann/inequality/ramification/frames/frame.omg)
and [intertwining law](../../../landmarks/riemann/inequality/ramification/symmetric/restrict.omg)
have separate handwritten Lean proofs. When reconstructing those proofs in
Omega, [Lift.lean](../Lift.lean) uses the native declarations for their
names, universe levels and types. It receives no native proof bodies.

## Reproduce the check

Prepare the [pinned Omega and Lean toolchains](../../../mathematics/README.md#run-the-checks).
Run from the Proofs root. This step needs neither Mathlib nor the Rust receiver.

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --interfaces
```

This always runs the [Omega program](build.omg) on a fresh batch. The Lean
host stages input files and checks every guest status before reading
output. The [reference hashes](headers.sha256) cover the original interface
files. The twenty headers occupy 4,945 bytes for Euler,
1,467 for secants, 1,856 for induction, 1,159 for height,
883 for exponent pooling, 797 for row elimination, 1,190 for the conjugate gap,
1,118 for image recovery, 1,348 for the Gram comparison and 880 for the
intertwining law. The check compares a direct body and a helper
application with identical signatures. A comment containing a semicolon
and a forged declaration must leave no trace.

Twelve cases must exit with code 65. They cover a missing import or
declaration, absent or repeated assignment, empty body, incomplete final
declaration, unbalanced parentheses, embedded comment, unknown declaration,
CR, NUL and excessive length. An input read error exits with code 74.
A rejected input may have written an earlier header. Discard all output
of a failed batch.

## Format and trust

[main.omg](main.omg) accepts up to 16,384 bytes on standard input.
[syntax.omg](syntax.omg) expects the one-line foundation import, then
top-level `let` and `public let` declarations. Keep comments on separate
lines between declarations. Use LF line endings. A signature ends in a
space and an equals sign. A semicolon ends the body. The output preserves
each signature through the equals sign, separating signatures with one
blank line. This scanner checks framing only. Lean checks the binders and
extracts the new proof terms. Omega checks the resulting source. The
[round-trip runs](../#compare-saved-bodies-with-source) compare the saved
terms and check the concrete Lean callers.

These runs share a local cache under
`.out/interfaces/`. A batch key covers the Omega revision, program files,
input modules, controls and reference hashes. The host publishes a run
number atomically after validation. On reuse it checks the inputs, statuses,
control results and all ten hashes again. Rerun `--interfaces` to replace a
damaged cache entry or force fresh execution.

Before publishing a fresh run, the host changes one input, a control
output, a header and the status report in turn. Each must fail for
the expected reason. It also removes the status report and requires
a missing-file error. The host restores the private batch and validates
it again before publishing its run number.
