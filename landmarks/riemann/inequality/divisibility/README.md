# Index of a translated family

[`Divisibility.single`](Single.lean) proves the `single` field of
[`System.Bounds`](../Forms.lean) from source divisibility and local gauge
estimates. A finite family of images under one translate costs at most
`2 s E`, where `s` is the ramified source dimension and `E` the error unit.
The [family check](Checks.lean) applies the [union lemma](../Index.lean)
to obtain `|T| s (2 E)` for any finite set of translates `T`.

## Proof

1. [Local.lean](Local.lean) forms one scalar from the finitely supported
   prime exponents `z = floor(gain − error)`. Its value at a place over
   `l` is `l^z`. This is the largest integer exponent for which multiplying
   the allowed gauge `l^(error − gain)` always gives at most one.
   [Checks.nextFails](Checks.lean) proves that adding one fails at the
   boundary.
2. [Single.lean](Single.lean) chooses integral preimages of the family.
   The source hypothesis gives a matrix over the local subring with
   determinant dividing `l^j`. Its row sums satisfy the gauge bound for
   all allowed probes. Normalization and linearity carry the same rows
   into the integral target. The matrix works for all twists.
3. [Omega](divisor.omg) proves `divisor_bound`. The cofactor has local
   value at most one, so the determinant has value at least `l^(−a)`
   whenever `j ≤ a`. [Matrices.lean](Matrices.lean) implements the
   [local index rules](../Index.lean) with actual matrices, reindexing
   both axes together and taking block sums.
4. Use `a = d · error(l)`, where `d` is the full source dimension.
   Omega's `index_budget` combines the bound on the sum of
   `error(l) log l` with `share · d ≤ s` and `share ≥ 1/2`.
   This gives the required budget independently of the size of the family.

## Remaining inputs

The [pinned source](../../baseline.py) correspondence is manual. In
`New/Reduction/ShortAndEnough.lean` the relevant results are lines 43–84
for the errors and source colength, 153 for the scalar value, 290 for the
dimension loss and 304–379 for integrality and index. The matrix model
follows `New/Reduction/Lattices/TwistedLattice.lean` lines 67–96 and
159–218.

`Data` still requires the local subrings, multiplicative values, integral
target sets, support and log bounds, dimension estimate, and identification
of the normalized maps and places for the same system. `Chain` requires
source matrices and gauge estimates, with probes representing allowed
twists and evaluation points. It assumes that unscaled translates preserve
integrality when all probes are bounded by one. Instantiating these data
from the number field and proving the underlying chain estimates remain open.

## Check

With the [spread prerequisites](../spread/README.md#check), run from the
repository root

```sh
python -B landmarks/riemann/inequality/divisibility/check.py
```

The check round-trips both Omega proofs through Lean, rejects six changes
of evidence in Omega, and verifies axiom reports through the family bound.
