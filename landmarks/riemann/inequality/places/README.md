# Finite places of the complex numbers

See [comparison operators](comparison/) for the determinant estimates
obtained from local integrality and archimedean energies.
[Inverse Hecke heights](hecke/) reduce the remaining single-lift charge
to test pairings and three exchange products.
[Twisted metrics](metrics/) derive the pairing and volume identity from
coefficient rows, local coordinate maps and spectral multiplicities.

[Adic.lean](Adic.lean) constructs a place over each prime `p` by proving
that the complex numbers and the algebraic closure of the p-adic numbers
have the same cardinality. Both fields are uncountable, algebraically
closed and of characteristic zero. Mathlib's classification theorem
therefore gives a field isomorphism. This argument imports only Mathlib.

The family consists of **all** pairs of a prime and such an isomorphism.
Pulling the p-adic norm back to the complex numbers gives value `1/p` on
`p` and value one on every other prime. Precomposing with a complex field
automorphism gives another place over the same prime. In particular, the
conjugate place used on the left of the twisted pairing is available.

[Models.lean](Models.lean) builds the local subrings and both records used
by [the index proof](../divisibility/) and [the covolume proof](../covolume/).
For an element `d` of the local ring, `d ∣ p^j` holds exactly when its value
is at least `p^(−j)`. A target vector is integral when it is integral for
every twist whose level is prime to `p`. This supplies both inclusions
for the chosen twist, since the conjugate place has the same prime.

[Realization.lean](Realization.lean) replaces the places of a system
while preserving its maps, integral source vectors, lift and matrix.
[Endpoint.lean](Endpoint.lean) applies `Criterion.fromCovolume` to this
system. Its five conclusions remain conditional. The arithmetic choice
of twists, the integral pairing, the short vectors, the two height bounds,
the source chain estimates and the finite group estimates still require
proofs.

[Twist factors](ratios/) reduce both aggregate height bounds to
identities and estimates for individual factors. The triangular product
uses at most half as many pairs as the square. This improves the volume
charge from `t·b` to `t·b/4` before the final comparison.

The [pinned argument](../../baseline.py) uses the cardinality observation
in `Lib/PadicHodge/PeriodRings/Ainf.lean` lines 53–59 and the places in
`New/Reduction/Lattices/Heights.lean` and `TwistedLattice.lean`.

## Check

Start with the evidence directory from the
[covolume replay](../covolume/README.md#reproduce). Set `evidence` to its
absolute path. From the repository root, with the pinned Lean toolchain

```sh
cmp "$evidence/covolume.json" landmarks/riemann/criterion/reports/covolume.json
work="$PWD/.out/places-check"
mkdir -p "$work"
cp landmarks/riemann/inequality/places/*.lean "$work/"
cd .out/upstream/mathlib4
lake exe cache get Mathlib.NumberTheory.Padics.Complex
for module in Adic Models Realization Endpoint Checks; do
  LEAN_PATH="$work:$evidence" lake env lean -j1 -R "$work" \
    -o "$work/$module.olean" "$work/$module.lean" || exit 1
done
```

[Checks.lean](Checks.lean) verifies the endpoint type and axiom set, the
single-translate and long-family bounds on the same places, and the
failure of divisibility in the reverse direction at the prime.
