# Restricting the space of forms

[Criterion.fromOrbits](FromOrbits.lean) proves the five conditional
conclusions of [the Hecke route](../places/hecke/) with the same
remainder coefficient 2.00001. It replaces two dimension inequalities
and an image equality by the equations and cyclic coordinates of a
single [restriction](Cut.lean). The [model](RealizeCut.lean) uses the
same inclusion for selection, the local index and the short vectors.
[Free translations](points/) construct every chart from a single
evaluation map and use the sharper adaptive estimate.
[Forms on double cosets](classes/) derive the evaluation map and
free action under explicit level and scalar hypotheses.
[Principal levels](stabilizer/) supply trivial stabilizers from a trace
congruence and scalar surjectivity from global norm-one fractions.
[Finite adelic matrices](adelic/) construct both congruence subgroups
and the supported scalar action.
[The standard unitary group](unitary/) supplies those matrices and
[the class norm](hilbert/) realizes the Hilbert space of forms.
[Uniform denominators](denominators/) bound the number of double cosets.
[Short rational bases](frames/) give these denominators via integral Gram matrices.
[The lattice minimum](minimum/) bounds the number of vectors in each box.
[Counting by rank](spanning/) shows that growth of full degree forces spanning.
[An integral grid](grid/) supplies that lower bound via [image sizes](images/),
proving finiteness of the standard unitary class set.
[Coefficient actions](coefficients/) give a faithful example and the
exact dimension of the full space of forms.
[Symmetric powers](symmetric/) construct unitary actions on multisets.
[Source weights](weights/) select the degrees and embeddings for the source group.
[One-row Schur matrices](schur/) relate normalized coefficients to products of minors.
[Signed differences](contrast/) give a basis, exact dimension and squared norms on the restricted space.
[Column estimates](columns/) reduce the size test to that basis for each translate and twist.
[Integral forms](integral/) give an invariant module with an exact integer rank.
[Balanced forms](balanced/) compute the restricted rank and bound the index of integral differences.
[Arithmetic generators](generators/) give an explicit uniform bound in terms of a common denominator.
[The frame budget](prices/) also allows a construction that avoids a common denominator.
[The trace dual](pairing/) supplies the lower bound needed by the
[covering theorem](covering/). Together they give [short frames](short/).
The [resulting generators](localize/) pass the [local integrality tests](gauges/)
at every finite place. The [finite residue tests](residuetest/) describe
the quotient of this lattice by integral combinations of the short
columns. The [arithmetic criterion](arithmetic/) reduces the remaining
size estimates to signed columns. [Clearing probe denominators](away/)
would supply identity matrices outside the prime support. The
[linear probe tests](clearance/) reduce that condition to short
columns and residue corrections on the full source.
[Joint probes](probes/) reduce an infinite intersection of twist lattices
to at most one test per target dimension under a determinant condition.
[Two selected twists](selection/) give the largest local domain
compatible with the two inclusions in the covolume estimate.

## What the restriction costs

Let $n$ be the full dimension, $s$ the restricted dimension and $r=N-1$.
Each of at most $f$ commuting actions has a chart of cyclic shifts of
length $r$. The restricted vectors are exactly those with zero sum over
every cycle of each action.

1. [One orbit](Orbit.lean). Two fixed forms agreeing in slot zero
   agree in every slot. [Omega](orbit.omg) transports agreement to a
   successor. Lean supplies induction modulo $r$. Evaluation at zero
   injects the fixed space into $n/r$ coordinates.
2. [All actions](Differences.lean). For an action $A$, summing the
   first $r$ partial sums of powers of $A$ and dividing by $r$ gives
   an operator $U$. Then $(1-A)U$ subtracts the orbit average.
   On a vector of zero sum it is the identity. Omega constructs a
   preimage under the product if the previous product commutes with
   $U$. This proves the reverse inclusion in the image equality.
3. [Total loss](Cut.lean). The kernel dimension of a product is at most
   the sum of the kernel dimensions. Rank-nullity gives
   $n-s\le fn/r$. [Level.lean](Level.lean) proves $f/r\le b^{-8}$
   from the actual parameter bounds when $\log b\ge45$.

The [pinned argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L449-L516)
uses invariant subspaces and
[indices of free levels](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L820-L964).
Here each action needs its own cyclic chart. The [scalar action](unitary/)
and [residue construction](points/) supply the charts, commutation and
zero-sum equations on the constructed space.

## Remaining estimates

[Criterion.fromSelected](paired/) fixes the source lattice and
the map from its two projection factors. It uses [short arithmetic frames](arithmetic/)
and needs **one cutoff** that works for every admissible record with
$\log b≥45$. The following estimates must hold for the same lift.

| Obligation | What to construct or prove |
| --- | --- |
| [Lift](colength/GaugePresentation.lean) | Supply the projection factors, moment estimates and prime budget. |
| [Every place](selection/) | Prove the weighted minor bounds for both selected twists on the fixed pullback basis. |
| [Column estimates](columns/) | Bound the base coefficient energy of every translated signed column under each field automorphism. |
| [Twisted metrics](../places/metrics/) | Give the evaluations, compatible gauges, auxiliary vectors, analytic chains, stage operators and spectral identities. |

The class set is finite and the full form space has [positive dimension](symmetric/SourceAction.lean).
The remaining estimates are open. [Criterion.fromWitnesses](witnesses/)
reduces the local minor test to single-column replacements and spectral
transfer to power traces through the dimension. [The earlier tower route](tower/)
uses discrete [joint probes](probes/) and [generator clearance](clearance/)
to supply the new local test.

## Replay

Finish the [Hecke replay](../places/hecke/) first and keep its exported
`LEAN_PATH`. From the Proofs root run

```sh
lean --run landmarks/riemann/inequality/ramification/Replay.lean
```

[Replay](Replay.lean) compiles a fresh Omega module, checks three hashes
and requires rejection of the wrong shift proof. [ReceiveOrbit](ReceiveOrbit.lean)
compares the saved types and bodies to independent Lean terms.
[OrbitChecks](OrbitChecks.lean) checks the endpoint type, axiom limits and
51 saved Omega definitions reachable through proof bodies. It accepts
the three-cycle, rules out the periodic identity on the same space
and excludes the constant one vector from the difference image.
