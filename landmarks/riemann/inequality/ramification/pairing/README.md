# A uniform minimum for the trace dual

Fix a finite adelic unitary matrix $X$ and let $L_X$ consist of vectors
$v$ over the CM field $E$ such that $X^{-1}v$ is integral at every finite
place. Put $N=q_1 d$. In the real span of the simultaneous embeddings
of these vectors, every nonzero element of the Euclidean dual has norm
at least $1/N$.

## Two notions of duality

* [Hermitian duality](HermitianDual.lean) tests whether $v^*z$ belongs
  to the ring of integers for all $v$ in $L_X$. This recovers exactly
  $L_X$. For the hard direction choose a common integer $r$ clearing
  $X$ and $z$. [Approximate](ApproximateColumn.lean) each column of
  $rX$ modulo $r^2$ by a global numerator and divide by $r$.
  [Testing](PairingTest.lean) these vectors reads off the entries of
  $X^{-1}z$ up to integral errors.
* [Trace duality](ConductorTrace.lean) only requires the rational trace of
  $v^*z$ to be integral. Test also on multiples of $v$ by conjugates
  of algebraic integers. Then $v^*z$ lies in the inverse different.
  The [conductor calculation](../prices/FrameRadius.lean) puts $N$
  in the different, so $Nz$ belongs to $L_X$.

## Why this covers real dual vectors

[The embedding](ArchPairing.lean) uses every complex embedding once,
including both members of each conjugate pair. Its real inner product
is the rational trace pairing. [The real span](ArchSpace.lean) has
[dimension at most](ArchDimension.lean) the rational dimension of the
field vectors. Clearing denominators makes the
functional induced by an arbitrary Euclidean dual vector rational on
all field vectors. [Finite-dimensional duality](RationalForms.lean)
represents it by a field vector $z$. The tests span the chosen real
space, so this representation recovers the original real vector.
[DualBound](DualBound.lean) applies the [first minimum](../minimum/)
to $Nz$. One embedding contributes squared length at least one.

## Replay

Run [covering](../covering/#source-and-replay) in a separate shell since
it resets `LEAN_PATH`. Keep its printed output directory. In the shell
from [prices](../prices/#replay), prepend both evidence directories to
`LEAN_PATH`, retaining the generator modules. Run from the repository root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/pairing
out=$(mktemp -d "$PWD/.out/pairing.XXXXXXXX")
units=(ApproximateColumn PairingTest HermitianDual ConductorTrace RationalForms
       ArchPairing ArchSpace ArchDimension DualBound PairingChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[PairingChecks](PairingChecks.lean) audits the dependencies and axioms.
A vector with a single entry $1/2$ fails membership for every $X$.
The new arguments in this directory are Lean proofs.
