# Why the average velocity cannot vanish

For a flow φ with initial point z, let M be an average over the interval
from s to s + t. Suppose

$$
 t M = \varphi(s+t,z) - \varphi(s,z).
$$

If M vanishes, both endpoints agree. The flow law and injectivity of the
time-s map give φ(t,z) = z. This contradicts the no-return condition for
positive t. At duration zero the equation permits any M. The
[interval proof](../../../../landmarks/poincare/secants/Secants.lean)
uses nonvanishing of the field at that endpoint.

## Replay

Prepare the [tools and Mathlib](../../#compare-saved-bodies-with-source).
From the Proofs root run

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --secants --check
```

[ExportMean](ExportMean.lean) reads the two independently elaborated
[Lean proofs](../../../../landmarks/poincare/secants/ReceiveMean.lean)
before installing any Omega declarations. It takes only the two
signatures from [mean.omg](../../../../landmarks/poincare/secants/mean.omg).
The native and generated modules must yield identical receiver exports.
The [report](report.json) pins both artifacts and the concrete caller.

Omega refuses three substitutions involving the order of the times,
the duration and the displacement proof. Lean checks the saved proof
bodies and specializes them to a flow on the complex plane.
[CheckMean](CheckMean.lean) requires both dependency edges and rejects
a switch to the handwritten proof, even though that proof has the right
type. It also checks the zero-duration counterexample.

The abstract contradiction uses no axioms. The interval argument may
use the three standard Lean axioms. Integration, the logarithm lift and
the [rest of planar isotopy](../../../../landmarks/poincare/secants/)
remain in Lean.
