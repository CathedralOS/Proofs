# Counting translates at the full source dimension

[Projection.sharp10](Endpoint.lean) proves the conditional bound

$$m\,\mathrm{totalRemainder} \le 10faL^4,\qquad L=\log b\ge45.$$

This version needs one more fact than [the bound with coefficient 18](../remainder/).
Let $p$ be the complex dimension of the source before restriction and $d$
the full dimension charged by the local matrices. [Matched](Comparison.lean)
requires $d\le p$. Equality suffices. A construction using one space for
both roles would provide it. Constructing that space, the short vectors
and the arithmetic estimates for every admissible record remains open.

## Where the factor of two went

Write $s$ for the retained dimension, $t$ for the target dimension and
$e=faL^3$. The earlier estimate pays $2se$ per translate from $d\le 2s$.
The [new index proof](Comparison.lean) pays $de$ directly. To use that
price we need a selection bound in terms of $p$.

[Full count](Selection.lean) precomposes each map with a surjection
$\mathbb C^p\to\mathbb C^s$. Every image subspace stays the same, so the
contraction inequality still holds. The rounded selection theorem now
gives a family of size $k$ satisfying $kp\le 2t(2L-1/2)$ at the same
rank threshold. [Omega](cost.omg) combines the two inequalities to get

$$k(de)\le 2t(2L-1/2)e.$$

Doubling the index and dividing by $t$ gives $4(2L-1/2)e$. The short
vectors and determinant together cost another $2Le+2b$. Since $2b\le e$,
the total fits in half of the old [coefficient-20 budget](../spread/rounding/Comparison.lean).
[Budget.lean](Budget.lean) proves that coefficient 9 cannot pay this
particular error estimate. This leaves open improvements to the estimate.

[Checks.lean](Checks.lean) exhibits scalar data satisfying the old dimension
inequalities with $d>p$. It also follows the compiled proof of all five
conditional conclusions, requiring exactly the 43 saved Omega definitions
of the covolume path with `joint_cost` in place of `index_budget`. The
new Omega declaration requires no axioms. The complete Lean proof allows
only propositional extensionality, classical choice and quotient soundness.

## Replay

Run [the coefficient-18 replay](../remainder/#replay-from-the-saved-systems)
from this checkout first. In the same Bash shell, retain the path to its
`Sharp.olean` directory before building the new 2,758-byte Psi artifact.

```bash
sharp="$work"
set -e
stage="$PWD/landmarks/riemann/inequality/dimension"
set -e
root=$PWD
work=$(mktemp -d "$root/.out/rank.XXXXXXXX")/joint_cost
mkdir "$work"
cat "$stage/cost.omg" "$root/receiver/envelope.omg" > "$work/main.omg"
export OMEGA_LIBRARY_ROOT="$root/.omega/source/library"
(cd "$work" && "$root/.omega/target/debug/omega" --emit-psi proof.psi main.omg)
"$root/receiver/target/debug/examples/definitions" module "$work/proof.psi" > "$work/proof.json"
(cd "$work" && sha256sum -c "$stage/artifacts.sha256")
cp "$evidence/covolume.json" "$work"
cat "$stage"/{Replay,Selection,Budget,Comparison,Endpoint,Checks}.lean > "$work/Dimension.lean"
export LEAN_PATH="$work:$sharp:$evidence"
(cd "$root/.out/upstream/mathlib4" && lake env lean -j1 -DwarningAsError=true -R "$work" -o "$work/Dimension.olean" "$work/Dimension.lean")
```
