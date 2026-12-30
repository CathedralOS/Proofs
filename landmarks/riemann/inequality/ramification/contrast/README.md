# A signed basis for the restricted forms

[FormBasis.source](FormBasis.lean) proves an exact dimension formula
and computes the norms of an explicit basis on the [source action](../symmetric/).
Let $N$ be the common residue field size, $f$ the number of places,
$n$ the full dimension and $s$ the restricted dimension. Then

$$
(N-1)^f s=(N-2)^f n.
$$

The earlier [rank-loss estimate](../Cut.lean) works with separate
charts for the cyclic actions. The exact count uses a free action
of the entire product of residue unit groups.

## Construction

1. [Evaluate](FullCoordinates.lean) all translates at one point of
   each orbit. These values determine the form. Counting dimensions
   gives all assignments. Each translation permutes these coordinates.
   [EvaluationNorm](EvaluationNorm.lean) proves that they preserve
   the Hilbert norm even when translations twist the values.
2. The restriction says that each line parallel to a coordinate axis
   has sum zero. Retain only tuples with no identity coordinate.
   [Omega](pivot.omg) recovers equality at an omitted entry from
   equality on the rest of a line. [Lean](Marginals.lean) applies this
   step inductively to the number of identity coordinates.
3. For a retained tuple $y$, use the product of the [signed differences](Signs.lean)
   $[x_i=y_i]-[x_i=1]$. Put it at a single orbit and coefficient
   coordinate. These [columns](Columns.lean) have zero line sums and
   restrict to the standard coordinate vectors. [RestrictedBasis](RestrictedBasis.lean)
   proves bijectivity. [ContrastDimension](ContrastDimension.lean)
   counts the remaining coordinates.
4. [SignedBasis](SignedBasis.lean) pulls the columns back to the actual
   restriction map. Each has squared norm $2^f$. Every field automorphism
   fixes its entries in translated coordinates. The [Gaussian integer
   lattice](StableLattice.lean) in those coordinates is stable under
   translations. This does not establish compatibility with the integral
   structure of a lift or with the adelic gauges.

## Replay

Retain the environment of the [source replay](../symmetric/#replay-with-the-source-action).
Set `sourceDir` to its absolute evidence directory and run from the root.

```sh
export LEAN_PATH="${sourceDir:?source evidence directory}:$LEAN_PATH"
lean -j1 -DwarningAsError=true --run landmarks/riemann/inequality/ramification/Replay.lean --contrast
```

The replay checks the Omega source, Psi and term digests, rejects a
swapped pivot and detects an extra identity in the independent
[Lean proof](ReceivePivot.lean). [ContrastChecks](ContrastChecks.lean)
checks the dependency paths and axioms. It rules out extending by zero
and checks the empty interior for a trivial unit group.
