# Pricing a short frame

[FrameBudget](FrameBudget.lean) proves the full size inequality at
the [pinned frame radius](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean#L843-L857).
It does **not** assume a bound on a common denominator.

Write $L=\log B\ge45$, $N=q_1d$ for the conductor, $f$ for the
number of places, $w$ for the width, and $e=a|T|$ for the source degree.
[FrameRadius](FrameRadius.lean) proves that $N$ belongs to the
different. The level congruence gives $N^2\le B^{11}$. Counting
places and bounding the width now give

$$w\le C=6N(fw)^2\le B^{12}.$$

[The saved Omega argument](charge.omg) pools two costs by padding both
exponents up to a shared count. Here $f,e\le fa$ because $a\ge1$ and
$f=|T|\varphi(q_0)$. [CostPooling](CostPooling.lean) instantiates it
over the nonnegative reals. For every natural $p\le6$,

$$4^f(C^p)^e\le\exp((1+12p)faL)\le\exp(faL^3).$$

Both the fifth and sixth powers fit. These are mathematical bounds on
generators, independent of the size of the proof terms. The [short frame theorem](../short/) constructs the required
basis at a radius of at most $C/2$.
For the [common denominator route](../generators/), any positive
$r\le B^{49}$ would also suffice.

## Replay

After [generators](../generators/#separate-modules-for-downstream-proofs), keep the dependencies on
`LEAN_PATH`, including its output directory. Run from the root and add
the printed evidence directory to `LEAN_PATH` for [pairing](../pairing/).

```sh
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveCharge FrameRadius CostPooling FrameBudget PriceChecks
lean -j1 -DwarningAsError=true --run landmarks/riemann/inequality/ramification/Replay.lean --prices
```

The replay checks the saved term against an [independent Lean proof](ReceiveCharge.lean),
rejects a swapped exponent witness and detects an inserted identity.
[PriceChecks](PriceChecks.lean) checks dependencies and axioms and exhibits
a cost below one for which padding would decrease the product.
