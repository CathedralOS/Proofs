# How many residues can a cleared matrix produce?

Take a finite adelic unitary matrix $U$ of size $k$ over a field of
degree $d$. Suppose $r$ is a positive integer clearing the entries of
$U$. Conjugate transpose also clears $U^{-1}$ with the same integer.
Over the [integral quotient](../../../construction/quotients/) modulo
$r^2$, consider the two matrices

$$
F = r U, \qquad G = r U^{-1}.
$$

[ClearedImage](ClearedImage.lean) proves $FG=0$ and identifies $G$ with
the conjugate transpose of $F$. Their [image sizes](../../../construction/adjoint/)
are equal, including when the modulus has repeated prime factors.

## Counting pairs

For each element $x$ of the image of $F$, choose one preimage $u_x$.
Pair $x$ with any element $y$ in the image of $G$. The vector
$u_x+y$ determines both entries.

* [Omega](cancel.omg) proves that applying $F$ recovers $x$ because
  $F(y)=0$. Equal sums give equal observations.
* [ImageBound](ImageBound.lean) cancels the common chosen representative
  to recover $y$. Thus the product of the two image sizes is at most
  the size of the ambient module.

Since the module has size $r^{2dk}$, each image has at most $r^{dk}$
elements. [ImageChecks](ImageChecks.lean) shows the product bound can
fail when $FG$ is nonzero, even with two identity maps on a two-element
group.

## From a collision to a lattice vector

Apply this to $U=X^{-1}$. If integral columns $a,b$ have matching
images, then $rX^{-1}(a-b)$ belongs to $r^2$ times the integral adeles.
[Collision](Collision.lean) cancels the two factors to prove that
$(a-b)/r$ belongs to the lattice moved by $X$.

The [grid replay](../grid/#replay) checks the [artifact hashes](artifacts.sha256)
and [two independent Lean bodies](ReceiveCancel.lean). It requires
rejection of a reversed argument pair and a well-typed extra identity
application. Both Omega terms are axiom-free and reachable from
`Images.small_image`.
