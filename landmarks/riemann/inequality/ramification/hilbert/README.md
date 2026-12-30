# The norm on a finite class set

Let $X=Γ\backslash H/U$ be finite and let $ρ$ act on $\mathbb C^d$.
[ClassNorm](ClassNorm.lean) realizes the forms from
[double-coset evaluation](../classes/) as the Euclidean space on
$X\times\{1,\ldots,d\}$. The squared norm is

$$
\sum_{c\in X}\sum_i |f(g_c)_i|^2.
$$

Here $g_c$ is any representative of $c$. Replacing $g_c$ by $γg_cu$
acts on the fibre by $ρ(γ)$. If $ρ$ preserves the sum of squared
coordinate norms, the value is independent of every such choice.

[ClassTransport](ClassTransport.lean) applies this observation to right
translation by a scalar. At each class the translated form has exactly
the mass at the shifted class. The shift permutes the finite class set,
so every scalar acts isometrically.

The [unitary replay](../unitary/#replay) checks both modules, including
the use of the norm identity in the criterion. [The grid argument](../grid/)
proves finiteness. The unitary coefficient representation remains a hypothesis.
