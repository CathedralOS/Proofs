# Sharing the zeta argument

All four routes start with the **same unproved half-plane hypothesis**.
For every Dirichlet character χ of positive modulus, its L-function is
nonzero when Re s > 1/2 and either χ ≠ 1 or s ≠ 1. Each route returns the
same [five statements](../README.md#one-strip-hypothesis-five-endpoints),
including the input itself. The measurement excludes a proof of that input.

## What to share

The first [joint comparison](measurements/joint.json) exposed a cost of
specializing the strip result to ζ. The original [strip reduction](../FromStrip.lean)
uses Mathlib to exclude zeros on Re s ≥ 1 and to classify them on Re s ≤ 0.
Both lemmas depend on the unconditional nonvanishing theorem
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`. Here the assumed
half-plane theorem already covers the relevant points.

[Shared.lean](Shared.lean) tests two ways to exploit this observation.

- **`sharedStrip`** keeps the strip proof and the translated
  [modulus-one argument](../from_strip.omg). For a nontrivial zero s of ζ,
  the half-plane hypothesis rules out Re s ≥ 1. If Re s ≤ 0, the completed
  zeta functional equation gives a zero at 1 − s, where Re(1 − s) ≥ 1.
  The hypothesis rules that out too. The strip result now applies.
- **`sharedReflection`** uses one [translated reflection argument](primitive.omg)
  for both conclusions. For a primitive character ψ the argument needs
  s ≠ 0, s ≠ 1 and a nonzero gamma factor. It works even outside the open
  strip. Both the original zero and its reflection have real part at most
  1/2, forcing equality. For an arbitrary character in the strip, descend
  to the conductor as [before](Primitive.lean). For ζ, use the primitive
  character of modulus one directly. The value ζ(0) = −1/2 excludes zero
  and nontriviality excludes the remaining gamma poles.

The second route shares the proof of reflection without first having to
put each zeta zero into the open strip. Both routes use the full assumed
half-plane bound outside the strip. Replacing that premise with the restricted
primitive strip bound would require additional boundary arguments.

## Compiled proof sizes

[The measured graph](measurements/shared.json) counts type and body nodes
together. Both baselines reproduced the counts in the earlier joint run.
`primitive` uses the original zeta proof alongside the conductor argument.
`both` specializes the strip proof using Mathlib at both boundaries.

| Route | Local nodes | Full declarations | Full nodes | Change from `primitive` |
| --- | ---: | ---: | ---: | ---: |
| `primitive` | 8,203 | 57,256 | 17,077,731 | 0 |
| `both` | 5,808 | 60,364 | 18,827,354 | +1,749,623 |
| `sharedStrip` | 6,819 | 57,258 | 17,076,347 | −1,384 |
| `sharedReflection` | 4,740 | 57,254 | 17,074,303 | −3,428 |

The old `both` route reaches 1,753,364 nodes absent from `primitive`.
Of these, 507,112 also occur in the dependency graph of
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`. The remaining increase
cannot be attributed to that theorem alone. The net change is smaller
because `both` drops some dependencies of `primitive`.

Sharing reflection saves 23,774 nodes against the original upstream joint
proof (17,098,077 full nodes in the [earlier comparison](measurements/joint.json)).
The saving is about 0.14% after charging imported declarations.

## Isolated Lean builds

[Raw measurements](measurements/shared_resources.json) cover two runs of
[resources.py](resources.py) on Linux x86-64, with one Lean worker and a
fresh module per route. The second round reversed the build order.
Source sizes include the assembled statements and proof terms. Module
sizes are the resulting `.olean` files and exclude imported libraries.
Peak resident memory is the higher of the two samples. The host was under
load, so the elapsed times do not establish a speedup.

| Route | Source bytes | Module bytes | First run (s) | Second run (s) | Peak RSS (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `upstream` | 8,826 | 335,488 | 24.233 | 16.881 | 3,985,028 |
| `sharedStrip` | 8,938 | 212,408 | 20.978 | 17.672 | 3,968,448 |
| `sharedReflection` | 5,841 | 143,056 | 19.701 | 17.716 | 3,957,460 |

## Reproduce

From the Proofs root with the [pinned sources and tools](../README.md#reproduce),
run the local check, the transitive check and the isolated builds.

```sh
python -B landmarks/riemann/reflection/shared.py
python -B landmarks/riemann/reflection/shared.py --full
python -B landmarks/riemann/reflection/resources.py --route upstream --route sharedStrip --route sharedReflection
```

[shared.py](shared.py) compiles all four roots in one module and checks
each against an independently written implication. It verifies the paths
through the translated terms and the axiom set `propext`, `Classical.choice`
and `Quot.sound`. The [dependency walker](../../../tools/dependencies/)
counts distinct expression nodes within each type and body, charging each
reachable declaration once per route. Local counts stop at imported
declarations. Full counts include their transitive dependencies. Neither
count measures Omega checking time or Psi certificate size.
