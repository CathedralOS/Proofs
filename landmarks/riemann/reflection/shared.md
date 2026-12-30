# Sharing the zeta argument

All five routes start with the **same unproved half-plane hypothesis**.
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

[Direct.lean](Direct.lean) keeps the same translated Omega proof
and changes its Lean inputs. It composes equalities at completion and
reflection directly. The inverse of the inverse character is the
original character, so the completed zero gives a zero product in the
functional equation. Three single-use helpers for ζ move into its
specialization. The Euler-factor test compares the norms in one chain.

The shared and direct reflection routes need no preliminary proof that
a nontrivial zeta zero lies in the strip. Both use the full assumed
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
| `direct` | 3,898 | 57,250 | 17,073,305 | −4,426 |

The old `both` route reaches 1,753,364 nodes absent from `primitive`.
Of these, 507,112 also occur in the dependency graph of
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`. The remaining increase
cannot be attributed to that theorem alone. The net change is smaller
because `both` drops some dependencies of `primitive`.

The direct version saves 842 local nodes (17.76%) and 998 full nodes
against `sharedReflection`. Against the [frozen upstream reduction](measurements/joint.json)
it saves 8,103 of 12,001 local nodes (67.52%) and 24,772 of 17,098,077
full nodes (0.145%). These are savings in the implication from the
common half-plane hypothesis, which remains unproved.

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
| `upstream` | 8,826 | 335,488 | 22.195 | 10.116 | 3,885,944 |
| `sharedStrip` | 8,938 | 212,408 | 19.147 | 19.950 | 3,869,584 |
| `sharedReflection` | 5,841 | 143,056 | 16.554 | 9.963 | 3,858,808 |
| `direct` | 5,793 | 128,288 | 8.018 | 19.230 | 3,858,484 |

[A separate paired run](measurements/direct_resources.json) compares
the two implementations of shared reflection. Each uses the same
translated Omega implication and a fresh single-worker Lean process.

| Route | Source bytes | Module bytes | First run (s) | Second run (s) | Peak RSS (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `sharedReflection` | 5,841 | 143,056 | 14.985 | 32.533 | 3,857,964 |
| `direct` | 5,793 | 128,288 | 24.971 | 20.704 | 3,858,508 |

The direct module is 14,768 bytes smaller. Peak memory is slightly
higher, and the timing order reverses. These runs give no reliable
speed advantage. This is a comparison of the Lean adapters. The
Omega proof itself has the same size in both.

## Reproduce

From the Proofs root with the [pinned sources and tools](../README.md#reproduce),
run the local check, the transitive check and the isolated builds.
The [Omega formatter](sources/) assembles the Lean inputs. The host
checks the input and output digests before timing starts.

```sh
python -B landmarks/riemann/reflection/shared.py
python -B landmarks/riemann/reflection/shared.py --full
python -B landmarks/riemann/reflection/resources.py --route upstream --route sharedStrip --route sharedReflection --route direct
python -B landmarks/riemann/reflection/resources.py --route sharedReflection --route direct
```

[shared.py](shared.py) compiles all five roots in one module and checks
each against an independently written implication. It verifies the paths
through the translated terms and the axiom set `propext`, `Classical.choice`
and `Quot.sound`. The [dependency walker](../../../tools/dependencies/)
counts distinct expression nodes within each type and body, charging each
reachable declaration once per route. Local counts stop at imported
declarations. Full counts include their transitive dependencies. Neither
count measures Omega checking time or Psi certificate size.
