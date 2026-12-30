# CathedralOS Proofs

We write mathematical proofs in [Omega](https://github.com/CathedralOS/Omega) and check their statements against pinned Lean references. Our first two long-term targets are the Riemann hypothesis and the three-dimensional Poincaré conjecture. **Both remain open in Omega.**

| What to inspect | Evidence |
| --- | --- |
| [A complete proof](tools/correspondence/#compare-saved-bodies-with-source) | Start with Cantor in Lean or Omega. Replay the saved diagonal argument and prove the power-set theorem in Lean. |
| [A long conditional proof](landmarks/riemann/criterion/#from-moments-to-all-five-statements) | Trace 34 translated Omega definitions through 843 local declarations to five Riemann and Dirichlet statements. Inspect the remaining field assumptions and bounds on systems of forms. |
| [Library coverage](verification/) | 1,624 registrations, 2,548 refused mutations and 30 saved-proof replays in the registered library. |

## Try Cantor’s diagonal argument

Imagine a table whose rows claim to list every subset of an arbitrary type. Form a subset by reversing each diagonal entry. At column `a`, this subset disagrees with row `a`. No row can list it.

Read the [Omega proof](mathematics/logic/diagonal/cantor.omg) alongside the [Lean interpretation](lean/Cantor.lean). Omega checks the two directions of membership at the diagonal. Lean uses this argument to rule out a surjection onto the power set. The verifier removes a necessary proof step and swaps an implication to check that Omega refuses both changes.

After [installing the pinned tools](mathematics/README.md#run-the-checks), run these from the repository root.

```sh
python -B verify.py --port Function.cantor_surjective
python -B verify.py --port Nat.sqrt_eq --port Bool.and_comm
```

To [replay the Cantor proof](receiver/README.md), run `python -B receiver/cantor.py`. The receiver extracts a 1,012-byte certificate for the Omega diagonal lemma from an augmented Psi file. A separate process checks its body against an independently written statement and refuses any axiom. This uses Omega's kernel. Lean separately connects the lemma to the power-set theorem. Run `python -B receiver/definitions.py` to replay the Euler factor, reflection and path-avoidance arguments too. The receiver tries all 24 substitutions across the four targets.

The second `verify.py` command also exercises saved proof replay for Boolean commutativity. Use `python -B verify.py --list` to browse the [registered names](verification/ports/). For the entire registered corpus, including substitutions between saved artifacts, run `python -B verify.py --jobs 3`.

Each successful run writes `report.json` beside the compiler logs. The index distinguishes source checks, execution and independent replay. It records the revisions, refusals, hashes of declared inputs at the end of the run and hashes of saved artifacts. Keep the source tree fixed during verification.

Run `python -B -m verification.summary DIR` on a finished evidence directory.
For disjoint runs, pass each directory as an argument. The summary checks
the recorded input and artifact hashes against the files on disk. It counts
source-only checks, execution without replay, and replay separately. It
rejects duplicate names. Registrations can share an Omega source file or
specialize the same Lean theorem at several types. Adding focused reports
does not run the full-corpus artifact substitutions.

## Check the translation

Run `python -B tools/correspondence/roundtrip.py --check` to start with both
the handwritten Lean and native Omega proofs of Cantor’s diagonal lemma.
The [round trip](tools/correspondence/#compare-saved-bodies-with-source)
recovers each saved proof, compares the compiled terms with the source
translation and proves the power-set theorem in Lean from the saved body.

```sh
python -B tools/correspondence/landmarks.py cantor
python -B tools/correspondence/landmarks.py strip
python -B tools/correspondence/landmarks.py poincare
```

Each command translates an Omega proof to Lean, substitutes it into a separately written statement and translates the term back to Omega. The reverse direction needs the original signatures to recover universe information. The [translation guide](tools/correspondence/) includes a Lean-first example and the supported syntax.

Start with a handwritten Lean theorem using `python -B tools/correspondence/from_lean.py cantor` or `python -B tools/correspondence/from_lean.py strip`. The extractor reads the elaborated proof and uses the Omega interface to restore universe information.

The [Lean-first Euler example](tools/correspondence/examples/euler.md) goes
one step further. It compares the proof recovered from Psi directly with
the handwritten Lean proof and then uses it to exclude a vanishing Euler
factor. Run `python -B tools/correspondence/euler.py --check` to repeat it.

For the larger argument, follow the [Riemann replay guide](landmarks/riemann/criterion/#replay-every-translated-definition)
and run `python -B landmarks/riemann/criterion/saved.py --moments --check`.
It checks that all 34 recovered definitions appear in the compiled proof
bodies reached from the joint conditional theorem.

## Research targets

| Project | Current work | Remaining proof |
| --- | --- | --- |
| [Riemann and Dirichlet L-functions](landmarks/riemann/) | Prove the weighted prime number theorem and zero criterion in a [conditional derivation of all five statements](landmarks/riemann/criterion/). Prove the main inequality from [bounds on forms](landmarks/riemann/inequality/). | Construct the required number-field systems and prove their four bounds. Measure compression across the full proof. |
| [Three-dimensional Poincaré](landmarks/poincare/) | Build the [smooth oriented connected sum](landmarks/poincare/atlas/), compute its fundamental group and identify the standard factors. Trace [ten saved Omega lemmas and one helper](landmarks/poincare/atlas/#trace-the-saved-omega-proofs) through the Lean reduction. | Prove the sphere identities, reconstruction and two piecewise-linear inputs, including the necessary Ricci flow and surgery results. |

### How much shorter is the Riemann reduction?

For the [five pinned conclusions together](landmarks/riemann/reflection/shared.md), the shortest route we measured shares a single reflection argument. It handles ζ as the modulus-one character and treats the other characters at their conductors. Every route starts with the same half-plane nonvanishing assumption. Proving that assumption remains open in Omega.

| Compiled Lean expression nodes | Upstream | Shared reflection | Reduction |
| --- | ---: | ---: | ---: |
| Local to the conditional argument | 12,001 | 4,740 | 60.50% |
| Including transitive dependencies | 17,098,077 | 17,074,303 | 0.139% |

The [first attempt at sharing](landmarks/riemann/reflection/comparison.md#five-endpoints-together) saved 51.60% locally but **increased the total by 10.11%**. Moving the shared step earlier prevented that increase. The [Cantor comparison](tools/dependencies/) also shows why we count imported dependencies.

A separate [Omega inlining experiment](landmarks/riemann/criterion/#how-much-does-inlining-save)
reduced the total size of 13 saved Psi files from 52,207 to 49,974 bytes
(4.28%). Lean checked that the surviving terms match after expanding three
helpers. This measures the saved Omega modules in the conditional proof.

## Reading the results

- [Mathematics](mathematics/README.md) contains the shared Omega library, negative controls described by family and the full verification procedure. [Lean](lean/) holds small reference files. [Declaration inventories](inventory/) identify upstream names.
- [Two-way translation](tools/correspondence/) preserves proof applications in a restricted common fragment. Paired source checks elsewhere still require review of the correspondence between definitions.
- [Dependency measurements](tools/dependencies/) compare compiled proofs, including assumptions reached through types and bodies.
- [The receiver](receiver/) checks selected saved Psi certificates against independently requested judgments. [Kernel soundness](soundness/) tracks what has been proved about the implementation.
- [Compiler qualification](tools/qualification/) compares a valid declaration with a false one. Keep the [Omega pin](omega-revision) until candidates pass the negative controls as well as the positive examples.

A source check, agreement on the intended mathematical statement, and replay of a certificate are separate claims. A conditional result must state its premises. Every landmark must account for the assumptions of its entire proof, including assumptions introduced through definitions.

See the [research and review plan](landmarks/README.md) for how to contribute and measure progress.
