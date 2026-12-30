# Strict convexity on a sphere of integer vectors

[Sphere.lean](Sphere.lean) proves `New.sphereOmega` with exactly the type of
[the readable edition's sphere lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L57-L76).
The three vectors have natural-number coordinates and equal sums of squares.
When α and β are positive and (α + β)v = αu + βw coordinate by coordinate,
the conclusion is u = v and v = w. This statement includes the empty index set.

## Proof

Embed the vectors in ℤ and put d(x,v) = ⟨v, v − x⟩. The Lean specialization
proves two identities by bilinearity and symmetry.

* For equal squared lengths, d(x,v) + d(x,v) = ⟨v − x, v − x⟩.
* Projecting the weighted relation onto v gives αd(u,v) + βd(w,v) = 0.

[Omega](defect.omg) uses the first identity twice. The squared distances
are nonnegative, so the two defects and their weighted terms are nonnegative.
The second identity forces both summands to vanish. The saved helper cancels
each positive weight, doubles each zero defect and uses positive definiteness
to get the two equalities. Lean supplies the elementary order laws and the
integer dot product, then reflects the equalities back to ℕ.

## Replay

Use the [record replay](../supply/#replay) through its first block with
the readable project, Lean **4.35.0**, the pinned Omega compiler and the
prebuilt definition receiver. Keep `root`, `work`, `LEAN_PATH`,
`OMEGA_LIBRARY_ROOT` and `compile_record` from that block. The sphere
argument needs `Receive` and `New.Reduction.Data.Existence` and has no
dependency on the principality proof.

```bash
src="$root/landmarks/riemann/construction/record/sphere"
mkdir "$work/sphere"
cat "$src/defect.omg" receiver/envelope.omg > "$work/sphere/main.omg"
(cd "$work/sphere" && nice -n 10 "$root/.omega/target/debug/omega" --emit-psi proof.psi main.omg)
receiver/target/debug/examples/definitions module "$work/sphere/proof.psi" > "$work/sphere.json"
(cd "$work" && sha256sum -c "$src/artifacts.sha256")
cp "$src/Sphere.lean" "$work/"
compile_record Sphere
```

The receiver checks the full 5,597-byte Psi artifact and exports the two
proof terms. Lean checks both restored definitions without axioms, the
exact upstream statement, and the direct proof references through both
saved definitions. The concrete proof may use only the standard Lean
axioms. This check concerns the sphere lemma alone.

### Refusal checks

Run each edit against the original `sphere/main.omg`. In `sphere_contacts`,
replace `ha, first` with `ha, second` to use the zero term belonging to the
other weight. In `strict_sphere`, replace `polarize(z, y, zy), square` with
`polarize(z, y, xy), square` to give the wrong radius proof. Each changed
file must independently fail `--emit-psi` with `ArgumentTypeMismatch`
and leave no artifact in a fresh directory. The Lean check also tests
that the original proof has the right type but lacks the saved dependency.

### Local proof cost

The [dependency walker](../../../../../tools/dependencies/) counts distinct
expressions within each declaration type and each body. The counts below
start from each theorem and follow type, body and structural references
only within its own module. They include generated helpers, both restored
definitions and the Lean specialization. They exclude imported declarations
and the storage size of the Psi artifact.

| Module and root | Declarations | Type nodes | Body nodes | Total |
| --- | ---: | ---: | ---: | ---: |
| Existence, `New.eq_of_add_mul_eq_of_sum_sq_eq` | 4 | 408 | 5,625 | 6,033 |
| Sphere, `New.sphereOmega` | 10 | 819 | 3,304 | 4,123 |

To inspect those rows with a Lean 4.35 build of the walker, set `walker`
to its executable path and retain the environment above.

```bash
"$walker" "$ref/.lake/build/lib/lean/New/Reduction/Data" Existence --local > "$work/existence.jsonl"
"$walker" "$work" Sphere --local > "$work/sphere-local.jsonl"
"$walker" "$work" Sphere --compare New.eq_of_add_mul_eq_of_sum_sq_eq New.sphereOmega
```

[With imports](comparison.json), the same statement drops from
2,043,229 to 1,964,488 nodes, saving 78,741 (3.85%). The two proofs
share 12,426 declarations. Both use exactly `propext`,
`Classical.choice` and `Quot.sound`. The local saving of 31.66%
therefore describes only the rewritten part. See also [the comparison
inside the record construction](../#compare-just-the-record-construction).
