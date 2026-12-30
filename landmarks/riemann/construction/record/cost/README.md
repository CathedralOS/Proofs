# Which record proofs are worth shortening?

The original `New.eventually_exists_data` reaches **54,291,960 expression
nodes** in 125,351 Lean declarations. Replacing the prime-pair argument
with [direct splitting](../splitting/) saves **24,938** of those nodes
even though the [local count](../#compare-just-the-record-construction)
increases. The new proof avoids some imported results.

## Choose a target

The [scan](opportunities.json) considers [70 theorems](candidates.txt)
under `New` from the upstream existence module. For each one, keep its
statement and remove only the edges leaving its proof. Count the
declarations that can no longer be reached from the record theorem.
Their cost plus the old proof body gives an upper bound on the saving.

| Proof in the original construction | Body | Dependencies lost | Upper bound |
| --- | ---: | ---: | ---: |
| `IsLargeScale.exists_isAdmissibleData` | 25,153 | 299,406 | 324,559 |
| `exists_isSparse_of_ranks` | 5,269 | 142,988 | 148,257 |
| `exists_prime_log_mem_Icc_mul_star_eq` | 1,514 | 83,687 | 85,201 |
| `exists_mul_star_eq_prime` | 2,552 | 68,287 | 70,839 |
| `exists_prime_pair_norm` | 11,418 | 46,476 | 57,894 |
| `eq_of_add_mul_eq_of_sum_sq_eq` | 4,788 | 1,094 | 5,882 |

For example, the prime in the logarithm window needs an element with
that prime norm. Replacing the window proof could therefore eliminate
some of the same dependencies as changing its norm proof. Adding their
bounds double counts that work. Each replacement also has its own cost.

## Measure the result

[Direct.records](Direct.json) reaches 54,267,022 nodes in 125,310
declarations. It has the original statement and uses `propext`,
`Classical.choice` and `Quot.sound`. The [body paths](Direct-paths.json)
show how each of the [six saved Omega definitions](Direct.txt) contributes.
The comparison includes the rechecked callers and all dependencies of
the new argument.

## Reproduce

Run the [direct replay](../splitting/#replay) in Lean 4.35.0. Keep the
same shell at the Proofs root, including its `LEAN_PATH`, `root` and
`work`. Build the [walker](../../../../../tools/dependencies/#estimate-what-a-rewrite-can-save)
with the matching `leanc`. Run in Bash.

```bash
reports="$root/landmarks/riemann/construction/record/cost"
cp tools/dependencies/Closure.lean "$work/"
(cd "$work" && lean -j1 -DwarningAsError=true -c Closure.c Closure.lean &&
  leanc -O3 -o closure Closure.c)
mapfile -t candidates < "$reports/candidates.txt"
"$work/closure" "$work" Supply --opportunities New.eventually_exists_data \
  "${candidates[@]}" > "$work/opportunities.json"
cmp "$reports/opportunities.json" "$work/opportunities.json"
"$work/closure" "$work" Direct --compare New.eventually_exists_data Direct.records \
  > "$work/Direct.json"
cmp "$reports/Direct.json" "$work/Direct.json"
"$work/closure" "$work" Direct --audit Direct.records Transported "$reports/Direct.txt" \
  > "$work/Direct-paths.json"
cmp "$reports/Direct-paths.json" "$work/Direct-paths.json"
```

The scan measures potential savings. The comparison checks statement
equality and counts reachable nodes. The audit also checks the exact
set of saved definitions used through bodies alone. These measurements
read compiled declarations and do not replay them in a fresh kernel.
