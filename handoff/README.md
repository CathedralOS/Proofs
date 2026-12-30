# Temporary Proofs handoff after PR #434

Work paused at [0f75c40](https://github.com/CathedralOS/Proofs/commit/0f75c40b0ad33a2307f88d452dd9046b834062d3).
This directory preserves the unfinished work across clean checkouts. Remove it
when the next maintainer has integrated or retired each draft. Start with
[AGENTS.md](../AGENTS.md) and the [proof catalogue](../README.md).

## What landed

* [The record construction](../landmarks/riemann/construction/record/#use-both-arguments)
  reaches eight saved Omega definitions in the original Lean 4.35 theorem
  without extra assumptions. [Direct splitting](../landmarks/riemann/construction/record/cost/)
  saved 24,938 nodes including imports. The scan covers 70 possible rewrites.
* [Both critical-line statements](../landmarks/riemann/conditional/) still require
  `Projection.Main` on the original records. Neither RH nor GRH is proved
  unconditionally here.
* [Poincaré](../landmarks/poincare/) reaches local smoothing of a single crease
  and of finitely many isolated radial singularities. General junctions and
  the global proof remain open.

## Recover the drafts

The source snapshots have a final `.txt` extension to keep them outside the
verified corpus. From the Proofs root, copy them into a fresh scratch directory.

```bash
mkdir -p .out
scratch=$(mktemp -d "$PWD/.out/handoff.XXXXXXXX")
for draft in handoff/*.txt; do
  file=$(basename "$draft" .txt)
  cp "$draft" "$scratch/$file"
done
git apply --check handoff/compactness.patch
```

### Two squares in the prime norm proof

Use the [combined replay](../landmarks/riemann/construction/record/#use-both-arguments)
to prepare `Combined`, `Receive` and `Rebuild` with Lean 4.35.0. Use the pinned
readable project at `72fead102f663d5c7a407964a13dc0cf9d977207`. Compile the drafts
in that replay directory with the same flags.

1. [Grid](Grid.lean.txt) compiled locally. It uses a collision modulo the
   prime to get two squares. [CallerProbe](CallerProbe.lean.txt) checked the
   three caller substitutions with the old two-squares theorem. Compile it
   separately from Grid because the two files declare the same name.
2. [GridRecord](GridRecord.lean.txt) is the unverified connection to
   `Grid.twoSquares`. For the saved version, concatenate [collision.omg](collision.omg.txt)
   with [the receiver envelope](../receiver/envelope.omg), emit Psi and
   extract `module/terms.json` using the [receiver](../receiver/).
   Check the wrong subtraction direction, factor and square-root mutations
   each fail with `ArgumentTypeMismatch` and produce no Psi.
3. Compile [ReplayGrid](ReplayGrid.lean.txt), then change GridRecord to import
   ReplayGrid and use `Grid.twoSquaresSaved`. Compare `Combined.records` with
   `Grid.records` using the [walker](../tools/dependencies/). Audit all eight
   existing saved definitions plus `Transported.grid_difference` and
   `Transported.grid_norm_zero` through bodies. The 70,839 nodes for
   `exists_mul_star_eq_prime` are an upper bound on savings in the original
   construction. No saving has been established for the grid replacement.

### Cancellation in the actual records

[Systems](Systems.lean.txt) attempts coefficient 44.01 for log B at least
10,000 under four estimates on a common system of forms. Those estimates
remain hypotheses. Run the [conditional replay](../landmarks/riemann/conditional/#replay)
for Conclusion. [Gram, Index and Forms](../landmarks/riemann/inequality/)
compiled under Lean 4.35. Use [cancel.omg](../landmarks/riemann/inequality/cancel.omg)
with the receiver envelope for `cancel/terms.json`.

The earlier scalar pilot had two type errors. In the upstream
`AdmissibleData.lean` line 178, `D.b` abbreviates `exp D.logB`. Rewriting by
`D.exp_logB` changes the goal to a cast of `D.natB`. Try removing the two
rewrites in Systems, then verify the application and its axioms.

### Poincaré compactness generator

[compactness.patch](compactness.patch) preserves the Omega port from the
isolated checkout based on `6fdf664`. It applies to the checkpoint above.
Use `git apply handoff/compactness.patch` in a clean worktree. The two
positive outputs matched the prior generator. The full batch timed out.
Verify all four positive and nine refusal cases in the focused batch
before publishing the replacement.

## Omega compiler

[Omega #30542](https://github.com/CathedralOS/Omega/pull/30542) is a draft
at `dd23a1975f11b6ef0ab51531ccc98aece6b57bb4`, based on `4f785a8a3d8f`.
It addresses an unchecked witness of the wrong generic proposition and
rejection of valid mixed binders. Follow Omega's worker and claim instructions.
Check the current base and claim status. Formatting, diff and check-rules
passed on that base.

Confirm the focused `partial_mathematics` tests passed. Preserve the new
binary, repeat the baseline cases under both `--check` and `--check --verify`,
and run focused Clippy. Use [the external qualification suite](../tools/qualification/)
with Lean 4.36 for the 200 proof-term probes and the definition cases.
Refresh the PR evidence and confirm admission on the exact head before merging.
Keep the pinned Proofs compiler unchanged. Related Omega issues include
#30501, #30505, #30520 and #30526.

## Optional local recovery

These paths belong to the paused machine. A fresh checkout can use the
linked replays and source snapshots above. Check for existing processes,
completed logs and free disk before restarting expensive builds.

* Under `/tmp/proofs-landing-1798609865615`, inspect
  `project/upstream/endpoint/clean-compile.log` for the duplicate build.
  Compare `endpoint/audit.json` there with `endpoint/names.txt` for the nine
  saved definitions. Check `local/records/` for combined paths, comparison
  and paired kernel replay outputs. Empty outputs are inconclusive.
* The upstream `lake build Main` log is `/tmp/lean-grh-resume-4rz0NBA7.log`.
  The manual import overlay is under `project/upstream/native-analytic`.
* Original grid scratch and mutation commands are in `.out/grid35/`.
  The focused compactness run used `/tmp/omega-insert.X80RFhiD/.out/compact/`.
* In Omega worker-1, check `target/proof-levels/rebased.log`, `pre.tsv`
  and `rebased.md`. For the external probes, the previous run directory
  was `Proofs/.out/proof-terms-60558667492669`.
