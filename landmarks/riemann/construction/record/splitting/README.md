# Constructing the records by direct splitting

[Direct.records](Direct.lean) proves the original
[existence theorem][source] for the actual number fields in the
readable edition. It uses the interval estimates and the choice of
primes from that proof. Once the primes are chosen it works directly
with ideals.

1. [Separate the windows](../../windows.omg) to ensure the chosen primes
   are distinct. The class group has fewer elements than there are
   windows.
2. [Split each prime](../../quadratic/) using divisibility of a norm.
   [Omega](../../quadratic/conjugate.omg) shows how divisibility of a
   product forces divisibility of the difference in the inert case.
   Its norm makes that impossible.
3. Find two left ideals with the same class. [Transport principality](../principal.omg)
   to a product across the two pairs. The product of the corresponding
   primes is the norm of an element.

Lean supplies the number theory, the class group collision and the
callers that assemble the records. [The generator](sources/main.omg)
joins the existing arguments at the three comments in the template.
The translated definitions have no axioms. The checker compares the
final statement with the upstream one and checks its three standard
Lean axioms. The analytic main inequality remains a separate obligation.

## Replay

Run the first Bash block in the [upstream replay](../supply/#replay)
from the Proofs root. Keep its work directory, environment and
`compile_record` function. This checks the principal product proof
used by both routes. Keep compiler logs outside each fresh source
directory because the pinned compiler hashes the package contents.

```bash
split="$root/landmarks/riemann/construction/record/splitting"
construction="$split/../.."
omega="$root/.omega/target/debug/omega"
for input in windows quadratic/conjugate; do
  dir="$work/${input##*/}"
  mkdir "$dir"
  cat "$construction/$input.omg" receiver/envelope.omg > "$dir/main.omg"
  (cd "$dir" && "$omega" --emit-psi proof.psi main.omg)
  receiver/target/debug/examples/definitions module "$dir/proof.psi" > "$dir/terms.json"
done
mkdir "$work/inputs" "$work/results"
{
  cat "$construction"/quadratic/{Split,Realize}.lean "$construction/Levels.lean"
  sed -n '310,331p' "$ref/src/New/Reduction/Data/Existence.lean"
  cat "$split/Direct.lean"
} > "$work/inputs/direct.stdin"
sed '241s/prime_pair_norm/prime_pair/' "$work/inputs/direct.stdin" > "$work/inputs/renamed.stdin"
head -c 10 "$work/inputs/direct.stdin" > "$work/inputs/truncated.stdin"
(cd "$split/sources" && "$omega" run --inputs "$work/inputs" --outputs "$work/results" build.omg)
printf 'case\ttermination\tdetail\ndirect\treturn\t\nrenamed\texit\t65\ntruncated\texit\t65\n' |
  cmp - "$work/results/results.tsv"
cp "$work/results/direct.stdout" "$work/Direct.lean"
(cd "$work" && sha256sum -c "$split/artifacts.sha256")
compile_record Direct
```

The pinned lines come from the [readable edition][source], copyright
2026 Anthropic, PBC, under [Apache 2.0][license]. See its [notice][notice].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean
[license]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE
[notice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE
