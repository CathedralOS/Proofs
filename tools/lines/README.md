# Source lines for Omega scripts

Use [proof_lines](lines.omg) to check and rearrange bounded excerpts of
pinned sources. The [reflection benchmark](../../landmarks/riemann/reflection/sources/)
shows the [build dependency](../../landmarks/riemann/reflection/sources/build.omg)
and a batch of malformed inputs. Grant standard input, standard output
and process exit to the package.

1. Allocate N + 1 rows for N positive, with index zero unused.
2. Call `read` with N, then `finish` to require immediate EOF.
3. Use `expect` for exact anchor lines, including the final LF.
4. After all checks, emit inclusive ranges with `lines`.

Each row holds up to 192 bytes including the LF. NUL and CR are forbidden.
The reader exits with 65 for malformed data and 74 on a read error.
The calling script pins input and output digests separately. Anchors
alone do not protect arbitrary intervening edits.
