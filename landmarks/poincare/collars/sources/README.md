# Routing the compact collar imports

[main.omg](main.omg) reads the 36 public `DifferentialGeometry`
imports of [27 pinned Lean files](../modules.txt) in build order.

* The closed ball and inverse function theorem use the checked
  `InteriorsSource` and `PoincareTransport` builds.
* Imports of the handle charts, retraction, partial diffeomorphism
  definitions and open subtypes keep their original paths.
* Other local dependencies refer to `CollarSource`.

The [replay](../#replay) passes the 2,703 import bytes to
[build.omg](build.omg) and uses GNU sed to put each of the 36
resulting lines back in place. The program checks the prefix, row
count and number of rewrites. It rejects an oversized line, a
non-import, a partial line and a shortened list with status 65.
Discard partial output on failure.

The [input](input.sha256) and [output](output.sha256) digests cover
the *whole* concatenated Lean sources, 252,900 bytes and 252,632 bytes
respectively. Both have 5,232 LF-terminated lines including 30 changed
imports. The caller checks both digests before any Lean compilation.
