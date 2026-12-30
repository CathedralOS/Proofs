-- Only traverse bodies in this file and the locally built atlas modules.
-- The first visit to a declaration gives a shortest path by number of edges.
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut queue := #[[``Poincare.from_atlas]]
  let mut i := 0
  while h : i < queue.size do
    let path := queue[i]
    i := i + 1
    let some n := path.head? | throwError "Empty path"
    if seen.contains n then continue
    seen := seen.insert n
    if let some idx := env.getModuleIdxFor? n then
      unless (`PoincareAtlas).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if (`Transported).isPrefixOf n then
      IO.println ("Omega path " ++ String.intercalate " -> " (path.reverse.map Name.toString))
    let some body := (← getConstInfo n).value? (allowOpaque := true) | continue
    for next in body.getUsedConstants do
      unless seen.contains next do queue := queue.push (next :: path)
