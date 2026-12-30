import Callback
import Local

open Lean

run_meta do
  Lift.splitLocal ``LocalProof.image `Split.remove `Split.image
  Lift.splitLocal ``LocalProof.frame `Split.move `Split.frame
  let image ← Lift.moduleSource [⟨`Split.remove, "observe", true⟩, ⟨`Split.image, "recover_image", true⟩]
    (include_str "cancel.txt")
  let frame ← Lift.moduleSource [⟨`Split.move, "gram_right", true⟩, ⟨`Split.frame, "replace_frame", true⟩]
    (include_str "frame.txt")
  IO.println s!"cancel-source {(Json.str image).compress}"
  IO.println s!"frame-source {(Json.str frame).compress}"
