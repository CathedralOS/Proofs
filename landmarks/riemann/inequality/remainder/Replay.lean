import Covolume
import Receive

-- Install the receiver's nameless proof as a kernel-checked declaration.
run_meta do
  liftM <| Receive.declare `Transported.deduct (include_str "proof.json")
