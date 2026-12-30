import Sharp

run_meta do
  liftM <| Receive.declare `Transported.joint_cost (include_str "proof.json")
