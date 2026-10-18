import ActualCappedGlobalMorse
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `CappedGlobalMorse || env.header.moduleNames[idx.toNat]! == `ActualCappedGlobalMorse then
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
