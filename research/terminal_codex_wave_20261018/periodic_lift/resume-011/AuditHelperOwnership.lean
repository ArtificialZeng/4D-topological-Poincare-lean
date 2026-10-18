import IndependentFiniteCompositionAudit
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name,_) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index.toNat]! == `IndependentFiniteCompositionAudit then
        count := count+1
  unless count==0 do throwError "Unexpected compiled helper declarations"
  liftIO <| IO.println s!"HELPER_TOTAL\t{count}"
