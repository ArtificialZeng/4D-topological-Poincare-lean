import I3CAudit6

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `I3CAudit6 | throwError "Missing audit module"
  let some m := env.header.moduleData[idx.toNat]? | throwError "Missing audit module data"
  for name in m.constNames do
    let some info := env.find? name | throwError "Missing audit helper {name}"
    if name.toString.endsWith "_unsafe_rec" || info.isPartial || info.isUnsafe then
      throwError "Rejected audit helper {name}"
  logInfo m!"Audit helper check passed for {m.constNames.size} declarations"
