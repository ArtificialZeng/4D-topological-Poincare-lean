import PCJPrivateReuse4
import PCA2JunctionSmall
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `PCJPrivateReuse4 then
      let ns := env.header.moduleData[i]!.constNames
      logInfo m!"REUSE_PROBE_DECLARATIONS {ns.size}"
      for n in ns do
        let some ci := env.find? n | throwError "UNKNOWN_REUSE_PROBE {n}"
        logInfo m!"REUSE_DECL {n} theorem={ci.isTheorem} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        if let some v := ci.value? (allowOpaque := true) then
          logInfo m!"REUSE_PROOF_DEPENDENCIES {v.getUsedConstants}"
