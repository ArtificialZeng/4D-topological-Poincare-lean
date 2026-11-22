import RGCNonVacuity
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let id := (env.getModuleIdx? `RGCActualBetaWitness).get!
  let names := env.header.moduleData[id.toNat]!.constNames
  for n in names do
    if ["rawChartCC_bounds", "collarRaw", "diskChartRet", "planeEmb", "betaCut", "excludedK"].any
        (fun s => n.toString.endsWith s) then
      logInfo m!"{n}"
