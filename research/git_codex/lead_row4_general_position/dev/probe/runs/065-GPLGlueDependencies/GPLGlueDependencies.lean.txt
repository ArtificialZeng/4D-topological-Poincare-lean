import GPLPaste
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for i in [0:env.header.moduleNames.size] do
  if env.header.moduleNames[i]! == `DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension then
   for n in env.header.moduleData[i]!.constNames do
    if let some ci := env.find? n then
     if let some v := ci.value? (allowOpaque := true) then
      for k in v.getUsedConstants do
       if k.toString.contains "ontinuous" || k.toString.contains "piecewise" then logInfo m!"{n}: {k}"
