import GPLGlobalStatements
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Lean
#check @DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for (n,ci) in env.constants.toList do
  if n.toString.startsWith "DifferentialGeometry.Topology" then
   if let some v := ci.value? (allowOpaque := true) then
    for k in v.getUsedConstants do
     if k.toString.contains "continuous_if" || k.toString.contains "piecewise" || k.toString.contains "continuousOn_" then logInfo m!"{n}: {k}"
