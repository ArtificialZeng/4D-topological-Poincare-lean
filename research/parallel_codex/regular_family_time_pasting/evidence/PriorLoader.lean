import Init
import RegularFamilyOperations
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 liftIO do
  for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
