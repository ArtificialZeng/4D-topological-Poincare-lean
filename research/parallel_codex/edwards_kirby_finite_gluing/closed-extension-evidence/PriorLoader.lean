import Init
import DifferentialGeometry.Topology.Homeomorph.ExtensionByIdentity
import Mathlib.Topology.Constructions.SumProd
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
