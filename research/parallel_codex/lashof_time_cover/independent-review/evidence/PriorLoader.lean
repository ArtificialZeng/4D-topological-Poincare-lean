import Init
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens
import FiniteParameterPasting
import Mathlib.Topology.Constructions
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
