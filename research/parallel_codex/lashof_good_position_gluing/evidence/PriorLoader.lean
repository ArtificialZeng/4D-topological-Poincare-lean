import Init
import LashofHandleContract
import ParameterFibers
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
