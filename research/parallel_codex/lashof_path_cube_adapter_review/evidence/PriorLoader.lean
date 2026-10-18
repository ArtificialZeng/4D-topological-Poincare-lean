import Init
import RecenteredLocalAmbientExtension
import AmbientHomeomorphRestriction
import ParameterFibers
import TimeCoverAssembly
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sets.Opens
import LashofHandleContract
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
