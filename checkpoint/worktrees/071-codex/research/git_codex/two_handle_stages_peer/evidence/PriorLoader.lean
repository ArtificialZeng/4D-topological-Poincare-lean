import TwoHandleCollarRegions
import GoodPositionGluing
import Mathlib.Topology.Maps.Proper.Basic
import TwoHandleInitialPatch
import ParameterBaseChange
import CubeExtension
import RegularFamilyTimePasting
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
