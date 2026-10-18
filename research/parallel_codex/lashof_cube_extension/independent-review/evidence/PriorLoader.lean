import Init
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sets.Opens
import UniformLocalTimeExtension
import TimeCoverAssembly
import OneParameterAmbientExtension
import ParametricNormalization
import CubeParameters
import TheoremCAdapter
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
