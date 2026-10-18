import DifferentialGeometry.Topology.Homeomorph.Alexander
import Init
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic
import OriginalLocalExtension
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
