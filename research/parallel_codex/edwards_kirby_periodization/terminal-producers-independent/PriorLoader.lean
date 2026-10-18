import DifferentialGeometry.Topology.Homeomorph.RadialCompactification
import Init
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
