import Init
import Mathlib.Topology.Piecewise
import Mathlib.Topology.UnitInterval
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification
import RadialFixedExterior
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
