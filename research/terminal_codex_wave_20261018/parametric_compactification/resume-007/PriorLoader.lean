import ActualRegularSlabConsumer
import Init
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
