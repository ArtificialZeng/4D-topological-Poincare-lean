import B2SRadialAmbientVelocity
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let imports ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "objs/imports.json" (Json.arr imports).compress
  logInfo m!"Resolved {imports.size} imported modules"
