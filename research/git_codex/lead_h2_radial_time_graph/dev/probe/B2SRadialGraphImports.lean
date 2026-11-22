import B2SSmallSliceChart
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let imports ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "objs/imports.json" (Json.arr imports).compress
  logInfo m!"Resolved {imports.size} imported modules"
