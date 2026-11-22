import B2SNativeBirthState
import DifferentialGeometry.Topology.Morse.Rearrangement.Transversality
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import B2SLocalStatements
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let entries ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "dev/probe/objs/Circle-imports.json" (Json.arr entries).compress
  logInfo m!"Circle imports: {entries.size}"
