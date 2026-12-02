import B2SLiteralLocalBirth
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts
import DifferentialGeometry.Topology.Morse.Rearrangement.DistinctValues
import DifferentialGeometry.Topology.Morse.ModelTransport
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let entries ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "dev/probe/objs/Birth-imports.json" (Json.arr entries).compress
  logInfo m!"Birth imports: {entries.size}"
