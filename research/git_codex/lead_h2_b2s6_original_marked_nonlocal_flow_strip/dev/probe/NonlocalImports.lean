import B2SBornDeeperSliceAudit
import B2SOriginalOldFlowboxAudit
import B2SBornOldOutlet
import B2SBornFaceRead
import B2SBornExitTrapAudit
import B2SNativeBornRegularCylinderEmbedding
import B2SNativeBornAttachingCircle
import B2SNativeBirthState
import NativeGradientFlowModel
import NativeSmoothRegularFlow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import DifferentialGeometry.Topology.Manifold.InteriorChart
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let entries ← env.header.moduleNames.mapM fun name => do
    let file ← liftIO <| findOLean name
    pure <| Json.arr #[toJson name.toString, toJson file.toString]
  liftIO <| IO.FS.writeFile "dev/probe/objs/Nonlocal-imports.json" (Json.arr entries).compress
  logInfo m!"Nonlocal strip imports: {entries.size}"
