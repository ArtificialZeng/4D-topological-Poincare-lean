import DifferentialGeometry.Topology.Embedding.SliceChart
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import R10FPlacementFamily
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in #[`DifferentialGeometry.Topology.Embedding.SliceChart, `Poincare4D.ThreeStageSmoothAtlas] do
    let some idx := env.getModuleIdx? m | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    let names := data.constNames.filter fun n => !isPrivateName n && !n.isInternal
    logInfo m!"=== {m} ({names.size}) ==="
    for n in names do
      logInfo m!"  {n}"
