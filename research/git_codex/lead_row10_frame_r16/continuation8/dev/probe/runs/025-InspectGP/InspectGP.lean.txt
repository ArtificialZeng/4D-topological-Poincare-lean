import DifferentialGeometry.Topology.Manifold.GeneralPosition.GeneralPosition
import DifferentialGeometry.Topology.Manifold.GeneralPosition.PushOff
import DifferentialGeometry.Topology.Manifold.GeneralPosition.HigherPushOff
import DifferentialGeometry.Topology.Manifold.MapPerturbation
import DifferentialGeometry.Topology.Manifold.TransversePerturbation
import DifferentialGeometry.Topology.Manifold.ChartSupportedExtension
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[
    `DifferentialGeometry.Topology.Manifold.GeneralPosition.GeneralPosition,
    `DifferentialGeometry.Topology.Manifold.GeneralPosition.PushOff,
    `DifferentialGeometry.Topology.Manifold.GeneralPosition.HigherPushOff,
    `DifferentialGeometry.Topology.Manifold.MapPerturbation,
    `DifferentialGeometry.Topology.Manifold.TransversePerturbation,
    `DifferentialGeometry.Topology.Manifold.ChartSupportedExtension,
    `DifferentialGeometry.Topology.Manifold.InteriorAtlas]
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    let names := data.constNames.filter fun n => !isPrivateName n && !n.isInternal
    logInfo m!"=== {m} ({names.size}) ==="
    for n in names do
      logInfo m!"  {n}"
