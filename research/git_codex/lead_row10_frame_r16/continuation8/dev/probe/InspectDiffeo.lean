import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy
import DifferentialGeometry.Topology.Diffeomorph.Extension
import DifferentialGeometry.Topology.Diffeomorph.LocalFlowExtension
import DifferentialGeometry.Topology.Diffeomorph.Restriction
import DifferentialGeometry.Topology.Diffeomorph.TimeDependentFlow
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[
    `DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy,
    `DifferentialGeometry.Topology.Diffeomorph.Extension,
    `DifferentialGeometry.Topology.Diffeomorph.LocalFlowExtension,
    `DifferentialGeometry.Topology.Diffeomorph.Restriction,
    `DifferentialGeometry.Topology.Diffeomorph.TimeDependentFlow]
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    let names := data.constNames.filter fun n => !isPrivateName n && !n.isInternal
    logInfo m!"=== {m} ({names.size}) ==="
    for n in names do
      logInfo m!"  {n}"
