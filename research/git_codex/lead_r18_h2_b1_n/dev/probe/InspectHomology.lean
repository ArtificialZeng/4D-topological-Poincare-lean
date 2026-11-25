import DifferentialGeometry.Topology.Homology.Relative.Excision
import DifferentialGeometry.Topology.Homology.Relative.DisjointExcision
import DifferentialGeometry.Topology.Homology.Relative.PairVanishing
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Relative.Basic
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.Punctures.DiskExcision
import DifferentialGeometry.Topology.Homology.Punctures.DiskComplement
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[
    `DifferentialGeometry.Topology.Homology.Relative.Excision,
    `DifferentialGeometry.Topology.Homology.Relative.DisjointExcision,
    `DifferentialGeometry.Topology.Homology.Relative.PairVanishing,
    `DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance,
    `DifferentialGeometry.Topology.Homology.Punctures.DiskExcision,
    `DifferentialGeometry.Topology.Homology.Punctures.DiskComplement,
    `DifferentialGeometry.Topology.FundamentalGroup.Sphere
  ]
  for m in mods do
    if let some idx := env.header.moduleNames.idxOf? m then
      logInfo m!"=== {m} ==="
      for n in env.header.moduleData[idx]!.constNames do
        if !n.isInternal && !n.isInternalDetail then
          if let some ci := env.find? n then
            logInfo m!"  {n} : {ci.type}"
