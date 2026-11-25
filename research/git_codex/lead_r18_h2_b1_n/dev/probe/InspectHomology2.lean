import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.Relative.Coproduct
import DifferentialGeometry.Topology.Homology.Relative.ContractibleHomotopy
import DifferentialGeometry.Topology.Homology.Relative.Basic
import DifferentialGeometry.Topology.Homology.Relative.Map
import DifferentialGeometry.Topology.Homology.SingularPair
import DifferentialGeometry.Topology.Homology.Coproduct
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[
    `DifferentialGeometry.Topology.Homology.Relative.SingularExcision,
    `DifferentialGeometry.Topology.Homology.Relative.Coproduct,
    `DifferentialGeometry.Topology.Homology.Relative.ContractibleHomotopy,
    `DifferentialGeometry.Topology.Homology.Relative.Basic,
    `DifferentialGeometry.Topology.Homology.Relative.Map,
    `DifferentialGeometry.Topology.Homology.Coproduct
  ]
  for m in mods do
    if let some idx := env.header.moduleNames.idxOf? m then
      logInfo m!"=== {m} ==="
      for n in env.header.moduleData[idx]!.constNames do
        if !n.isInternal && !n.isInternalDetail then
          if let some ci := env.find? n then
            logInfo m!"  {n} : {ci.type}"
