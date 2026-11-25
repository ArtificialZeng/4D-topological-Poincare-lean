import DifferentialGeometry.Topology.Homology.Relative
import DifferentialGeometry.Topology.Homology.SingularPair
import DifferentialGeometry.Topology.Homology.Relative.DeltaIso
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Reduced
import DifferentialGeometry.Topology.Homology.Coproduct
import Lean

open Lean

#print DifferentialGeometry.Topology.integralRelativeHomology
#print DifferentialGeometry.Topology.SingularPair.relativeHomology
#print DifferentialGeometry.Homology.relativeHomology

#eval show MetaM Unit from do
  let env ← getEnv
  for modName in [`DifferentialGeometry.Topology.Homology.Relative,
      `DifferentialGeometry.Topology.Homology.SingularPair,
      `DifferentialGeometry.Topology.Homology.Relative.DeltaIso,
      `DifferentialGeometry.Topology.Homology.Reduced] do
    IO.println s!"=== {modName} ==="
    if let some idx := env.getModuleIdx? modName then
      let mdata := env.header.moduleData[idx.toNat]!
      for n in mdata.constNames do
        if !n.isInternal && !n.isInternalDetail then
          if let some ci := env.find? n then
            let ty ← PrettyPrinter.ppExpr ci.type
            IO.println s!"  {n} : {ty}"
