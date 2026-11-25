import DifferentialGeometry.Topology.Homology.Relative.Basic
import DifferentialGeometry.Topology.Homology.Relative.PairVanishing
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.Relative.DeltaIso
import DifferentialGeometry.Topology.Homology.Coproduct
import Lean

open Lean

#print DifferentialGeometry.Topology.integralRelativeHomology
#print DifferentialGeometry.Topology.integralRelativeChains
#print DifferentialGeometry.Topology.integralSingularCoefficients
#print DifferentialGeometry.Topology.relHomologyVanishes

#eval show MetaM Unit from do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.contains 'i' && !n.isInternal && !n.isInternalDetail then
      if (s.splitOn "integralRelative").length > 1 || (s.splitOn "SingularPair").length > 1 && (s.splitOn "integral").length > 1 then
        let ty ← PrettyPrinter.ppExpr ci.type
        IO.println s!"  {n} : {ty}"
