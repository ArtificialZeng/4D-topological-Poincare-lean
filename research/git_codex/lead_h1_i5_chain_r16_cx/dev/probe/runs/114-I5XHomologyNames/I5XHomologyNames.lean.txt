import I4CBridge
import I4XLocalCoreHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
open Lean Elab Command
open DifferentialGeometry.Topology
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun ns n _ =>
    let s := n.toString
    if (s.contains "Sphere" || s.contains "sphere") && s.contains "Homology" &&
      !s.contains "_private" && !s.contains "elim" then n :: ns else ns) []
  for n in (names.take 28).reverse do
    logInfo m!"{n}"
#check integralRelative_exact_relative
#check integralSingularHomology_subsingleton_of_contractible
#check integralSingularHomologyHomotopyEquiv
#check CategoryTheory.ConcreteCategory.isoOfBijective
#check LinearEquiv.toModuleIso
