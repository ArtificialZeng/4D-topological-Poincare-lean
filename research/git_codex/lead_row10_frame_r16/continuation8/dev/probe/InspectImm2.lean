import DifferentialGeometry.Topology.Embedding.SliceChart
import Lean
#print Manifold.IsImmersionAtOfComplement
open Lean in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.map₁ do
    let s := n.toString
    if (s.startsWith "Manifold.IsImmersion" || s.startsWith "Manifold.isImmersion" ||
        s.startsWith "Manifold.IsSmoothEmbedding") && !n.isInternal then
      logInfo m!"{n}"
