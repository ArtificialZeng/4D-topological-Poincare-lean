import SameLowerAdjunction
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if (s.startsWith "DifferentialGeometry.Topology.adjunction" || s.startsWith "DifferentialGeometry.Topology.AdjunctionSpace" || s.startsWith "DifferentialGeometry.Topology.continuous_adjunction") && !n.isInternalDetail then
      let t ← liftTermElabM (Meta.ppExpr ci.type)
      liftIO <| IO.println s!"{n} : {t}"
