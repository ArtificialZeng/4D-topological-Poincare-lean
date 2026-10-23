import SameLowerAdjunction
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if (s.startsWith "DifferentialGeometry.Topology.adjunction" || s.startsWith "DifferentialGeometry.Topology.AdjunctionSpace") && !n.isInternalDetail then
      liftIO <| IO.println s!"{n} : {← liftCoreM (Lean.PrettyPrinter.ppExpr ci.type |>.run' {} {} |> fun x => pure (toString (← Meta.MetaM.run' (Lean.PrettyPrinter.ppExpr ci.type))))}"
