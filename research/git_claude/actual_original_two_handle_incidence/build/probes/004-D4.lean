import TwoHandleOverlapLeaves
import Composition
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if ((s.splitOn "collarLift").length > 1 || (s.splitOn "flow_lift_value").length > 1 || (s.splitOn "unionHomeomorph_cell").length > 1) && !n.isInternalDetail then
      let t ← liftTermElabM (Meta.ppExpr ci.type)
      liftIO <| IO.println s!"{n} : {t}\n"
