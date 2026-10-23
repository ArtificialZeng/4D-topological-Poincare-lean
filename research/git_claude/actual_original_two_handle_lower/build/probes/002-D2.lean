import OriginalTwoHandleLowerTarget
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let s := n.toString
    let hit := (s.startsWith "DifferentialGeometry.Topology." && ((s.splitOn "djunction").length > 1) && ((s.splitOn "nj").length > 1 || (s.splitOn "eq").length > 1 || (s.splitOn "mbed").length > 1))
      || (s.startsWith "Poincare4D.AllStrataCommonCut.CutFamily." && !n.isInternalDetail)
      || (s.startsWith "Poincare4D.ActualPointwiseMarkedCrossing." && !n.isInternalDetail)
      || ((s.splitOn "ompactSpace").length > 1 && (s.splitOn "losedCell").length > 1)
    if hit && !n.isInternalDetail then
      let t ← liftTermElabM (Meta.ppExpr ci.type)
      liftIO <| IO.println s!"{n} : {t}\n"
