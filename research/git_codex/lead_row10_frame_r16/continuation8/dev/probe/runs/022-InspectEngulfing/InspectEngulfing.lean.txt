import DifferentialGeometry.Topology.Engulfing.NewmanTheorem
import DifferentialGeometry.Topology.Engulfing.EngulfingSequence
import DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron
import DifferentialGeometry.Topology.Engulfing.Simplex.SimplexEngulfing
import DifferentialGeometry.Topology.Engulfing.Simplex.PartialChartEngulfing
import DifferentialGeometry.Topology.Engulfing.Simplex.AdjoinSimplex
import Poincare4D.FiniteKinkCoreGraph
import Poincare4D.FiniteKinkCoreTower
import Poincare4D.DumbbellBall
import Poincare4D.AutomaticSingleCell
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[
    `DifferentialGeometry.Topology.Engulfing.NewmanTheorem,
    `DifferentialGeometry.Topology.Engulfing.EngulfingSequence,
    `DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron,
    `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexEngulfing,
    `DifferentialGeometry.Topology.Engulfing.Simplex.PartialChartEngulfing,
    `DifferentialGeometry.Topology.Engulfing.Simplex.AdjoinSimplex,
    `Poincare4D.FiniteKinkCoreGraph,
    `Poincare4D.FiniteKinkCoreTower,
    `Poincare4D.DumbbellBall,
    `Poincare4D.AutomaticSingleCell]
  for m in mods do
    let some idx := env.getModuleIdx? m | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    let names := data.constNames.filter fun n => !isPrivateName n && !n.isInternal
    logInfo m!"=== {m} ({names.size}) ==="
    for n in names do
      logInfo m!"  {n}"
