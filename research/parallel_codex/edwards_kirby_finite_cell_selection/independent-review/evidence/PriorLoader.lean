import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBall
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
import DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision
import Init
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.List.NodupEquivFin
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
