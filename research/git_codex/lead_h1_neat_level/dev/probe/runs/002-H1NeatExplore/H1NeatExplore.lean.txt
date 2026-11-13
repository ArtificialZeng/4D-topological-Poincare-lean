import H1NeatPiece
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
#print ModelWithCorners.IsInteriorPoint
#print writtenInExtChartAt
#check fderivWithin_of_mem_nhds
#check IsLocalMin.comp_continuous
#check IsLocalMin.comp_continuousAt
#check ContinuousAt.isLocalMin_comp
#check extChartAt_to_eq
#check extChartAt_left_inv
#check mfderiv_eq_zero_of_not_mdifferentiableAt
#check Poincare4D.CappedBoundary.boundary_eq_ends
#check Poincare4D.ProperCobordism.continuous_bottom
#check Poincare4D.ProperCobordism.continuous_top
