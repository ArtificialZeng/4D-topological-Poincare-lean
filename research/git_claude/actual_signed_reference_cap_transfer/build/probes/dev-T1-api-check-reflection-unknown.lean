import OriginalReferenceRawTarget
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff
open Poincare4D.ActualSmoothMorseNormalProducts (E2 E3)
#check @reflection_sub
#check @ContMDiff.codRestrict_sphere
#check @contMDiffOn_iff_contDiffOn
#check @contMDiffAt_subtype_iff
#check @ContinuousLinearEquiv.equivOfInverse
#check @HasFDerivAt.unique
#check @contMDiff_subtype_val
#check @PartialDiffeomorph.contMDiffOn_toFun
#check @ContMDiffAt.comp
#check @contMDiffAt_iff_contDiffAt
#check @LinearIsometryEquiv.norm_map
example : DifferentialGeometry.Topology.CellBoundary 3 = ↥{x : E3 | ‖x‖ = 1} := rfl
