import B2CBirthNormalR3b
import B2CCompactWindowStripR3
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.B2S Poincare4D
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
#print morseNorm
#check norm_le_morseNorm
#check PiLp.norm_apply_le
#check Pi.norm_le_iff_of_nonneg
#check ContinuousLinearEquiv.toContinuousLinearMap
#check ContinuousLinearMap.le_opNorm
#check PartialDiffeomorph.symm
#check PartialDiffeomorph.left_inv
#check IsCompact.tendsto_nhds_of_unique_mapClusterPt
#check IsCompact.exists_clusterPt
#check Function.uncurry
#check IsCompact.exists_isMaxOn
#check antitoneOn_of_deriv_nonpos
#check MonotoneOn
#check Finset.norm_sum_le
#check CappedBoundary.cappedChartedSpace
