import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set Filter Function Topology
open scoped ContDiff Manifold
#check ContDiff.fderiv
#check ContDiff.fderiv_right
#check contDiff_infty_iff_fderiv
#check Pi.sum_univ_single
#check Finset.sum_univ_smul_pi_single
#check ContinuousLinearMap.map_sum
#check IsCompact.exists_isMinOn
#check exists_open_between_and_isCompact_closure
#check exists_contMDiffMap_one_nhds_of_subset_interior
#check ContDiff.contDiffAt
#check ContDiff.clm_apply
#check norm_smul
#check ContDiffOn.inv₀
#check HasCompactSupport.of_isClosed_subset
