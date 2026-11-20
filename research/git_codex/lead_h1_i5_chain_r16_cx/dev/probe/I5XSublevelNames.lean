import I5XSublevelCarrier
import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel
open Set Metric Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold Gradient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
#check ContDiff.fderiv
#check ContDiff.continuous
#check isOpen_iff_mem_nhds
#check Metric.mem_nhds_iff
#check IsCompact.of_isClosed_subset
#check Continuous.isClosed_preimage
#check ContinuousLinearMap.contDiff
#check InnerProductSpace.toDual
#check InnerProductSpace.toDual_apply
#check InnerProductSpace.toDual_symm_apply
#check HasGradientAt.fderiv
#check gradient
#check gradient_eq
#check mfderiv_eq_fderiv
#check mvfderiv_eq_fderiv
#check manifoldSublevelChartedSpace
#check manifoldSublevelIsManifold
#check IsCriticalPointAt
#check Homeomorph.sets
#check Homeomorph.Set.image
#check Homeomorph.image
#check Homeomorph.subtype
#check Homeomorph.setCongr
