import ARCActualConnector
import ARCAssembly
import ARCEndpointPreparation
import H1I2Nov18Main
import HNFCFinal
import H1HandleReduceR2

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open ARCTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The original arc-site leaf from both audited geometric suppliers. -/
theorem arcSiteLeaf_holds : ArcSiteLeaf U :=
  arcSiteLeaf_of_connector_assembly connectorTarget_holds assemblyTarget_holds

/-- The weak I2 geometry on the supplied realization. -/
theorem i2GeometryW_holds (R : OriginalRealization U) : i2GeometryW R :=
  i2GeometryW_of_arc R arcSiteLeaf_holds

/-- The official non-vacuous I2 geometry on the same realization. -/
theorem i2GeometryR2_holds (R : OriginalRealization U) : i2GeometryR2 R :=
  improvementGeometry_mono (seqR2_of_seqW (handleNeatTargetR2_holds .attach) i2Allowed)
    (i2GeometryW_holds R)

end Poincare4D.H1.Handle.H1I2
