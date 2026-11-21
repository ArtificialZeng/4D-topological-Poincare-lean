import DGPInterior
import DGPMarked
import DGPI5

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i3GeometryW_of_diskGeneralPosition_and_routing (R : OriginalRealization U)
    (hGP : DGP.DiskGeneralPosition U) (hRoute : AdmittedExchangeRoutingLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_remaining_three_leaves R
    (DGP.markedRelativeGeneralPosition_of_diskGeneralPosition hGP)
    (DGP.admittedInteriorGeneralPosition_of_diskGeneralPosition hGP) hRoute

end Poincare4D.H1.Handle.I3C
