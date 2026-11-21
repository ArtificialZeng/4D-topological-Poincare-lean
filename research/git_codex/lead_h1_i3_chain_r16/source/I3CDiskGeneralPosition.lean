import DGPConclusion
import I3CSharedDGP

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

theorem markedRelativeGeneralPosition_holds : MarkedRelativeGeneralPosition U :=
  DGP.markedRelativeGeneralPosition_of_diskGeneralPosition DGP.diskGeneralPosition_holds

theorem admittedInteriorGeneralPosition_holds : AdmittedInteriorGeneralPosition U :=
  DGP.admittedInteriorGeneralPosition_of_diskGeneralPosition DGP.diskGeneralPosition_holds

theorem i3GeometryW_of_exchangeRouting (R : OriginalRealization U)
    (hRoute : AdmittedExchangeRoutingLeaf R) : i3GeometryW R :=
  i3GeometryW_of_remaining_three_leaves R markedRelativeGeneralPosition_holds
    admittedInteriorGeneralPosition_holds hRoute

theorem transverseDiskApproximationLeaf_of_generatorCollars (h : DGP.I5GeneratorCollarLeaf U) :
    I5C.TransverseDiskApproximationLeaf U :=
  DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition DGP.diskGeneralPosition_holds h

end Poincare4D.H1.Handle.I3C
