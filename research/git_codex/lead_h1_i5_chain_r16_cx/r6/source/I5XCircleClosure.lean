import I5XCircleFamily
import DGPConclusion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i5GeneratorCollarLeaf_holds : DGP.I5GeneratorCollarLeaf U :=
  i5GeneratorCollarLeaf_of_interiorMarkedCircleApproximation
    (i5InteriorMarkedCircleApproximation_of_germs i5InteriorCircleGermApproximationLeaf_holds)

theorem transverseDiskApproximationLeaf_holds : I5C.TransverseDiskApproximationLeaf U :=
  DGP.transverseDiskApproximationLeaf_of_diskGeneralPosition
    DGP.diskGeneralPosition_holds i5GeneratorCollarLeaf_holds

theorem i5GeometryW_holds (R : OriginalRealization U) : i5GeometryW R :=
  i5GeometryW_of_diskGeneralPosition_and_circleGerms R DGP.diskGeneralPosition_holds
    i5InteriorCircleGermApproximationLeaf_holds

end Poincare4D.H1.Handle.I5X
