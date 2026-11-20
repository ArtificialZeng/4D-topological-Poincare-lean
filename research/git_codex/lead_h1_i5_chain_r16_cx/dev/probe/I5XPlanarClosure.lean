import I5XSublevelCarrier
import DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem smoothPlaneSchoenfliesLeaf_holds : smoothPlaneSchoenfliesLeaf := by
  intro γ hγ
  obtain ⟨Φ, hboundary, _, _⟩ := PlanarJordan.smooth_schoenflies hγ
  exact ⟨Φ, hboundary⟩

theorem regularSublevelDiskCarrierLeaf_holds : regularSublevelDiskCarrierLeaf :=
  regularSublevelDiskCarrierLeaf_of_smoothPlaneSchoenflies smoothPlaneSchoenfliesLeaf_holds

theorem innermostContourLeaf_holds : innermostContourLeaf :=
  innermostContourLeaf_of_regularSublevelDiskCarrier regularSublevelDiskCarrierLeaf_holds

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The planar carrier is supplied by the staged smooth Schoenflies theorem.
The disk-approximation input is shared with I3. -/
theorem i5GeometryW_of_disk_approximation (R : OriginalRealization U)
    (hDisks : I5C.TransverseDiskApproximationLeaf U) : i5GeometryW R :=
  i5GeometryW_of_disk_approximation_and_innermostContour R hDisks innermostContourLeaf_holds

end Poincare4D.H1.Handle.I5X
