import I5XSublevelProvider
import DifferentialGeometry.Topology.Surface.Recognition.SublevelSmoothDisk

/-!
Waiting for the accepted object of `SublevelSmoothDisk`. The Euclidean
specialization adapter is compiled in `I5XSublevelProvider`.
-/
noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology.Surface
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport

theorem regularSublevelClosedCellLeaf_holds : regularSublevelClosedCellLeaf := by
  apply regularSublevelClosedCellLeaf_of_standardSublevelRecognition
  intro f hf d hd hK Y hY hpos φ hφ hφi hφK hφC
  exact exists_smooth_disk_of_sublevel (I := 𝓘(ℝ, Disk 2)) (s := 0) (s' := d)
    (by simp [Disk]) hf.continuous isOpen_univ hf.contMDiffOn hd hK (subset_univ _)
    isOpen_univ (subset_univ _) Y hY.contMDiffOn hpos hφ hφi hφK hφC

theorem innermostContourLeaf_holds : innermostContourLeaf :=
  innermostContourLeaf_of_regularSublevelDiskCarrier
    (regularSublevelDiskCarrierLeaf_of_regularSublevelClosedCell regularSublevelClosedCellLeaf_holds)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i5GeometryW_of_disk_approximation (R : OriginalRealization U)
    (hDisks : I5C.TransverseDiskApproximationLeaf U) : i5GeometryW R :=
  i5GeometryW_of_disk_approximation_and_regularSublevelClosedCell R hDisks regularSublevelClosedCellLeaf_holds

end Poincare4D.H1.Handle.I5X
