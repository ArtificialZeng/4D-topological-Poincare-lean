import NativeWhitneyTwistNormalFrameTarget
import PrescribedFramedTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistCoordinateTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualIntegerFramingObstruction (diskTrivialization)

/-- Actual native thickening of the same corrected immersion, using the literal
smooth columns of the coordinates already chosen in its winding correction. -/
structure CorrectedWhitneyCoordinateTube {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    {D : ProtectedOriginalSignedBoundaryData S g R E i j}
    (C : CorrectedOriginalWhitneyData D) where
  room : Set ℂ
  room_open : IsOpen room
  lens_in_room : complexLens ⊆ room
  room_subset : room ⊆ C.coordinates.room.omega
  radius : ℝ
  radius_pos : 0 < radius
  map : ℂ × ℂ → X
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ map (room ×ˢ ball 0 radius)
  zero : ∀ z ∈ room, map (z,0) = lowerTwistActualDisk D.β C.Ψ C.δ C.m z
  zero_vertical : ∀ z ∈ room, ∀ w : ℂ,
    mfderiv (IPlane.prod IPlane) JFour map (z,0) (0,w) =
      w.re • C.coordinates.frame 0 z + w.im • C.coordinates.frame 1 z
  local_diffeomorph : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ map
    (room ×ˢ ball 0 radius)
  vertical_read : ∀ (z : complexLens) (w : ℂ),
    (diskTrivialization C.coordinates
      ⟨z,Submodule.Quotient.mk (mfderiv (IPlane.prod IPlane) JFour map (z,0) (0,w))⟩).2 = w

def nativeWhitneyTwistCoordinateTubeTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    Nonempty (CorrectedWhitneyCoordinateTube C)

end Poincare4D.ActualNativeWhitneyTwistCoordinateTube
#print axioms Poincare4D.ActualNativeWhitneyTwistCoordinateTube.nativeWhitneyTwistCoordinateTubeTarget
