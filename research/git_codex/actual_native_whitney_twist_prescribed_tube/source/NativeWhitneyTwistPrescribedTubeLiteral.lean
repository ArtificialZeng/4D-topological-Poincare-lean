import NativeWhitneyTwistPrescribedTubeTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistPrescribedTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal)

theorem nativeWhitneyTwistPrescribedTube_literal : nativeWhitneyTwistPrescribedTubeTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (T : CorrectedWhitneyCoordinateTube C)
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension),
    Nonempty (CorrectedWhitneyPrescribedTube T F)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistPrescribedTube
