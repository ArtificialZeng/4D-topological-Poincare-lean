import NativeWhitneyTwistPrescribedTubeCore
import NativeWhitneyTwistCoordinateTubeCore
import NativeWhitneyTwistNormalFrameCore

set_option autoImplicit false
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistPrescribedTube
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistCoordinateTube (CorrectedWhitneyCoordinateTube nativeWhitneyTwistCoordinateTubeTarget_holds)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame nativeWhitneyTwistNormalFrameTarget_holds)

theorem nativeWhitneyTwistPrescribedTube_fromCorrection
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    {D : ProtectedOriginalSignedBoundaryData S g R E i j}
    (C : CorrectedOriginalWhitneyData D) :
    ∃ T : CorrectedWhitneyCoordinateTube C,
      ∃ F : WhitneyContinuousNormalFrame C.coordinates C.extension,
        Nonempty (CorrectedWhitneyPrescribedTube T F) := by
  obtain ⟨T⟩ := nativeWhitneyTwistCoordinateTubeTarget_holds X ι S g R E i j D C
  obtain ⟨F,_⟩ := nativeWhitneyTwistNormalFrameTarget_holds X ι S g R E i j D C
  exact ⟨T,F,nativeWhitneyTwistPrescribedTubeTarget_holds X ι S g R E i j D C T F⟩

end Poincare4D.ActualNativeWhitneyTwistPrescribedTube
#print axioms Poincare4D.ActualNativeWhitneyTwistPrescribedTube.nativeWhitneyTwistPrescribedTube_fromCorrection
