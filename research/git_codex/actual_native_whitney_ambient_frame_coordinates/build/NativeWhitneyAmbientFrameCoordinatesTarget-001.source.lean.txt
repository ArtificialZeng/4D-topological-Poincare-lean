import NativeWhitneyTwistPrescribedTubeTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame prescribedDiskCoordinate)
open ActualNativeWhitneyTwistPrescribedTube (prescribedTubeParameter)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- The same prescribed complex fiber coordinates extend to an actual ambient
open partial homeomorphism, keeping every base point of the closed lens. -/
def nativeWhitneyAmbientFrameCoordinatesTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (F : WhitneyContinuousNormalFrame C.coordinates C.extension),
    ∃ a : C(ℂ,ℂ), (∀ z : complexLens, a z = prescribedDiskCoordinate C.coordinates C.extension z) ∧
      ∃ O : Set ℂ, IsOpen O ∧ complexLens ⊆ O ∧ (∀ z ∈ O, a z ≠ 0) ∧
        ∃ H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
          H.source = O ×ˢ univ ∧ H.target = O ×ˢ univ ∧
          (∀ p : ℂ × ℂ, H p = (p.1,a p.1 * p.2)) ∧
          (∀ p : ℂ × ℂ, H.symm p = (p.1,p.2 / a p.1)) ∧
          ∀ p : complexLens × ℂ, H (p.1,p.2) = prescribedTubeParameter F p

end Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates
#print axioms Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates.nativeWhitneyAmbientFrameCoordinatesTarget
