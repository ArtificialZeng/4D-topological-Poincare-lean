import NativeWhitneySpliceTerminalExtensionTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySpliceTerminalExtension
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero originalSpliceLeft originalSpliceMiddle originalSpliceRight)
open ActualNativeWhitneySmoothSpliceTransport
  (selectedOriginalSmoothSplice correctedSpliceDisk correctedSpliceLift correctedSmoothSpliceProperty)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)

theorem nativeWhitneySpliceTerminalExtensionTarget_exact :
    nativeWhitneySpliceTerminalExtensionTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D)
    (v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p))),
    correctedSmoothSpliceProperty C v → correctedSpliceTerminalExtension C v) := Iff.rfl

theorem nativeWhitneySpliceTerminalExtensionFromPairTarget_exact :
    nativeWhitneySpliceTerminalExtensionFromPairTarget ↔
  (∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) → (∀ z, JFour.IsInteriorPoint (S z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (spherePairs S).Finite → (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    matchedCircleWithBothThickeningsForPairProperty S g R E i j →
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ) →
    ∃ (D : ProtectedOriginalSignedBoundaryData S g R E i j) (C : CorrectedOriginalWhitneyData D),
      (∀ side : Bool, EndpointCornerDiskGerm D.G₀ D.β side D.η) ∧
      (∀ side : Bool, EndpointCornerDiskGerm D.G₁ D.β side D.η) ∧
      (∀ side : Bool, signedSpliceBlendNonzero D.β side D.η
        (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)) ∧
      ∃ v : ∀ p : Frontier, TangentSpace JFour (D.β (frontierBase p)),
        selectedOriginalSmoothSplice D v ∧ correctedSmoothSpliceProperty C v ∧
        correctedSpliceTerminalExtension C v) := Iff.rfl

end Poincare4D.ActualNativeWhitneySpliceTerminalExtension
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionTarget_exact
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionFromPairTarget_exact
