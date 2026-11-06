import NativeWhitneyTwistCorrectPrescribedTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (lens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs sphereDoubleImages)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistBox)
open ActualNativeWhitneyLowerTwistIsolation
  (lowerTwistOriginalSource lowerTwistDiskRoom lowerTwistClosedBox)
open ActualNativeWhitneyGlobalIntegerTwist (GlobalIntegerTwistData lowerTwistActualDisk)
open ActualNativeWhitneyTwistRelativeCoordinates (lowerTwistRelativePatchInterior)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase circleFrontier sameSourceDiskHomeo)
open ActualNormalQuotientBundle (NormalTotal)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured diskTrivialization integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualImmersionSelfPairs (doublePointImages)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

theorem nativeWhitneyTwistCorrectPrescribed_literal : nativeWhitneyTwistCorrectPrescribedTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j),
    Nonempty (CorrectedOriginalWhitneyData D)) := Iff.rfl

theorem nativeWhitneyTwistCorrectPrescribedFromPair_literal : nativeWhitneyTwistCorrectPrescribedFromPairTarget ↔ (
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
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
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j, Nonempty (CorrectedOriginalWhitneyData D)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed
#print axioms Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribed_literal
#print axioms Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedFromPair_literal
