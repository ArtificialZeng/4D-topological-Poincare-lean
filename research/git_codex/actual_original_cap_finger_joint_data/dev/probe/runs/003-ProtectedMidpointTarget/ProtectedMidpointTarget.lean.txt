import NativeWhitneySignedBoundaryProtectedRoomTarget
import InitialResidualTarget
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualOriginalCapFingerJointData
open ActualNativeWhitneySignedBoundaryProtectedRoom
open ActualOriginalCapFingerInitialState (initialExitPacket)
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane Lens lens diam upper BoundaryComparison)
open ActualOpenEdgeWhitney (VFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualNativeWhitneySignedEdgePaste (signedEdgeCorner signedEdgePaste)
open ActualWhitneyCircle (ClosedDisk)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualRetainedWhitneyLensFilling (retainedWhitneyCircleRead)
open ActualImmersionSelfPairs (selfPairs doublePointImages ActualPairInvolution NativeSelfTransverse)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualFiniteTripleExclusion (selfTriples)
open OriginalRawGenericWhitneyFilling (IsolatedDoublePointPacket)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier)
open ActualNormalQuotientBundle (NormalTotal)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (Punctured phase diskTrivialization)
open WhitneyBoundaryCircle (firstHalf secondHalf)

open ActualNativeWhitneyOriginalSignedBoundaryFromPair (OriginalSignedBoundaryFromPairData)
open ActualNativeWhitneyLowerTwistProtectedRoom (lowerTwistWholeSheetProtection protectedOriginalLowerTwistRoom)
open ActualNativeWhitneyMiddleEdgeRooms (sphereDoubleImages)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open ActualNativeWhitneyOriginalPairCollarJets (OriginalPairEdgeJetRead)
open ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCollarPaste (nativeEdgePatch)
open ActualWholeWhitneyBoundarySection (sameSourceDiskHomeo)
open ActualIntegerFramingObstruction (IntegerLoopData integerWinding)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)

def protectedMidpointTarget : Prop :=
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
    ∃ D : ProtectedOriginalSignedBoundaryData S g R E i j, initialExitPacket D

end Poincare4D.ActualOriginalCapFingerJointData
