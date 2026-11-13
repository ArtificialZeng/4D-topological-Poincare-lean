import ThickenedPreparationTarget
import JointPreparationTarget
import OriginalWhitneyThickenedAtTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerJointData
open ActualOriginalCapFingerInitialState
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualCollarImmersionBridge (planeCoordinates)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient)
open CoreReembedding


open ActualOriginalResidualGroupLabels (selectedResidualWhiskerClause)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
def thickenedPreparationTarget : Prop :=
  ∀ (X J : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    0 < R → ContMDiff IPlane JFour ∞ g →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (ActualImmersionSelfPairs.doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    (∀ k, mu k = 1 ∨ mu k = -1) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inl k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = -mu k) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inr k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = mu k) →
    selectedResidualWhiskerClause S ⟨fun y : closedBall (0 : ℂ) R => g y.val,hg⟩
      E qUnit y0 hu mu sigmaUnit →
    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit →
    ∀ k : J, Nonempty (PairPreparation X g R (y0 : ℂ))

end Poincare4D.ActualOriginalCapFingerJointData
