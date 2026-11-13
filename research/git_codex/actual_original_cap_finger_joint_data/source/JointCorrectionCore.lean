import JointPreparationTarget
import ProtectedMidpointCore
import NativeWhitneyTwistCorrectPrescribedMain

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



open ActualNativeWhitneyTwistCorrectPrescribed (nativeWhitneyTwistCorrectPrescribedTarget_holds)

theorem selectedCorrectionTarget_holds : selectedCorrectionTarget := by
  intro X _ _ _ _ g R z₀ P
  obtain ⟨D,hExit⟩ := protectedMidpointTarget_holds X P.ι P.oX P.S g R P.E P.i P.j P.μ
    P.radius_pos P.sphere_smooth P.cap_smooth P.sphere_rank P.sphere_interior
    P.cap_rank P.cap_interior P.sphere_finite P.cap_finite P.matched P.sign P.sign_i P.sign_j
  obtain ⟨C⟩ := nativeWhitneyTwistCorrectPrescribedTarget_holds X P.ι P.S g R P.E P.i P.j D
  exact ⟨⟨D,C,hExit⟩⟩

/-- ONE fixed correction selected from the proved same-D producer. -/
def selectedCorrection
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) (P : PairPreparation X g R z₀) : SelectedCorrection P :=
  Classical.choice (selectedCorrectionTarget_holds X g R z₀ P)

/-- ONE fixed original tuple from the explicit R1 preparation hypothesis. -/
def originalSelectedInputs (hPrep : originalPairPreparationTarget)
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    OriginalPairInputs T hT w := Classical.choice (hPrep T hT w)

end Poincare4D.ActualOriginalCapFingerJointData
