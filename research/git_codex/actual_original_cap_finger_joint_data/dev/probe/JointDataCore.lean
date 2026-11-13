import JointMixedTarget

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



/-- Conditional on the two frozen residuals; R3 has been supplied internally. -/
theorem originalJointDataTarget_holds (hPrep : originalPairPreparationTarget)
    (hMixed : originalSelectedMixedPacket hPrep) : originalJointDataTarget := by
  intro T hT w v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R z₀
  let A := originalSelectedInputs hPrep T hT w
  let P := A.preparation
  let Z := selectedCorrection (ieSet T v) A.g R z₀ P
  refine ⟨A.F,A.g,A.witness,P.ι,P.S,P.s₀,P.E,P.i,P.j,Z.D,Z.C,
    ⟨P.sphere_smooth.continuous,P.mark⟩,?_,Z.exit⟩
  exact hMixed T hT w

end Poincare4D.ActualOriginalCapFingerJointData
