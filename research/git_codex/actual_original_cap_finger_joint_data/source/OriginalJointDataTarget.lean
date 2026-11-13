import InitialStateAssemblyTarget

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


/-- Exact existence of one compatible original tuple, with R1–R3 on the SAME outputs. -/
def originalJointDataTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∃ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g ∧
    ∃ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
      initialMarkPacket S s₀ g z₀ ∧
      initialMixedPacket (ieSet T v) g (lowerTwistActualDisk D.β C.Ψ C.δ C.m) R S ∧
      initialExitPacket D

/-- Full original trajectory; its supplier below will retain explicitly named residual hypotheses. -/
def originalCapFingerIterationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let Qt := (ieMarkedChart T v hT (T.children 1 w).2).toPartialEquiv '' unitTorus
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∃ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g ∧
    ∃ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let s := emptyInitialState g d
    let n := ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ d q.1 = g q.2}).ncard
    initialMarkPacket S s₀ g z₀ ∧ initialMixedPacket (ieSet T v) g d R S ∧ initialExitPacket D ∧
    ∃ states : ℕ → CapFingerState (ieSet T v),
      states 0 = s ∧
      (∀ k ≤ n, capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g d d R S Qt (states k)) ∧
      (∀ k < n, ∃ p y : ℂ, (p,y) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (states k).β q.1 = (states k).f q.2} ∧
        capFingerStepRead (ieSet T v) g R S Qt (states k) (states (k+1)) p y
        (planeCoordinates.symm (upper (1/2))) (D.Δ (1/2)) ∧
        ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (states (k+1)).β q.1 = (states (k+1)).f q.2}).ncard + 1 =
          ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (states k).β q.1 = (states k).f q.2}).ncard) ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ (states n).β q.1 = (states n).f q.2} = ∅ ∧
      (states n).Removed = {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ d q.1 = g q.2}

end Poincare4D.ActualOriginalCapFingerJointData
