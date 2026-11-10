import OriginalAccumulatedCapFingerIterationTarget
import CapFingerFiniteWalk

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedCapFingerStep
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

theorem originalAccumulatedCapFingerIterationTarget_holds : originalAccumulatedCapFingerIterationTarget := by
  classical
  intro hStep T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s n hs hn
  let V := capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt
  let M := fun c : CapFingerState (ieSet T v) =>
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ c.β q.1 = c.f q.2}
  let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
  let Edge := fun (a b : CapFingerState (ieSet T v)) (q : ℂ × ℂ) =>
    capFingerStepRead (ieSet T v) g R S Qt a b q.1 q.2
      (planeCoordinates.symm (upper t₀)) (D.Δ t₀)
  have ledger : ∀ c, V c → c.Removed ⊆ M₀ ∧ M c = M₀ \ c.Removed := by
    intro c hc
    have hParts0 := hc
    obtain ⟨sFw,sO,sOC,sSupport,sOff,hParts0_0⟩ := hParts0
    obtain ⟨sSmooth,sRank,sInt,sColl,sValues,hParts0_1⟩ := hParts0_0
    obtain ⟨sGCap,sGSphere,sGFront,sPC,sPB,hParts0_2⟩ := hParts0_1
    obtain ⟨sFG,sRm,sRmFin,sLedger,sRoom,hParts0_3⟩ := hParts0_2
    obtain ⟨sSQt,sAPFin,sAIFin,sPairEq,sImgEq,hParts0_4⟩ := hParts0_3
    obtain ⟨sPD,sID,sContain,sTriples,sTrans⟩ := hParts0_4
    exact ⟨sRm,sLedger⟩
  have fin : ∀ c, V c → (M c).Finite := by
    intro c hc
    rw [(ledger c hc).2]
    exact hHistory.2.2.1.subset sdiff_subset
  have step : ∀ c, V c → ∀ q ∈ M c, ∃ c', V c' ∧ Edge c c' q ∧
      (M c').ncard + 1 = (M c).ncard := by
    intro c hc q hq
    exact hStep T hT w F g hFg ι S s₀ E i j D C β₀ t₀
      hS hMark hHistory hTime hExitBall hExitUnique c hc q.1 q.2 hq
  obtain ⟨states,hzero,hvalid,hedges,hempty,hremoved⟩ :=
    FiniteIteration.finite_walk V M (fun c => c.Removed) M₀ Edge fin ledger step n s hs hn
  refine ⟨states,hzero,hvalid,?_,hempty,hremoved⟩
  intro k hk
  obtain ⟨q,hq,he,hcount⟩ := hedges k hk
  exact ⟨q.1,q.2,hq,he,hcount⟩

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
