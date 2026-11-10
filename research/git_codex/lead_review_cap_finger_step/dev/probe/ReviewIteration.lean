import ReviewBase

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

-- Review-only instantiation of the abstract finite induction with the STEP AS HYPOTHESIS.
-- No proof of the geometric step target is given here.
theorem review_iteration_from_step : originalAccumulatedCapFingerIterationTarget := by
  classical
  intro hStep T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d
    hS hMark hHistory hTime hExitBall hExitUnique s n hs hn
  let V := capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt
  let M := CapStepReview.mixed (X := ieSet T v) R
  let Rmv := fun a : CapFingerState (ieSet T v) => a.Removed
  let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
  let Edge := fun (a b : CapFingerState (ieSet T v)) (q : ℂ × ℂ) =>
    capFingerStepRead (ieSet T v) g R S Qt a b q.1 q.2
      (planeCoordinates.symm (upper t₀)) (D.Δ t₀)
  have hfin : ∀ a, V a → (M a).Finite := by
    intro a ha
    exact (CapStepReview.finite_and_ledger _ _ _ _ _ _ _ _ _ hHistory ha).1
  have hledger : ∀ a, V a → Rmv a ⊆ M₀ ∧ M a = M₀ \ Rmv a := by
    intro a ha
    exact (CapStepReview.finite_and_ledger _ _ _ _ _ _ _ _ _ hHistory ha).2
  have hstep : ∀ a, V a → ∀ q ∈ M a, ∃ b, V b ∧ Edge a b q ∧
      (M b).ncard + 1 = (M a).ncard := by
    intro a ha q hq
    exact hStep T hT w F g hFg ι S s₀ E i j D C β₀ t₀
      hS hMark hHistory hTime hExitBall hExitUnique a ha q.1 q.2 hq
  obtain ⟨states,hzero,hvalid,hedges,hempty,hremoved⟩ :=
    CapStepReview.finite_walk V M Rmv M₀ Edge hfin hledger hstep n s hs hn
  refine ⟨states,hzero,hvalid,?_,hempty,hremoved⟩
  intro k hk
  obtain ⟨q,hq,he,hc⟩ := hedges k hk
  exact ⟨q.1,q.2,hq,he,hc⟩

-- Finite exact deletion justifies the numerical clause independently of geometry.
theorem review_ncard_delete {α : Type} (M : Set α) (hfin : M.Finite) (a : α) (ha : a ∈ M) :
    (M \ {a}).ncard + 1 = M.ncard := by
  have hp : 0 < M.ncard := (Set.ncard_pos hfin).mpr ⟨a,ha⟩
  rw [Set.ncard_sdiff_singleton_of_mem ha]
  omega

#print axioms review_iteration_from_step
#print axioms review_ncard_delete

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
