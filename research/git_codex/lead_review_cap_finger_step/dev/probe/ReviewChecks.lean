import ReviewInduction
import OriginalAccumulatedCapFingerStepLiteral
import OriginalAccumulatedCapFingerIterationTarget

noncomputable section
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.CapStepReview
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)

def mixed {X : Type} (R : ℝ) (s : CapFingerState X) : Set (ℂ × ℂ) :=
  {q | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ s.β q.1 = s.f q.2}

-- This is the exact output-to-next-input implication, without constructing a finger.
theorem reentry {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (s s' : CapFingerState X)
    (p y e c : ℂ)
    (h : capFingerStateRead X Fw g β₀ d R S Qt s' ∧
      capFingerStepRead X g R S Qt s s' p y e c ∧
      (mixed R s').ncard + 1 = (mixed R s).ncard) :
    capFingerStateRead X Fw g β₀ d R S Qt s' := h.1

#print axioms reentry

theorem finite_and_ledger {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (s : CapFingerState X)
    (hh : capFingerHistoryRead X g β₀ R S)
    (hs : capFingerStateRead X Fw g β₀ d R S Qt s) :
    let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
      q.2 ∈ closedBall (0 : ℂ) R ∧ β₀ q.1 = g q.2}
    (mixed R s).Finite ∧ s.Removed ⊆ M₀ ∧ mixed R s = M₀ \ s.Removed := by
  rcases hs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsub,_,hledger,_⟩
  have hfin := hh.2.2.1
  refine ⟨?_,hsub,hledger⟩
  change {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
    q.2 ∈ closedBall (0 : ℂ) R ∧ s.β q.1 = s.f q.2}.Finite
  rw [hledger]
  exact hfin.subset Set.sdiff_subset

#print axioms finite_and_ledger

theorem literal_exact : originalAccumulatedCapFingerStepTarget ↔
    originalAccumulatedCapFingerStepFullLiteralTarget := Iff.rfl

theorem strict_decrease {X : Type} (R : ℝ) (s s' : CapFingerState X)
    (h : (mixed R s').ncard + 1 = (mixed R s).ncard) :
    (mixed R s').ncard < (mixed R s).ncard := by omega

#print axioms strict_decrease
#print axioms reentry
#print axioms finite_and_ledger
#print axioms literal_exact
end Poincare4D.CapStepReview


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
