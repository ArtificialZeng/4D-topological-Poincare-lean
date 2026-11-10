import OriginalAccumulatedCapFingerStepTarget
import AccumulatedRoomCore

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

def updatedState (X : Type) (s : CapFingerState X) (β : ℂ → X) (O Pnew : Set ℂ)
    (G : ℝ → ℂ → X) (p y : ℂ) (NP : Set (ℂ × ℂ)) (NI : Set X) : CapFingerState X :=
  { β := β, f := G 1, O := O, Pacc := s.Pacc ∪ Pnew, Removed := insert (p,y) s.Removed,
    addedPairs := s.addedPairs ∪ NP, addedImages := s.addedImages ∪ NI }

theorem cap_finger_state_update
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Fw : (ℂ → X) → Prop) (g β₀ d : ℂ → X) (R : ℝ)
    (S : CellBoundary 3 → X) (Qt : Set X) (s : CapFingerState X)
    (β : ℂ → X) (O Pnew A : Set ℂ) (G : ℝ → ℂ → X) (p y : ℂ)
    (NP : Set (ℂ × ℂ)) (NI : Set X)
    (hs : capFingerStateRead X Fw g β₀ d R S Qt s)
    (hc : capFingerStateRead X Fw g β₀ d R S Qt {s with β := β, O := O})
    (hg : Continuous g) (hf : Continuous s.f) (hG : ∀ t, Continuous (G t))
    (hNC : IsCompact Pnew) (hNA : Pnew ⊆ A) (hAB : A ⊆ ball (0 : ℂ) R) (hyN : y ∈ Pnew)
    (hZero : G 0 = s.f) (hFixed : ∀ t, EqOn (G t) s.f Pnewᶜ)
    (hProtected : ∀ t, Disjoint ((G t) '' Pnew) (g '' s.Pacc ∪ s.f '' s.Pacc))
    (hFront : Disjoint A (s.f ⁻¹' (β '' frontier complexLens)))
    (hDetour : ∀ z q, q ∈ g '' s.Pacc ∪ s.f '' s.Pacc → (β z = q ↔ s.β z = q))
    (hLens : ∀ x ∈ closedBall (0 : ℂ) R, ∀ z ∈ complexLens,
      G 1 x = β z ↔ x ∉ A ∧ s.f x = β z)
    (hDelete : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = G 1 q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = s.f q.2} \ {(p,y)})
    (hSelected : p ∈ interior complexLens ∧ y ∈ closedBall (0 : ℂ) R ∧ β p = s.f y)
    (hFw : Fw (G 1)) (hNP : NP.Finite) (hNI : NI.Finite)
    (hPairs : selfPairs (G 1) (closedBall (0 : ℂ) R) = selfPairs s.f (closedBall (0 : ℂ) R) ∪ NP)
    (hImages : doublePointImages (G 1) (closedBall (0 : ℂ) R) = doublePointImages s.f (closedBall (0 : ℂ) R) ∪ NI)
    (hPD : Disjoint NP (selfPairs s.f (closedBall (0 : ℂ) R)))
    (hID : Disjoint NI (doublePointImages s.f (closedBall (0 : ℂ) R)))
    (hContain : NI ⊆ (G 1) '' Pnew)
    (hTriples : selfTriples (G 1) (closedBall (0 : ℂ) R) = selfTriples s.f (closedBall (0 : ℂ) R))
    (hTrans : NativeSelfTransverse s.f (closedBall (0 : ℂ) R) → NativeSelfTransverse (G 1) (closedBall (0 : ℂ) R))
    (hValues : ∀ x q, q ∈ range S ∪ Qt → (G 1 x = q ↔ g x = q)) :
    capFingerStateRead X Fw g β₀ d R S Qt (updatedState X s β O Pnew G p y NP NI) ∧
    Disjoint Pnew s.Pacc ∧ (∀ t, EqOn (G t) g (s.Pacc ∪ Pnew)ᶜ) ∧
    EqOn (G 1) s.f s.Pacc ∧ EqOn s.f g Pnew ∧ (p,y) ∉ s.Removed := by
  classical
  have hSplit0 := hs
  obtain ⟨sFw,sO,sOC,sSupport,sOff,hSplit0_0⟩ := hSplit0
  obtain ⟨sSmooth,sRank,sInt,sColl,sValues,hSplit0_1⟩ := hSplit0_0
  obtain ⟨sGCap,sGSphere,sGFront,sPC,sPB,hSplit0_2⟩ := hSplit0_1
  obtain ⟨sFG,sRm,sRmFin,sLedger,sRoom,hSplit0_3⟩ := hSplit0_2
  obtain ⟨sSQt,sAPFin,sAIFin,sPairEq,sImgEq,hSplit0_4⟩ := hSplit0_3
  obtain ⟨sPD,sID,sContain,sTriples,sTrans⟩ := hSplit0_4
  have hSplit1 := hc
  obtain ⟨cFw,cO,cOC,cSupport,cOff,hSplit1_0⟩ := hSplit1
  obtain ⟨cSmooth,cRank,cInt,cColl,cValues,hSplit1_1⟩ := hSplit1_0
  obtain ⟨cGCap,cGSphere,cGFront,cPC,cPB,hSplit1_2⟩ := hSplit1_1
  obtain ⟨cFG,cRm,cRmFin,cLedger,cRoom,hSplit1_3⟩ := hSplit1_2
  obtain ⟨cSQt,cAPFin,cAIFin,cPairEq,cImgEq,hSplit1_4⟩ := hSplit1_3
  obtain ⟨cPD,cID,cContain,cTriples,cTrans⟩ := hSplit1_4
  have hSplit2 := ActualOriginalFingerAccumulatedRoom.accumulatedRoomTarget_holds X g s.f β₀ s.β β G R
      s.Pacc Pnew A s.Removed p y hg hf hG sPC sPB sFG sRm sRmFin cLedger hSelected
      sRoom hDetour hNC hNA hAB hyN hZero hFixed hProtected hFront hLens hDelete
  obtain ⟨nDisj,nOldFixed,nNewOld,nPC,nPB,hSplit2_0⟩ := hSplit2
  obtain ⟨nFixed,nObstacle,nBC,nWO,nRm,hSplit2_1⟩ := hSplit2_0
  obtain ⟨nRmFin,nNotRm,nLedger,nZ,nRoom,hSplit2_2⟩ := hSplit2_1
  obtain ⟨nFront,nImage,nFibre,nPreimage,nGerm,hSplit2_3⟩ := hSplit2_2
  have nBridge := hSplit2_3
  refine ⟨?_,nDisj,nFixed,nOldFixed,nNewOld,nNotRm⟩
  dsimp only [capFingerStateRead,updatedState]
  refine ⟨hFw,cO,cOC,cSupport,cOff,cSmooth,cRank,cInt,cColl,cValues,cGCap,cGSphere,
    cGFront,nPC,nPB,nFixed 1,nRm,nRmFin,nLedger,nRoom,hValues,sAPFin.union hNP,
    sAIFin.union hNI,?_,?_,?_,?_,?_,hTriples.trans sTriples,fun h => hTrans (sTrans h)⟩
  · rw [hPairs,sPairEq,union_assoc]
  · rw [hImages,sImgEq,union_assoc]
  · apply disjoint_union_left.mpr
    refine ⟨sPD,hPD.mono_right ?_⟩
    rw [sPairEq]
    exact subset_union_left
  · apply disjoint_union_left.mpr
    refine ⟨sID,hID.mono_right ?_⟩
    rw [sImgEq]
    exact subset_union_left
  · rintro q (hq | hq)
    · obtain ⟨x,hx,he⟩ := sContain hq
      exact ⟨x,Or.inl hx,(nOldFixed hx).trans he⟩
    · exact (image_mono subset_union_right) (hContain hq)

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
