import OriginalQtCapFingerSphereQtWindowTarget
import OriginalQtCapFingerSphereQtWindowArcAux
import OriginalQtCapFingerSphereQtWindowDetour
import OriginalQtCapFingerPuncturedRoomCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerSphereQtWindow
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualThirdCoreTrack (nativeCrossing)
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages NativeSelfTransverse)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding

/-- Keep the same original finger and construct a fresh current-cap arc for every surviving mixed pair. -/
theorem originalQtCapFingerSphereQtWindowTarget_holds : originalQtCapFingerSphereQtWindowTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  dsimp only
  intro F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
    hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
    hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
    hFrontOld hSelfOld hInteriorOld hMixedOldData hSCont hSphereFeet hNoTriple
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,hNext⟩ :=
    ActualOriginalQtCapFingerPuncturedRoom.originalQtCapFingerPuncturedRoomTarget_holds
      T hT w F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
      hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,?_⟩
  obtain ⟨a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,hNext⟩ := hNext
  refine ⟨a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,?_⟩
  obtain ⟨P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,hNext⟩ := hNext
  refine ⟨P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,?_⟩
  obtain ⟨Csrc,B,hCDef,hC,hCInt,hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hNext⟩ := hNext
  refine ⟨Csrc,B,hCDef,hC,hCInt,hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,?_⟩
  obtain ⟨hOpen,AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,hB₁S,hB₁Rank,hNext⟩ := hNext
  refine ⟨hOpen,AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,hB₁S,hB₁Rank,?_⟩
  obtain ⟨U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁,hFront,hSelf,hMixedEq,hProtected,hCapGerm,hNext⟩ := hNext
  refine ⟨U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁,hFront,hSelf,hMixedEq,hProtected,hCapGerm,?_⟩
  obtain ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,hMixedFinal,hNext⟩ := hNext
  refine ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,hMixedFinal,?_⟩
  obtain ⟨hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer,hNext⟩ := hNext
  refine ⟨hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer,?_⟩
  obtain ⟨hMixedOriginal,hQtPreserve,hQtGerm,hTerminalWitness,hSameChart,
    hRoomOpen,hFrontW,hSourceW,hImageW,hFiberW,hPreimageW,hGermW⟩ := hNext
  refine ⟨hMixedOriginal,hQtPreserve,hQtGerm,hTerminalWitness,hSameChart,
    hRoomOpen,hFrontW,hSourceW,hImageW,hFiberW,hPreimageW,hGermW,?_,?_⟩
  · intro z hz
    rw [hBOn 1 z hz]
    exact (((H 1).isLocalDiffeomorph (β z)).isInteriorPoint_iff (by simp)).mp
      (hInteriorOld z hz)
  · intro pNext yNext hpNext hyNext hNextEq
    have hCollision : ∀ z ∈ complexLens, ∀ x ∈ complexLens,
        B 1 z = B 1 x ↔ β z = β x := by
      intro z hz x hx
      rw [hBOn 1 z hz,hBOn 1 x hx]
      exact (H 1).injective.eq_iff
    have hSelfCur : (selfPairs (B 1) complexLens).Finite := by
      rw [hSelf]
      exact hSelfOld
    have hMixedCurOldCap :
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ B 1 q.1 = g q.2}.Finite := by
      rw [hMixedEq]
      exact hMixed
    have hRemovedHit : β p = g y := by
      obtain ⟨hγ₀,_,_,_,_,_,_,_,_,_,_,_,hStartHit,_⟩ := hArc
      rwa [hγ₀] at hStartHit
    obtain ⟨hyBall,γNext,hArcNext,hTrace,hCurrentStart,hCurrentExit,hCapIff,hCapImage,
      hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl,hFeetEq,hFsFinite,hEnhanced,hSphereFree⟩ :=
      sphere_safe_fresh_piping_arc_of_punctured_room (ieSet T v) ι S g R E iPair jPair D C
      β (B 1) G (O ∪ U) p y t₀ (g '' Pmove ∪ (G 1) '' Pmove)ᶜ pNext yNext
      hOUI hEq₁ hB₁S hB₁Rank hCollision hFrontOld hSelfCur hMixedCurOldCap
      hMixedOldData hp hyUnique hRemovedHit hMixedOriginal hCapGerm ht₀
      (ball_subset_closedBall hExit) hExitUnique hSourceW hFiberW hGermW
      hpNext hyNext hNextEq hSphereFeet hNoTriple
      (fun z q hq => hBFibre 1 z q (Or.inr hq))
    refine ⟨hyBall,γNext,hArcNext,hTrace,hCurrentStart,hCurrentExit,hCapIff,hCapImage,
      hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl,?_⟩
    have hInterior₁ : ∀ z ∈ complexLens, JFour.IsInteriorPoint (B 1 z) := by
      intro z hz
      rw [hBOn 1 z hz]
      exact (((H 1).isLocalDiffeomorph (β z)).isInteriorPoint_iff (by simp)).mp
        (hInteriorOld z hz)
    have hUnitCurrent : S s₀ = G 1 (originalDiskGluing T w (originalHit T w) : ℂ) :=
      (hSphere 1 s₀ _).mpr hUnit
    exact sphere_qt_tail_of_enhanced_arc T hT w F g ι S s₀ E iPair jPair D C β (B 1)
      G Pmove (O ∪ U) p y pNext yNext t₀ γNext hTerminalWitness
      hWitness.2.2.2.1.continuous hSCont hMoveCompact hUnitCurrent hOU hOUC hOUI hEq₁ hB₁S hB₁Rank
      hInterior₁ (interior_subset hp) hyNext (ball_subset_closedBall hExit) hFeetEq hFsFinite hEnhanced
      hSphereFree hTrace hCurrentStart hCurrentExit hCapIff hStartFibre hExitFibre hCurrentCompl
      hFrontW hSourceW hMixedOriginal hFiberW hGermW

end Poincare4D.ActualOriginalQtCapFingerSphereQtWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_holds
