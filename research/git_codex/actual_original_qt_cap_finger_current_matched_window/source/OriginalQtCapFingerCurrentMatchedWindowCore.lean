import OriginalQtCapFingerCurrentMatchedWindowTarget
import OriginalQtCapFingerCurrentMatchedWindowAux
import OriginalQtCapFingerFreshArcCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow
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

/-- Retain the entire original finger and the SAME fresh arc, and construct its actual current matched window. -/
theorem originalQtCapFingerCurrentMatchedWindowTarget_holds : originalQtCapFingerCurrentMatchedWindowTarget := by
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
    hFrontOld hSelfOld hInteriorOld hMixedOldData
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,hNext⟩ :=
    ActualOriginalQtCapFingerFreshArc.originalQtCapFingerFreshArcTarget_holds
      T hT w F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
      hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
      hFrontOld hSelfOld hInteriorOld hMixedOldData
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
    hRoomOpen,hFrontW,hSourceW,hImageW,hFiberW,hPreimageW,hGermW,hInterior₁,hFresh⟩ := hNext
  refine ⟨hMixedOriginal,hQtPreserve,hQtGerm,hTerminalWitness,hSameChart,
    hRoomOpen,hFrontW,hSourceW,hImageW,hFiberW,hPreimageW,hGermW,hInterior₁,?_⟩
  intro pNext yNext hpNext hyNext hNextEq
  obtain ⟨hyBall,γNext,hArcNext,hTrace,hCurrentStart,hCurrentExit,hCapIff,hCapImage,
    hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl⟩ := hFresh pNext yNext hpNext hyNext hNextEq
  refine ⟨hyBall,γNext,hArcNext,hTrace,hCurrentStart,hCurrentExit,hCapIff,hCapImage,
    hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl,?_⟩
  have hgSmooth : ContMDiff IPlane JFour ∞ g := hWitness.2.2.2.1
  have hfSmooth : ContMDiff IPlane JFour ∞ (G 1) := hTerminalWitness.2.2.2.1
  have hMixedCurrent :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ B 1 q.1 = G 1 q.2}.Finite := by
    rw [hMixedOriginal]
    exact hMixed.subset sdiff_subset
  have hHistoricalStart : B 1 (γNext 0) = g yNext := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hStartRead,_⟩ := hArcNext
    exact hStartRead
  have hStartGerm : (G 1) =ᶠ[𝓝 yNext] g :=
    hOldGerm 0 ⟨le_rfl,zero_le_one⟩ yNext hHistoricalStart.symm 1
  exact current_matched_window_of_fresh_arc (ieSet T v) ι S g R E iPair jPair D C
    (B 1) (G 1) (O ∪ U) Pmove aCap pNext yNext t₀ {p} γNext
    hOUI hEq₁ hB₁S hB₁Rank hInterior₁ hgSmooth.continuous hfSmooth
    (hRankG 1 yNext hyNext).1 hMoveCompact hMoveSource haFront (hFixed 1)
    hMixedCurrent hpNext hyBall hExit ht₀ hArcNext hTrace hCurrentStart hCurrentExit
    hCapIff hStartFibre hExitFibre hStartGerm hCurrentCompl

end Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.originalQtCapFingerCurrentMatchedWindowTarget_holds
