import OriginalQtCapFingerFullWitnessTarget
import OriginalQtProtectedCapFingerCore
import OriginalProtectedFingerWitnessTransferCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerFullWitness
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

/-- Full terminal witness for the SAME original protected cap finger output. -/
theorem originalQtCapFingerFullWitnessTarget_holds : originalQtCapFingerFullWitnessTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
    hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
    hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
    AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,
    hB₁S,hB₁Rank,U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁,
    hFront,hSelf,hMixedEq,hProtected,hCapGerm,hFinger⟩ :=
    ActualOriginalQtProtectedCapFinger.originalQtProtectedCapFingerTarget_holds
      T hT w F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
      hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
    AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,
    hB₁S,hB₁Rank,U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁,
    hFront,hSelf,hMixedEq,hProtected,hCapGerm,?_⟩
  obtain ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer,hMixedOriginal,hQtPreserve,hQtGerm⟩ := hFinger
  refine ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer,hMixedOriginal,hQtPreserve,hQtGerm,?_⟩
  have hAvoidQt : ∀ t : ℝ, Disjoint ((G t) '' Pmove) Qt := by
    intro t
    exact Set.disjoint_left.mpr (fun _ hx hqt => Set.disjoint_left.mp (hQ t).1 hx (Or.inr hqt))
  exact
    ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds
      T hT w F g hW G Pmove hMoveCompact (hMoveSource.trans haBall)
      hSmooth hZero hFixed hRankG hAvoidQt

end Poincare4D.ActualOriginalQtCapFingerFullWitness

#print axioms Poincare4D.ActualOriginalQtCapFingerFullWitness.originalQtCapFingerFullWitnessTarget_holds
