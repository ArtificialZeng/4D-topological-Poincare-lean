import OriginalQtProtectedSecondCapFingerTarget
import OriginalQtCapFingerSphereQtWindowCore
import OriginalQtProtectedSecondCapFingerMatch
import OriginalQtProtectedSecondCapFingerMoveNative
import OriginalQtProtectedSecondCapFingerWitness
import OriginalQtProtectedSecondCapFingerPreservation

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedSecondCapFinger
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
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

/-- A second cap finger in the exact supplied sphere/torus-safe chart, retaining the entire original construction. -/
theorem originalQtProtectedSecondCapFingerTarget_holds : originalQtProtectedSecondCapFingerTarget := by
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
    ActualOriginalQtCapFingerSphereQtWindow.originalQtCapFingerSphereQtWindowTarget_holds
      T hT w F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
      hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
      hFrontOld hSelfOld hInteriorOld hMixedOldData hSCont hSphereFeet hNoTriple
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
    hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl,hSphereTail⟩ :=
    hFresh pNext yNext hpNext hyNext hNextEq
  refine ⟨hyBall,γNext,hArcNext,hTrace,hCurrentStart,hCurrentExit,hCapIff,hCapImage,
    hStartFibre,hExitFibre,hOldFibre,hOldGerm,hCurrentCompl,?_⟩
  obtain ⟨hFeetEq,hFsFinite,hEnhanced,hSphereDisj,hQCompact,hQComplement,hQDisj,
    Tarc,rArc,hTube₂,As,hAs,hAsI,hAsSource,hAsTarget,hAsSafe,hAsWSafe,hAsAxis,hAsGerm,
    hFullCurrent,hQtCap₂,hQtSphere₂,qT₂,hq₂,hqRange₂,hNext⟩ := hSphereTail
  refine ⟨hFeetEq,hFsFinite,hEnhanced,hSphereDisj,hQCompact,hQComplement,hQDisj,
    Tarc,rArc,hTube₂,As,hAs,hAsI,hAsSource,hAsTarget,hAsSafe,hAsWSafe,hAsAxis,hAsGerm,
    hFullCurrent,hQtCap₂,hQtSphere₂,qT₂,hq₂,hqRange₂,?_⟩
  obtain ⟨a₂,b₂,δ₂,ha₂,hab₂,hb₂,hδ₂,hEnds₂,hRoom₂,hRoomC₂,hRoomD₂,hNext⟩ := hNext
  refine ⟨a₂,b₂,δ₂,ha₂,hab₂,hb₂,hδ₂,hEnds₂,hRoom₂,hRoomC₂,hRoomD₂,?_⟩
  obtain ⟨P₂,Φ₂,H₂,hPC₂,hPRoom₂,hPEnd₂,hΦ₂,hΦI₂,hΦ0₂,hFix₂,hMaps₂,hFirst₂,
    hH₂,hHI₂,hH0₂,hFormula₂,hIFormula₂,hConjugate₂,hPhysicalC₂,hPhysicalSafe₂,
    hPhysicalD₂,hOutside₂,hGerms₂,hEndFixed₂,hFinal₂,hNext⟩ := hNext
  refine ⟨P₂,Φ₂,H₂,hPC₂,hPRoom₂,hPEnd₂,hΦ₂,hΦI₂,hΦ0₂,hFix₂,hMaps₂,hFirst₂,
    hH₂,hHI₂,hH0₂,hFormula₂,hIFormula₂,hConjugate₂,hPhysicalC₂,hPhysicalSafe₂,
    hPhysicalD₂,hOutside₂,hGerms₂,hEndFixed₂,hFinal₂,?_⟩
  obtain ⟨Csrc₂,B₂,hCDef₂,hC₂,hCInt₂,hB₂,hBS₂,hBSAll₂,hB0₂,hBOn₂,hBOff₂,hBOutside₂,
    hBFibre₂,hBGerm₂,hBEnds₂,hBArc₂,hBQt₂,hQtC₂,hNext⟩ := hNext
  refine ⟨Csrc₂,B₂,hCDef₂,hC₂,hCInt₂,hB₂,hBS₂,hBSAll₂,hB0₂,hBOn₂,hBOff₂,hBOutside₂,
    hBFibre₂,hBGerm₂,hBEnds₂,hBArc₂,hBQt₂,hQtC₂,?_⟩
  obtain ⟨hOpen₂,A₂,hA₂,hApostSource,hA₂Source,hA₂Target,hA₂F,hA₂I,hA₂Q,hA₂W,hA₂Axis,
    hB₂Smooth,hB₂Rank,hO₂exist,hB₂Front,hSelf₂,hMixed₂,hProtected₂,hCapGerm₂,hTransport⟩ := hNext
  obtain ⟨U₂,hU₂,hCU₂,hUC₂,hUI₂,hO₂,hOC₂,hOI₂,hEq₂⟩ := hO₂exist
  refine ⟨hOpen₂,A₂,hA₂,hApostSource,hA₂Source,hA₂Target,hA₂F,hA₂I,hA₂Q,hA₂W,hA₂Axis,
    hB₂Smooth,hB₂Rank,U₂,hU₂,hCU₂,hUC₂,hUI₂,hO₂,hOC₂,hOI₂,hEq₂,
    hB₂Front,hSelf₂,hMixed₂,hProtected₂,hCapGerm₂,hTransport,?_⟩
  let f := G 1
  let β₂ := B₂ 1
  let O₂ := (O ∪ U) ∪ U₂
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  let Qw := g '' Pmove ∪ f '' Pmove
  let W := Qwᶜ
  let Qstar := Qw ∪ range S
  let Q₂ := Qstar ∪ Qt
  let W₂ := W ∩ (range S)ᶜ ∩ Qtᶜ
  have hFrontImage : β₂ '' frontier complexLens = (B 1) '' frontier complexLens := by
    apply Set.image_congr
    intro z hz
    exact (hB₂Front z hz).eq_of_nhds
  have hHistoricalFront : Disjoint aCap.source (g ⁻¹' (β₂ '' frontier complexLens)) := by
    rw [hFrontImage]
    exact haFront
  obtain ⟨hTerminalArc,_hInterior₂,_hTrace₂,_hBridge₂,_hHistoricalFibre₂,_hHistoricalGerm₂,
    _hWRead₂,_hFrontW₂,_hSourceW₂,_hImageW₂,hDelete₂,hStartAt₂,hStart₂,hExit₂,
    hCapIff₂,_hCapImage₂,hStartFibre₂,hExitFibre₂,_hOldFibre₂,hOldGerm₂,hCompl₂⟩ := hTransport
  have hStartOld : β₂ (γNext 0) = g yNext := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hRead,_⟩ := hTerminalArc
    exact hRead
  have hStartGerm : f =ᶠ[𝓝 yNext] g :=
    hOldGerm₂ 0 ⟨le_rfl,zero_le_one⟩ yNext hStartOld.symm 1
  have hfSmooth : ContMDiff IPlane JFour ∞ f := hTerminalWitness.2.2.2.1
  have hMixedCurrent :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2}.Finite := by
    rw [hDelete₂]
    exact hMixed.subset sdiff_subset
  obtain ⟨c,σ,V,dLens,hc,hσSmooth,hV,hVσ,hAxisV,hσγ,hσEdge,hSide,hDSource,hDTarget,hDForward,hDInverse,
    Ψ,hΨ₀,hΨy,hΨInv,hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,
    L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,
    a',b',Ewin,hES,hET,hEW,hEQ,hEF,hEI,hATarget,hBTarget,haCenter₂,hbCenter₂,
    haBall₂,hbBall₂,habCap₂,haFront₂,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart₂,hbExit₂,hEStrip,hLensE⟩ :=
    second_matched_window_of_supplied_A₂ (ieSet T v) ι S g R E iPair jPair D C β₂ f O₂ Pmove
      aCap pNext yNext t₀ _ γNext A₂ Q₂ W₂ hOI₂ hEq₂ hB₂Smooth hB₂Rank hfSmooth
      (hRankG 1 yNext hyNext).1 hMoveCompact hMoveSource hHistoricalFront (hFixed 1)
      hMixedCurrent hpNext hyBall hExit ht₀ hTerminalArc hStart₂ hExit₂ hCapIff₂ hStartFibre₂ hExitFibre₂
      hStartGerm hCompl₂ hA₂Q hA₂W (fun t ht => ⟨(hA₂Axis t ht).1,(hA₂Axis t ht).2.1⟩)
  refine ⟨c,σ,V,dLens,hc,hσSmooth,hV,hVσ,hAxisV,hσγ,hσEdge,hSide,hDSource,hDTarget,hDForward,hDInverse,
    Ψ,hΨ₀,hΨy,hΨInv,hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,
    L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,
    a',b',Ewin,hES,hET,hEW,hEQ,hEF,hEI,hATarget,hBTarget,haCenter₂,hbCenter₂,
    haBall₂,hbBall₂,habCap₂,haFront₂,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart₂,hbExit₂,hEStrip,hLensE,?_⟩
  have hySource : yNext ∈ a'.source := by
    rw [← haCenter₂]
    exact a'.map_target hATarget
  have hLensRead₂ : ∀ z ∈ complexLens, β₂ z ∈ Ewin.target →
      ∃ u : ℂ, (u,0) ∈ Ewin.source ∧ u.re ≤ 1 ∧ β₂ z = Ewin (u,0) := by
    intro z hz hzE
    obtain ⟨_,u,_,huRe,_,huSource,huRead⟩ := hLensE z hz hzE
    exact ⟨u,huSource,huRe,huRead⟩
  obtain ⟨Rsrc₂,r₂,hr₂,Pmove₂,Hcap₂,hRsrc₂,hRadius₂,hrOne₂,hBall₂,hMoveTube₂,
    hMoveSet₂,hMoveCompact₂,hMoveSource₂,hSmooth₂,hZero₂,hFixed₂,hRank₂,hMove₂,hFinalG₂,hLens₂,
    hMixedFinal₂,hQProtect₂,
    huPlus₂,huMinus₂,hvPlus₂,hvMinus₂,huu₂,huvPP₂,huvPM₂,huvMP₂,huvMM₂,hvv₂,hqq₂,
    hFPlus₂,hEPlus₂,hFMinus₂,hEMinus₂,hFiberPlus₂,hFiberMinus₂,hPairs₂,hImages₂,
    hPairsDisjoint₂,hImagesDisjoint₂,hTriples₂,hPairsFinite₂,hImagesFinite₂,hNoTriples₂,
    hqPlus₂,hqMinus₂,hReadPlus₂,hReadMinus₂,hNew₂,hSigns₂,hTransfer₂⟩ :=
    actual_second_cap_finger_native (ieSet T v) R f hfSmooth
      (fun x hx => (hRankG 1 x hx).1) (fun x hx => (hRankG 1 x hx).2)
      a' b' hATarget hBTarget haBall₂ hbBall₂ habCap₂ Ewin (fun t ht => (hEAxis t ht).1)
      hCover haStart₂ hbExit₂ β₂ pNext yNext Q₂ hLensRead₂ hpNext ⟨hySource,hyNext⟩ hStartAt₂ hOnly hEQ
  have hSurvives : (pNext,yNext) ∈
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} :=
    ⟨hpNext,hyNext,hStartAt₂⟩
  rw [hDelete₂] at hSurvives
  have hDifferent : (pNext,yNext) ≠ (p,y) := hSurvives.2
  have hBothDeleted :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = Hcap₂ 1 q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y), (pNext,yNext)} := by
    rw [hMixedFinal₂,hDelete₂]
    ext q
    simp only [Set.mem_sdiff,mem_singleton_iff,mem_insert_iff]
    constructor
    · rintro ⟨⟨hOld,hFirst⟩,hSecond⟩
      exact ⟨hOld,fun h => h.elim hFirst hSecond⟩
    · rintro ⟨hOld,hNeither⟩
      exact ⟨⟨hOld,fun h => hNeither (Or.inl h)⟩,fun h => hNeither (Or.inr h)⟩
  refine ⟨Rsrc₂,r₂,hr₂,Pmove₂,Hcap₂,hRsrc₂,hRadius₂,hrOne₂,hBall₂,hMoveTube₂,
    hMoveSet₂,hMoveCompact₂,hMoveSource₂,hSmooth₂,hZero₂,hFixed₂,hRank₂,hMove₂,hFinalG₂,hLens₂,
    hMixedFinal₂,hQProtect₂,hDifferent,hBothDeleted,
    huPlus₂,huMinus₂,hvPlus₂,hvMinus₂,huu₂,huvPP₂,huvPM₂,huvMP₂,huvMM₂,hvv₂,hqq₂,
    hFPlus₂,hEPlus₂,hFMinus₂,hEMinus₂,hFiberPlus₂,hFiberMinus₂,hPairs₂,hImages₂,
    hPairsDisjoint₂,hImagesDisjoint₂,hTriples₂,hPairsFinite₂,hImagesFinite₂,hNoTriples₂,
    hqPlus₂,hqMinus₂,hReadPlus₂,hReadMinus₂,hNew₂,hSigns₂,hTransfer₂,?_⟩
  have hf₂Smooth : ContMDiff IPlane JFour ∞ (Hcap₂ 1) :=
    hSmooth₂.comp (contMDiff_const.prodMk contMDiff_id)
  have hFirstImagesQ : f '' Pmove ⊆ Q₂ := fun _ hx => Or.inl (Or.inl (Or.inr hx))
  obtain ⟨hSupportsDisjoint,hFirstPlusQ,hFirstMinusQ,hAllQRead,hAllQGerm,
    hFirstBothFibre,hFirstGerms,hFirstPlusSigns,hFirstMinusSigns⟩ :=
    second_finger_preserves_first_pairs (ieSet T v) f Hcap₂ K Pmove Pmove₂ Q₂
      aCap bCap BCap rCap hrCap hMoveSet hFirstImagesQ hFiberPlus hFiberMinus hqPlus hqMinus
      hfSmooth hf₂Smooth hMoveCompact₂ hZero₂ hFixed₂ (fun t => (hQProtect₂ t).1)
  obtain ⟨hAllPairs,hAllImages,hBothPairsDisjoint,hBothImagesDisjoint,hAllTriples,
    hAllPairsFinite,hAllImagesFinite,hAllNoTriples,hAllTrans⟩ :=
    combine_second_finger_ledgers g f (Hcap₂ 1) K _ _ _ _
      hPairs hPairs₂ hImages hImages₂ hPairsDisjoint₂ (hImagesDisjoint₂.mono_right subset_union_left)
      hTriples hTriples₂ hPairsFinite hPairsFinite₂ hImagesFinite hImagesFinite₂ hTransfer hTransfer₂
  have hQtQ : Qt ⊆ Q₂ := subset_union_right
  obtain ⟨hSphereBoth,hQtBoth,hQtGermBoth,hFrontGerm₂,hRimGerm₂⟩ :=
    second_finger_original_protected_reads (ieSet T v) S g f Hcap₂ K Pmove₂ Q₂ Qt R β₂ a'
      (hSphere 1) (hQtPreserve 1) (hQtGerm 1) (fun _ hx => Or.inl (Or.inr hx)) hQtQ
      hAllQRead hAllQGerm hMoveCompact₂ hMoveSource₂ haBall₂ haFront₂ hFixed₂
  obtain ⟨hFinalWitness,hFinalChart⟩ :=
    second_finger_same_F_witness T hT w F g f hTerminalWitness hSameChart Hcap₂ Pmove₂
      hMoveCompact₂ (hMoveSource₂.trans haBall₂) hSmooth₂ hZero₂ hFixed₂ hRank₂
      (fun t => (hQProtect₂ t).1.mono_right hQtQ)
  exact ⟨hSupportsDisjoint,hFirstPlusQ,hFirstMinusQ,hAllQRead,hAllQGerm,hFirstBothFibre,
    hFirstGerms,hFirstPlusSigns,hFirstMinusSigns,hAllPairs,hAllImages,hBothPairsDisjoint,
    hBothImagesDisjoint,hAllTriples,hAllPairsFinite,hAllImagesFinite,hAllNoTriples,hAllTrans,
    hSphereBoth,hQtBoth,hQtGermBoth,hFrontGerm₂,hRimGerm₂,hFinalWitness,hFinalChart⟩

end Poincare4D.ActualOriginalQtProtectedSecondCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedSecondCapFinger.originalQtProtectedSecondCapFingerTarget_holds
