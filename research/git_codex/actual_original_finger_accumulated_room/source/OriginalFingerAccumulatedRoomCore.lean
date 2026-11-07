import OriginalFingerAccumulatedRoomTarget
import OriginalQtProtectedSecondCapFingerCore
import AccumulatedRoomCore

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalFingerAccumulatedRoom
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

private theorem two_finger_accumulated_room {X : Type} [TopologicalSpace X] [T2Space X]
    (g f β₀ βbefore βafter : ℂ → X) (G : ℝ → ℂ → X) (R : ℝ)
    (Pold Pnew A : Set ℂ) (p₀ y₀ p y : ℂ) :
    let K := closedBall (0 : ℂ) R
    let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
    let Mcurrent := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f q.2}
    let Bold := g '' Pold ∪ f '' Pold
    Continuous g → Continuous f → (∀ t : ℝ, Continuous (G t)) →
    IsCompact Pold → Pold ⊆ ball (0 : ℂ) R → EqOn f g Poldᶜ →
    (p₀,y₀) ∈ M₀ → Mcurrent = M₀ \ {(p₀,y₀)} → (p,y) ∈ Mcurrent →
    complexLens ∩ βbefore ⁻¹' Boldᶜ = complexLens \ {p₀} →
    (∀ z q, q ∈ Bold → (βafter z = q ↔ βbefore z = q)) →
    IsCompact Pnew → Pnew ⊆ A → A ⊆ ball (0 : ℂ) R → y ∈ Pnew →
    G 0 = f → (∀ t : ℝ, EqOn (G t) f Pnewᶜ) →
    (∀ t : ℝ, Disjoint ((G t) '' Pnew) Bold) →
    Disjoint A (f ⁻¹' (βafter '' frontier complexLens)) →
    (∀ x ∈ K, ∀ z ∈ complexLens, G 1 x = βafter z ↔ x ∉ A ∧ f x = βafter z) →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = G 1 q.2} =
      Mcurrent \ {(p,y)} →
    let f₂ := G 1
    let Pacc := Pold ∪ Pnew
    let Removed : Set (ℂ × ℂ) := {(p₀,y₀), (p,y)}
    let Z := Prod.fst '' Removed
    let Bacc := g '' Pacc ∪ f₂ '' Pacc
    let Wacc := Baccᶜ
    Disjoint Pnew Pold ∧ EqOn f₂ f Pold ∧ EqOn f g Pnew ∧
    IsCompact Pacc ∧ Pacc ⊆ ball (0 : ℂ) R ∧
    (∀ t : ℝ, EqOn (G t) g Paccᶜ) ∧
    Bacc = Bold ∪ (f '' Pnew ∪ f₂ '' Pnew) ∧
    IsCompact Bacc ∧ IsOpen Wacc ∧ Removed.Finite ∧ Removed ⊆ M₀ ∧
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βafter q.1 = f₂ q.2} = M₀ \ Removed ∧
    Z ⊆ interior complexLens ∧ βafter '' frontier complexLens ⊆ Wacc ∧
    complexLens ∩ βafter ⁻¹' Wacc = complexLens \ Z ∧
    (βafter '' complexLens) ∩ Wacc = (βafter '' complexLens) \ (βafter '' Z) ∧
    (∀ q ∈ Wacc, ∀ x : ℂ, f₂ x = q ↔ g x = q) ∧
    (∀ q ∈ Wacc, f₂ ⁻¹' {q} = g ⁻¹' {q} ∧ K ∩ f₂ ⁻¹' {q} = K ∩ g ⁻¹' {q}) ∧
    (∀ (t : ℝ) (x : ℂ), g x ∈ Wacc → (G t) =ᶠ[𝓝 x] g) := by
  intro K M₀ Mcurrent Bold hg hf hG hOldC hOldBall hOldFixed hFirst hCurrent hSelected
    hOldRoom hDetour hNewC hNewSource hNewBall hy hZero hFixed hProtected hFront hLens hDelete
  have hRm : ({(p₀,y₀)} : Set (ℂ × ℂ)) ⊆ M₀ := singleton_subset_iff.mpr hFirst
  have hRoom : complexLens ∩ βbefore ⁻¹' Boldᶜ =
      complexLens \ (Prod.fst '' ({(p₀,y₀)} : Set (ℂ × ℂ))) := by
    simpa only [Set.image_singleton] using hOldRoom
  have hAccum :=
    accumulatedRoomTarget_holds X g f β₀ βbefore βafter G R Pold Pnew A
      {(p₀,y₀)} p y hg hf hG hOldC hOldBall hOldFixed
      hRm (finite_singleton (p₀,y₀)) hCurrent hSelected hRoom hDetour
      hNewC hNewSource hNewBall hy hZero hFixed hProtected hFront hLens hDelete
  have hSwap : insert (p,y) ({(p₀,y₀)} : Set (ℂ × ℂ)) = {(p₀,y₀),(p,y)} := by
    ext q
    simp only [mem_insert_iff,mem_singleton_iff]
    exact or_comm
  dsimp only at hAccum
  rw [hSwap] at hAccum
  obtain ⟨hDisjoint,hOldFixed',hNewOldEq,hPCompact,hPBall,hAllFixed,hBIdentity,hBCompact,hWOpen,
    hRemovedSub,hRemovedFinite,_hNotPreviouslyRemoved,hFinalLedger,hRemovedInterior,hSource,hFrontier,
    hImage,hFibre,hPreimage,hGerm,_hCapBridge⟩ := hAccum
  exact ⟨hDisjoint,hOldFixed',hNewOldEq,hPCompact,hPBall,hAllFixed,hBIdentity,hBCompact,hWOpen,
    hRemovedFinite,hRemovedSub,hFinalLedger,hRemovedInterior,hFrontier,hSource,hImage,hFibre,hPreimage,
    fun t x hx => hGerm (g x) hx x rfl t⟩

private theorem actual_finger_center_mem_support {P : Set ℂ} {y : ℂ} {r : ℝ}
    (aInv : ℂ → ℂ) (hP : P = aInv '' closedBall (0 : ℂ) (4*r))
    (hCenter : aInv 0 = y) (hr : 0 < r) : y ∈ P := by
  rw [hP,← hCenter]
  exact ⟨0,mem_closedBall_self (mul_nonneg (by norm_num) hr.le),rfl⟩

/-- The same two original cap fingers supply an exact cumulative compact obstacle and its punctured room. -/
theorem originalFingerAccumulatedRoomTarget_holds : originalFingerAccumulatedRoomTarget := by
  classical
  intro T hT w v j R K z₀ Qt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
    d accumulatedTail secondNativeTail secondMoveTail secondCapTail enhancedArcRead terminalTransport sphereQtTail
    hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
    hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
    hFrontOld hSelfOld hInteriorOld hMixedOldData hSCont hSphereFeet hNoTriple
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,hNext⟩ :=
    ActualOriginalQtProtectedSecondCapFinger.originalQtProtectedSecondCapFingerTarget_holds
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
    hB₂Smooth,hB₂Rank,U₂,hU₂,hCU₂,hUC₂,hUI₂,hO₂,hOC₂,hOI₂,hEq₂,
    hB₂Front,hSelf₂,hMixed₂,hProtected₂,hCapGerm₂,hTransport,hSecond⟩ := hNext
  refine ⟨hOpen₂,A₂,hA₂,hApostSource,hA₂Source,hA₂Target,hA₂F,hA₂I,hA₂Q,hA₂W,hA₂Axis,
    hB₂Smooth,hB₂Rank,U₂,hU₂,hCU₂,hUC₂,hUI₂,hO₂,hOC₂,hOI₂,hEq₂,
    hB₂Front,hSelf₂,hMixed₂,hProtected₂,hCapGerm₂,hTransport,?_⟩
  obtain ⟨c,σ,V,dLens,hc,hσSmooth,hV,hVσ,hAxisV,hσγ,hσEdge,hSide,hDSource,hDTarget,hDForward,
    hDInverse,hNext⟩ := hSecond
  refine ⟨c,σ,V,dLens,hc,hσSmooth,hV,hVσ,hAxisV,hσγ,hσEdge,hSide,hDSource,hDTarget,hDForward,
    hDInverse,?_⟩
  obtain ⟨Ψ,hΨ₀,hΨy,hΨInv,hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,
    hf₁Edge,hf₁Trans,hNext⟩ := hNext
  refine ⟨Ψ,hΨ₀,hΨy,hΨInv,hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,
    hf₁Edge,hf₁Trans,?_⟩
  obtain ⟨L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,hNext⟩ := hNext
  refine ⟨L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,?_⟩
  obtain ⟨a',b',Ewin,hES,hET,hEW,hEQ,hEF,hEI,hATarget,hBTarget,haCenter₂,hbCenter₂,
    haBall₂,hbBall₂,habCap₂,haFront₂,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart₂,hbExit₂,
    hEStrip,hLensE,hMoveTail⟩ := hNext
  refine ⟨a',b',Ewin,hES,hET,hEW,hEQ,hEF,hEI,hATarget,hBTarget,haCenter₂,hbCenter₂,
    haBall₂,hbBall₂,habCap₂,haFront₂,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart₂,hbExit₂,
    hEStrip,hLensE,?_⟩
  obtain ⟨Rsrc₂,r₂,hr₂,Pmove₂,Hcap₂,hRsrc₂,hRadius₂,hrOne₂,hBall₂,hMoveTube₂,
    hMoveSet₂,hMoveCompact₂,hMoveSource₂,hSmooth₂,hZero₂,hFixed₂,hRank₂,hMove₂,hFinalG₂,hLens₂,
    hMixedFinal₂,hQProtect₂,hDifferent₂,hBothDeleted,hNative⟩ := hMoveTail
  refine ⟨Rsrc₂,r₂,hr₂,Pmove₂,Hcap₂,hRsrc₂,hRadius₂,hrOne₂,hBall₂,hMoveTube₂,
    hMoveSet₂,hMoveCompact₂,hMoveSource₂,hSmooth₂,hZero₂,hFixed₂,hRank₂,hMove₂,hFinalG₂,hLens₂,
    hMixedFinal₂,hQProtect₂,hDifferent₂,hBothDeleted,hNative,?_⟩
  have hFirstHit : β p = g y := by
    obtain ⟨hγ₀,_,_,_,_,_,_,_,_,_,_,_,hHit,_⟩ := hArc
    exact hγ₀ ▸ hHit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hDelete₂,hStartAt₂,_⟩ := hTransport
  have hSecondCont (t : ℝ) : Continuous (Hcap₂ t) := by
    have ht : ContMDiff IPlane JFour ∞ (Hcap₂ t) :=
      hSmooth₂.comp (contMDiff_const.prodMk contMDiff_id)
    exact ht.continuous
  exact two_finger_accumulated_room g (G 1) β (B 1) (B₂ 1) Hcap₂ R
    Pmove Pmove₂ a'.source p y pNext yNext
    hWitness.2.2.2.1.continuous hTerminalWitness.2.2.2.1.continuous hSecondCont
    hMoveCompact (hMoveSource.trans haBall) (hFixed 1)
    ⟨hp,ball_subset_closedBall hy,hFirstHit⟩ hDelete₂ ⟨hpNext,hyNext,hStartAt₂⟩ hSourceW
    (fun z q hq => hBFibre₂ 1 z q (Or.inl (Or.inr (Or.inl hq))))
    hMoveCompact₂ hMoveSource₂ haBall₂
    (actual_finger_center_mem_support a'.symm hMoveSet₂ haCenter₂ hr₂)
    hZero₂ hFixed₂ (fun t => (hQProtect₂ t).1.mono_right (fun _ hq => Or.inl (Or.inl hq)))
    haFront₂ hLens₂ hMixedFinal₂

end Poincare4D.ActualOriginalFingerAccumulatedRoom

#print axioms Poincare4D.ActualOriginalFingerAccumulatedRoom.originalFingerAccumulatedRoomTarget_holds
