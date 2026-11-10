import CapFingerTypes
import OriginalAccumulatedCapFingerStepTarget
import OriginalAccumulatedSphereQtMatchedWindowCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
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

def capFingerOriginalWindowTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D) (β₀ : ℂ → ieSet T v) (t₀ : ℝ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    Continuous S → S s₀ = g z₀ →
    capFingerHistoryRead (ieSet T v) g β₀ R S →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    D.Δ t₀ ∈ ball (0 : ℂ) R →
    (∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀) →
    ∀ (s : CapFingerState (ieSet T v)),
    capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt s →
    ∀ p y : ℂ, (p,y) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s.β q.1 = s.f q.2} →
    ∃ win : CapFingerWindow (ieSet T v),
      capFingerWindowRead (ieSet T v) (CellBoundary 3) complexLens axis startAxis exitAxis
        (fun β O => capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F)
          g β₀ d R S Qt { s with β := β, O := O })
        g R S Qt s.β s.f s.O s.Pacc p y (planeCoordinates.symm (upper t₀)) (D.Δ t₀) win

theorem cap_finger_original_window : capFingerOriginalWindowTarget := by
  classical
  intro T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s hState p y hSelected
  have hUnpack0 := hHistory
  obtain ⟨hFrontOld,hSelfOld,hMixedOld,hOldData,hOldCompl,hUnpack0_0⟩ := hUnpack0
  obtain ⟨hFeetOld,hNoTriple⟩ := hUnpack0_0
  have hUnpack1 := hState
  obtain ⟨hFf,hO,hOC,hSupport,hOff,hUnpack1_0⟩ := hUnpack1
  obtain ⟨hSmooth,hRank,hInt,hCollision,hValues,hUnpack1_1⟩ := hUnpack1_0
  obtain ⟨hGermCap,hGermSphere,hGermFront,hPaccCompact,hPB,hUnpack1_2⟩ := hUnpack1_1
  obtain ⟨hOffCap,hRm,hRmFinite,hLedger,hWSource,hUnpack1_3⟩ := hUnpack1_2
  obtain ⟨hSQt,hAPFin,hAIFin,hAPEq,hAIEq,hUnpack1_4⟩ := hUnpack1_3
  obtain ⟨hAPDisj,hAIDisj,hContain,hTriples,hTrans⟩ := hUnpack1_4
  have hUnpack2 := ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
      T hT w F g s.f hFg hFf ι S s₀ E i j D C β₀ s.β s.O s.Pacc s.Removed p y t₀
      hSupport hOff hSmooth hRank hCollision hFrontOld hSelfOld hMixedOld hOldData hOldCompl
      hFeetOld hNoTriple hValues hGermCap hPaccCompact hOffCap hRm hRmFinite hLedger hSelected
      hWSource hTime hExitBall hExitUnique hS hMark hSQt hO hOC hInt hGermFront hGermSphere
  obtain ⟨hyBall,hyNe,hyOut,hExitOut,hZInt,hUnpack2_0⟩ := hUnpack2
  obtain ⟨hFeet,hFsFinite,hpFs,hqFs,hMixed,hUnpack2_1⟩ := hUnpack2_0
  obtain ⟨hBridge,hWFibre,hWGerm,γ,hArc,hUnpack2_2⟩ := hUnpack2_1
  obtain ⟨hTrace,hSphere,hStart,hExit,hCap,hUnpack2_3⟩ := hUnpack2_2
  obtain ⟨hCapImage,hStartFibre,hExitFibre,hArcFibre,hArcGerm,hUnpack2_4⟩ := hUnpack2_3
  obtain ⟨hCompl,hQ,hQC,hSafe,hDisj,hUnpack2_5⟩ := hUnpack2_4
  obtain ⟨Tarc,rArc,hTube,As,hAF,hUnpack2_6⟩ := hUnpack2_5
  obtain ⟨hAI,hAS,hAT,hAQ,hAW,hUnpack2_7⟩ := hUnpack2_6
  obtain ⟨hAxis,hAxisGerm,hW,hQtCap,hQtSphere,hUnpack2_8⟩ := hUnpack2_7
  obtain ⟨qT,hq,hqRange,τlo,τhi,hUnpack2_9⟩ := hUnpack2_8
  obtain ⟨δ,hlo,hlohi,hhi,hδ,hUnpack2_10⟩ := hUnpack2_9
  obtain ⟨hEnd,hRoom,hRoomC,hRoomD,P,hUnpack2_11⟩ := hUnpack2_10
  obtain ⟨Φ,H,hPC,hPRoom,hPEnd,hUnpack2_12⟩ := hUnpack2_11
  obtain ⟨hΦ,hΦI,hΦ0,hFix,hMaps,hUnpack2_13⟩ := hUnpack2_12
  obtain ⟨hFirst,hH,hHI,hH0,hFormula,hUnpack2_14⟩ := hUnpack2_13
  obtain ⟨hIFormula,hConjugate,hPhysicalC,hPhysicalD,hOutside,hUnpack2_15⟩ := hUnpack2_14
  obtain ⟨hGerms,hEndFixed,hFinal,Csrc,B,hUnpack2_16⟩ := hUnpack2_15
  obtain ⟨hCDef,hC,hCInt,hB,hBS,hUnpack2_17⟩ := hUnpack2_16
  obtain ⟨hB0,hBOn,hBOff,hBOutside,hBFibre,hUnpack2_18⟩ := hUnpack2_17
  obtain ⟨hBGerm,hBEnds,hBArc,hBQt,hQtC,hUnpack2_19⟩ := hUnpack2_18
  obtain ⟨hOpen,A₂,hA₂,hApostSource,hA₂Source,hUnpack2_20⟩ := hUnpack2_19
  obtain ⟨hA₂Target,hA₂Formula,hA₂Inv,hA₂Safe,hA₂W,hUnpack2_21⟩ := hUnpack2_20
  obtain ⟨hA₂Axis,hB₁Smooth,hB₁Rank,U,hUOpen,hUnpack2_22⟩ := hUnpack2_21
  obtain ⟨hCU,hUC,hUI,hO₂,hO₂C,hUnpack2_23⟩ := hUnpack2_22
  obtain ⟨hO₂I,hO₂Off,hBFront,hSelf₂,hMixed₂,hUnpack2_24⟩ := hUnpack2_23
  obtain ⟨hQFibre,hCapGerm,hTransport,hMatch⟩ := hUnpack2_24
  have hUnpack3 := hArc
  obtain ⟨hγ0,hγ1,hγInj,hγSmooth,hγDeriv,hUnpack3_0⟩ := hUnpack3
  obtain ⟨hγInt,hγHeight,hγPos,hΓSmooth,hΓRank,hUnpack3_1⟩ := hUnpack3_0
  obtain ⟨hΓEmbed,hγFibre,hγStart,hγExit,hγCap,hUnpack3_2⟩ := hUnpack3_1
  obtain ⟨hγCapImage,hγAvoid⟩ := hUnpack3_2
  have hUnpack4 := hTransport
  obtain ⟨hArc₂,hInt₂,hTrace₂,hHistValue,hHistGerm,hUnpack4_0⟩ := hUnpack4
  obtain ⟨hFront₂,hZFix,hZImage,hWRead,hFrontW,hUnpack4_1⟩ := hUnpack4_0
  obtain ⟨hSource₂,hImage₂,hCollision₂,hLedger₂,hHit₂,hUnpack4_2⟩ := hUnpack4_1
  obtain ⟨hStart₂,hExit₂,hCap₂,hCapImage₂,hStartFibre₂,hUnpack4_3⟩ := hUnpack4_2
  obtain ⟨hExitFibre₂,hArcFibre₂,hArcGerm₂,hCompl₂⟩ := hUnpack4_3
  have hUnpack5 := hMatch
  obtain ⟨c,σ,V,dLens,hc,hUnpack5_0⟩ := hUnpack5
  obtain ⟨hσSmooth,hV,hVσ,hAxisV,hσγ,hUnpack5_1⟩ := hUnpack5_0
  obtain ⟨hσEdge,hSide,hDSource,hDTarget,hDForward,hUnpack5_2⟩ := hUnpack5_1
  obtain ⟨hDInverse,Ψ,hΨ₀,hΨy,hΨInv,hUnpack5_3⟩ := hUnpack5_2
  obtain ⟨hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hUnpack5_4⟩ := hUnpack5_3
  obtain ⟨hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,hUnpack5_5⟩ := hUnpack5_4
  obtain ⟨L,M,δM,hδM,hMT,hUnpack5_6⟩ := hUnpack5_5
  obtain ⟨hMStrip,hMAxis,hMThick,hMBox,hMStart,hUnpack5_7⟩ := hUnpack5_6
  obtain ⟨hMExit,a,b,Ewin,hES,hUnpack5_8⟩ := hUnpack5_7
  obtain ⟨hET,hEW,hEF,hEI,hATarget,hUnpack5_9⟩ := hUnpack5_8
  obtain ⟨hBTarget,haCenter,hbCenter,haBall,hbBall,hUnpack5_10⟩ := hUnpack5_9
  obtain ⟨habCap,haFront,hAF,hAI,hBF,hUnpack5_11⟩ := hUnpack5_10
  obtain ⟨hBI,hOnly,hEAxis,hCover,haStart,hUnpack5_12⟩ := hUnpack5_11
  obtain ⟨hbExit,hEStrip,hLensE⟩ := hUnpack5_12
  have hNextState : capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F)
      g β₀ d R S Qt { s with β := B 1, O := s.O ∪ U } := by
    exact ⟨hFf,hO₂,hO₂C,hO₂I,hO₂Off,hB₁Smooth,hB₁Rank,hInt₂,hCollision₂,
      hHistValue 1,(fun z hz => hHistGerm 1 z (Or.inl hz)),
      (fun z hz => hHistGerm 1 z (Or.inr hz)),hFront₂,hPaccCompact,hPB,hOffCap,
      hRm,hRmFinite,hLedger₂,hSource₂,hSQt,hAPFin,hAIFin,hAPEq,hAIEq,hAPDisj,hAIDisj,
      hContain,hTriples,hTrans⟩
  refine ⟨⟨γ,U,H,B,A₂,Ewin,a,b⟩,?_⟩
  dsimp only [capFingerWindowRead]
  refine ⟨hNextState,hγ0,hγ1,hγInj,hγSmooth,hγInt,hUOpen,hUC,hUI,hB0,hBS hSmooth,hH0,
    hBOn,hBOutside,?_,?_,hA₂Safe,hET.trans hMT,hA₂Axis,hATarget,hBTarget,
    haCenter,hbCenter,haBall,hbBall,habCap,haFront,hEAxis,hCover,haStart,hbExit,?_,hOnly,hHit₂⟩
  · intro t z q hq
    apply hBFibre t z q
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr (Or.inl hq))
    · exact Or.inr hq
  · intro t z hz
    apply hBGerm t z
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr (Or.inl hz))
    · exact Or.inr hz
  · intro z hz hzE
    have hUnpack6 := hLensE z hz hzE
    obtain ⟨_,u,_,huRe,_,hUnpack6_0⟩ := hUnpack6
    obtain ⟨huSource,huRead⟩ := hUnpack6_0
    exact ⟨u,huSource,huRe,huRead⟩

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
