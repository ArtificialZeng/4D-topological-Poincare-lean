import CapFingerTypes
import CapFingerUpdate
import OriginalQtProtectedSecondCapFingerMoveNative
import OriginalProtectedFingerWitnessTransferCore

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

def capFingerOriginalFinishTarget : Prop :=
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
    ∀ win : CapFingerWindow (ieSet T v),
      capFingerWindowRead (ieSet T v) (CellBoundary 3) complexLens axis startAxis exitAxis
        (fun β O => capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F)
          g β₀ d R S Qt { s with β := β, O := O })
        g R S Qt s.β s.f s.O s.Pacc p y (planeCoordinates.symm (upper t₀)) (D.Δ t₀) win →
    ∃ s' : CapFingerState (ieSet T v),
      capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt s' ∧
      capFingerStepRead (ieSet T v) g R S Qt s s' p y
        (planeCoordinates.symm (upper t₀)) (D.Δ t₀) ∧
      ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s'.β q.1 = s'.f q.2}).ncard + 1 = ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s.β q.1 = s.f q.2}).ncard

theorem cap_finger_original_finish : capFingerOriginalFinishTarget := by
  classical
  intro T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s hState p y hSelected win hWin
  have hStateFull := hState
  have hSplit0 := hState
  obtain ⟨sFw,sO,sOC,sSupport,sOff,hSplit0_0⟩ := hSplit0
  obtain ⟨sSmooth,sRank,sInt,sColl,sValues,hSplit0_1⟩ := hSplit0_0
  obtain ⟨sGCap,sGSphere,sGFront,sPC,sPB,hSplit0_2⟩ := hSplit0_1
  obtain ⟨sFG,sRm,sRmFin,sLedger,sRoom,hSplit0_3⟩ := hSplit0_2
  obtain ⟨sSQt,sAPFin,sAIFin,sPairEq,sImgEq,hSplit0_4⟩ := hSplit0_3
  obtain ⟨sPD,sID,sContain,sTriples,sTrans⟩ := hSplit0_4
  have hSplit1 := hWin
  obtain ⟨hCState,hγ0,hγ1,hγInj,hγSmooth,hSplit1_0⟩ := hSplit1
  obtain ⟨hγInt,hU,hUC,hUI,hB0,hSplit1_1⟩ := hSplit1_0
  obtain ⟨hBS,hH0,hBOn,hBOutside,hBValues,hSplit1_2⟩ := hSplit1_1
  obtain ⟨hBGerm,hASafe,hESub,hAAxis,ha0,hSplit1_3⟩ := hSplit1_2
  obtain ⟨hb0,haCenter,hbCenter,haBall,hbBall,hSplit1_4⟩ := hSplit1_3
  obtain ⟨hab,hFront,hEAxis,hCover,hStart,hSplit1_5⟩ := hSplit1_4
  obtain ⟨hExit,hLensRead,hOnly,hHit⟩ := hSplit1_5
  have hCFull := hCState
  have hSplit2 := hCState
  obtain ⟨cFw,cO,cOC,cSupport,cOff,hSplit2_0⟩ := hSplit2
  obtain ⟨cSmooth,cRank,cInt,cColl,cValues,hSplit2_1⟩ := hSplit2_0
  obtain ⟨cGCap,cGSphere,cGFront,cPC,cPB,hSplit2_2⟩ := hSplit2_1
  obtain ⟨cFG,cRm,cRmFin,cLedger,cRoom,hSplit2_3⟩ := hSplit2_2
  obtain ⟨cSQt,cAPFin,cAIFin,cPairEq,cImgEq,hSplit2_4⟩ := hSplit2_3
  obtain ⟨cPD,cID,cContain,cTriples,cTrans⟩ := hSplit2_4
  let Qsafe := (g '' s.Pacc ∪ s.f '' s.Pacc ∪ range S) ∪ Qt
  have hyA : y ∈ win.a.source := by
    rw [← haCenter]
    exact win.a.map_target ha0
  have hSplit3 := ActualOriginalQtProtectedSecondCapFinger.actual_second_cap_finger_native
      (ieSet T v) R s.f sFw.2.2.2.1 sFw.2.2.2.2.1 (fun x _ => sFw.2.2.2.2.2.1 x)
      win.a win.b ha0 hb0 haBall hbBall hab win.Ewin (fun t ht => (hEAxis t ht).1)
      hCover hStart hExit (win.B 1) p y Qsafe hLensRead hSelected.1
      ⟨hyA,hSelected.2.1⟩ hHit hOnly (hESub.trans hASafe)
  obtain ⟨Rsrc,r,hr,Pnew,G,hSplit3_0⟩ := hSplit3
  obtain ⟨hRsrc,hRadius,hrOne,hBall,hTube,hSplit3_1⟩ := hSplit3_0
  obtain ⟨hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hSplit3_2⟩ := hSplit3_1
  obtain ⟨hFixed,hRank,hMove,hFinal,hLens,hSplit3_3⟩ := hSplit3_2
  obtain ⟨hDelete,hProtect,huPlus,huMinus,hvPlus,hSplit3_4⟩ := hSplit3_3
  obtain ⟨hvMinus,huu,huvPP,huvPM,huvMP,hSplit3_5⟩ := hSplit3_4
  obtain ⟨huvMM,hvv,hqq,hFPlus,hEPlus,hSplit3_6⟩ := hSplit3_5
  obtain ⟨hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hSplit3_7⟩ := hSplit3_6
  obtain ⟨hImages,hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hSplit3_8⟩ := hSplit3_7
  obtain ⟨hImagesFinite,hNoTriples,hqPlus,hqMinus,hReadPlus,hSplit3_9⟩ := hSplit3_8
  obtain ⟨hReadMinus,hNew,hSigns,hTransfer⟩ := hSplit3_9
  have hyN : y ∈ Pnew := by
    rw [hMoveSet]
    exact ⟨0,by simpa only [mem_closedBall,dist_zero_right,norm_zero] using
      (show (0 : ℝ) ≤ 4*r by positivity),haCenter⟩
  have hVal (t : ℝ) (x : ℂ) (q : ieSet T v) (hq : q ∈ Qsafe) :
      G t x = q ↔ s.f x = q := by
    by_cases hx : x ∈ Pnew
    · have hn : G t x ≠ q := fun he => disjoint_left.mp (hProtect t).1 ⟨x,hx,he⟩ hq
      have ho : s.f x ≠ q := by
        intro he
        exact disjoint_left.mp (hProtect 0).1 ⟨x,hx,(congrFun hZero x).trans he⟩ hq
      exact iff_of_false hn ho
    · rw [hFixed t hx]
  have hGerm (t : ℝ) (x : ℂ) (hx : s.f x ∈ Qsafe) : G t =ᶠ[𝓝 x] s.f := by
    have hout : x ∉ Pnew := by
      intro hp
      exact disjoint_left.mp (hProtect 0).1 ⟨x,hp,congrFun hZero x⟩ hx
    filter_upwards [hMoveCompact.isClosed.isOpen_compl.mem_nhds hout] with z hz
    exact hFixed t hz
  have hNewWitness :=
    (ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds
      T hT w F s.f sFw G Pnew hMoveCompact (hMoveSource.trans haBall) hSmooth hZero hFixed hRank
      (fun t => (hProtect t).1.mono_right subset_union_right)).1
  let uPlus := win.a.symm (r : ℂ)
  let uMinus := win.a.symm ((-r : ℝ) : ℂ)
  let vPlus := win.b.symm ((r : ℂ) * Complex.I)
  let vMinus := win.b.symm (((-r : ℝ) : ℂ) * Complex.I)
  let qPlus := win.Ewin (1,(r : ℂ))
  let qMinus := win.Ewin (1,((-r : ℝ) : ℂ))
  let NP : Set (ℂ × ℂ) := {(uPlus,vPlus),(vPlus,uPlus),(uMinus,vMinus),(vMinus,uMinus)}
  let NI : Set (ieSet T v) := {qPlus,qMinus}
  have huPN : uPlus ∈ Pnew := by
    rw [hMoveSet]
    refine ⟨(r : ℂ),?_,rfl⟩
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      using (show r ≤ 4*r by linarith [hr])
  have huMN : uMinus ∈ Pnew := by
    rw [hMoveSet]
    refine ⟨((-r : ℝ) : ℂ),?_,rfl⟩
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
      using (show r ≤ 4*r by linarith [hr])
  have hNI : NI ⊆ (G 1) '' Pnew := by
    intro q hq
    rcases (show q = qPlus ∨ q = qMinus from hq) with rfl | rfl
    · exact ⟨uPlus,huPN,hFPlus⟩
    · exact ⟨uMinus,huMN,hFMinus⟩
  have hValuesFinal (x : ℂ) (q : ieSet T v) (hq : q ∈ range S ∪ Qt) :
      G 1 x = q ↔ g x = q := by
    have hqSafe : q ∈ Qsafe := by
      rcases hq with hq | hq
      · exact Or.inl (Or.inr hq)
      · exact Or.inr hq
    exact (hVal 1 x q hqSafe).trans (sSQt x q hq)
  obtain ⟨hNext,hSupports,hHistFixed,hOldFixed,hNewOld,hNotRm⟩ :=
    cap_finger_state_update (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt s
      (win.B 1) (s.O ∪ win.U) Pnew win.a.source G p y NP NI hStateFull hCFull
      hFg.2.2.2.2.2.2.1 sFw.2.2.2.2.2.2.1
      (fun t => (hSmooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous)
      hMoveCompact hMoveSource haBall hyN hZero hFixed
      (fun t => (hProtect t).1.mono_right (fun _ h => Or.inl (Or.inl h))) hFront
      (fun z q hq => hBValues 1 z q (Or.inl (Or.inr hq))) hLens hDelete
      ⟨hSelected.1,hSelected.2.1,hHit⟩ hNewWitness (by simp [NP]) (by simp [NI])
      hPairs hImages hPairsDisjoint (hImagesDisjoint.mono_right subset_union_left) hNI
      hTriples hTransfer hValuesFinal
  have hDeleteBefore :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ win.B 1 q.1 = G 1 q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s.β q.1 = s.f q.2} \ {(p,y)} := by
    rw [hDelete,cLedger,← sLedger]
  let next := updatedState (ieSet T v) s (win.B 1) (s.O ∪ win.U) Pnew G p y NP NI
  refine ⟨next,hNext,?_,?_⟩
  · dsimp only [capFingerStepRead]
    refine ⟨win.γ,win.U,win.Hβ,win.B,win.A₂,win.Ewin,win.a,win.b,Rsrc,r,hr,Pnew,G,
      hγ0,hγ1,hγInj,hγSmooth,hγInt,hU,hUC,hUI,rfl,rfl,hB0,hBS,hH0,hBOn,hBOutside,
      hBValues,hBGerm,hASafe,hESub,hAAxis,ha0,hb0,haCenter,hbCenter,haBall,hbBall,hab,
      hFront,hEAxis,hCover,hStart,hExit,hLensRead,hOnly,hRsrc,hRadius,hrOne,hBall,hTube,
      hMoveSet,hMoveCompact,hMoveSource,hyN,hSupports,rfl,rfl,hNotRm,rfl,hZero,hSmooth,
      hFixed,hHistFixed,hOldFixed,hNewOld,hRank,hMove,(fun t => (hProtect t).1),hVal,hGerm,
      hLens,hDeleteBefore,?_⟩
    exact ⟨huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
      hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,rfl,rfl,hPairs,hImages,
      hPairsDisjoint,hImagesDisjoint,hTriples,hTransfer,hNew,hSigns⟩
  · change ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ win.B 1 q.1 = G 1 q.2}).ncard + 1 = _
    rw [hDeleteBefore]
    exact Set.ncard_sdiff_singleton_add_one hSelected (by
      rw [sLedger]
      exact hHistory.2.2.1.subset sdiff_subset)

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
