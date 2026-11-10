import OriginalAccumulatedSphereQtMatchedWindowAmbient
import OriginalAccumulatedSphereQtMatchedWindowTransport
import AccumulatedSphereSafeArcCore
import OriginalRelativeLensGeometryCore
import AccumulatedSuppliedMatchCore

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow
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

open ActualNativeAccumulatedSphereSafeArc (nativeAccumulatedSphereSafeArcTarget_holds)
open ActualOriginalRelativeLensGeometry (originalRelativeLensGeometryTarget_holds)
open ActualNativePipingAccumulatedSuppliedMatch (nativePipingAccumulatedSuppliedMatchTarget_holds)

/-- Assemble the frozen arbitrary cumulative-state window on the single chosen arc and detour. -/
theorem originalAccumulatedSphereQtMatchedWindowTarget_holds :
    originalAccumulatedSphereQtMatchedWindowTarget := by
  classical
  intro T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g f hFg hFf ι S s₀ E i j D C β₀ βcur Ocur Pacc Removed p y t₀
    d M₀ Mcur Z Bacc Wacc Sfeet Fs Qstar Qsafe Wsafe yₑ TransportTail MatchTail
    hSupport hOff hSmooth hRank hCollision hFrontOld hSelfOld hMixedOld hOldData hOldCompl
    hSphereFeetOld hNoSphereMixedTriple hValues hGermBeta hPCompact hOffCap
    hRmSub hRmFinite hLedger hSelected hWSource hTime hExitBall hExitUnique
    hS hMark hCapSphereQt hO hOC hCurInt hFrontGerm hSphereGerm
  have hgCont : Continuous g := hFg.2.2.2.2.2.2.1
  have hfCont : Continuous f := hFf.2.2.2.2.2.2.1
  have hfSmooth : ContMDiff IPlane JFour ∞ f := hFf.2.2.2.1
  have hfRank : ∀ z ∈ K, Injective (mfderiv IPlane JFour f z) := hFf.2.2.2.2.1
  obtain ⟨hyBall,hyNe,hyOut,hExitOut,hZInt,hFeet,hFsFinite,hpFs,hqFs,hMixed,
      hBridge,hWFibre,hWGerm,γ,hArc,hTrace,hSphere,hStart,hExit,hCap,hCapImage,
      hStartFibre,hExitFibre,hArcFibre,hArcGerm,hCompl⟩ :=
    nativeAccumulatedSphereSafeArcTarget_holds (ieSet T v) ι S g R E i j D C
      β₀ βcur f Ocur Pacc Removed p y t₀ hSupport hOff hSmooth hRank hCollision
      hFrontOld hSelfOld hMixedOld hOldData hOldCompl hSphereFeetOld hNoSphereMixedTriple
      hValues hGermBeta hPCompact hOffCap hRmSub hRmFinite hLedger hSelected hWSource
      hTime hExitBall hExitUnique
  obtain ⟨hQ,hQC,hSafe,hDisj,Tarc,rArc,hTube,As,hAF,hAI,hAS,hAT,hAQ,hAW,hAxis,hAxisGerm⟩ :=
    cumulative_protected_ambient_on_same_arc (ieSet T v) ι S g f R E i j D βcur
      Pacc ((ieMarkedChart T v hT (T.children 1 w).2).toPartialEquiv '' unitTorus)
      p y t₀ Fs γ hgCont hfCont hS hPCompact hArc hCurInt hTrace hSphere
  have hMarkF : S s₀ = f (originalDiskGluing T w (originalHit T w) : ℂ) := by
    exact ((hCapSphereQt _ (S s₀) (Or.inl ⟨s₀,rfl⟩)).mpr hMark.symm).symm
  have hArcReads := hArc
  obtain ⟨hγ0,hγ1,hγInj,hγSmooth,hγDeriv,hγInt,hγHeight,hγPos,hΓSmooth,hΓRank,
      hΓEmbed,hγFibre,hγStart,hγExit,hγCap,hγCapImage,hγAvoid⟩ := hArcReads
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,τlo,τhi,δ,hlo,hlohi,hhi,hδ,hEnd,hRoom,hRoomC,hRoomD,
      P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
      hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
      hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
      A₂,hA₂,hApostSource,hA₂Source,hA₂Target,hA₂Formula,hA₂Inv,hA₂Safe,hA₂Axis,
      hB₁Smooth,hB₁Rank,hU,hBFront,hSelf₂,hMixed₂,hQFibre,hCapGerm⟩ :=
    originalRelativeLensGeometryTarget_holds T hT w F f hFf S s₀ βcur d Ocur γ Qstar As
      hO hOC hSupport hOff hSmooth hRank hQ hMarkF hSmooth.continuous hγSmooth.continuous
      (fun _ hx => Or.inr hx) hAQ (fun s hs => ⟨(hAxis s hs).1,(hAxis s hs).2.1⟩)
      (fun s hs => hγInt s ⟨hs.1.le,hs.2⟩) hγFibre hCap
  obtain ⟨U,hUOpen,hCU,hUC,hUI,hO₂,hO₂C,hO₂I,hO₂Off⟩ := hU
  have hA₂W : A₂.target ⊆ Wsafe := by
    intro q hq
    have hh : q ∈ Qsafeᶜ := hA₂Safe hq
    rwa [show Qsafeᶜ = Wsafe from hSafe] at hh
  have hTransport : TransportTail B γ :=
    accumulated_terminal_transport_of_protected_detour (ieSet T v) ι S g R E i j D C
      β₀ βcur f Pacc Removed _ p y t₀ Fs γ H B A₂
      hRmSub hLedger hWSource hCollision hValues hGermBeta hSphereGerm hFrontGerm hCurInt
      (ball_subset_closedBall hyBall) (ball_subset_closedBall hExitBall)
      hArc hBridge hWFibre hWGerm hStart hExit hCap hStartFibre hExitFibre hCompl
      hB₁Smooth hBOn hBArc hBFibre hBGerm hBFront hMixed₂ hA₂W
      (fun s hs => (hA₂Axis s hs).2.2.1)
  have hTReads := hTransport
  change _ ∧ _ at hTReads
  obtain ⟨hArc₂,hInt₂,hTrace₂,hHistValue,hHistGerm,hFront₂,hZFix,hZImage,hWRead,
      hFrontW,hSource₂,hImage₂,hCollision₂,hLedger₂,hHit₂,hStart₂,hExit₂,hCap₂,hCapImage₂,
      hStartFibre₂,hExitFibre₂,hArcFibre₂,hArcGerm₂,hCompl₂⟩ := hTReads
  have hMixedFinite₂ :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ B 1 q.1 = f q.2}.Finite := by
    rw [hLedger₂]
    exact hMixedOld.subset sdiff_subset
  have hStartFGerm : f =ᶠ[𝓝 y] g := by
    have hZero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    exact hWGerm _ (hTrace ⟨0,hZero,rfl⟩) y hγStart.symm
  have hMatch : MatchTail (B 1) γ A₂ :=
    nativePipingAccumulatedSuppliedMatchTarget_holds (ieSet T v) ι S g R E i j D C
      (B 1) f (Ocur ∪ U) Pacc p y t₀ Fs γ A₂ Qsafe
      hO₂I hO₂Off hB₁Smooth hB₁Rank hfSmooth (hfRank y (ball_subset_closedBall hyBall))
      hPCompact hFrontW hOffCap hMixedFinite₂ hSelected.1 hyBall hExitBall hTime hArc₂
      hStart₂ hExit₂ hCap₂ hStartFibre₂ hExitFibre₂ hStartFGerm hCompl₂ hA₂Safe
      (fun s hs => ⟨(hA₂Axis s hs).1,(hA₂Axis s hs).2.1⟩)
  exact ⟨hyBall,hyNe,hyOut,hExitOut,hZInt,hFeet,hFsFinite,hpFs,hqFs,hMixed,
    hBridge,hWFibre,hWGerm,γ,hArc,hTrace,hSphere,hStart,hExit,hCap,hCapImage,
    hStartFibre,hExitFibre,hArcFibre,hArcGerm,hCompl,hQ,hQC,hSafe,hDisj,
    Tarc,rArc,hTube,As,hAF,hAI,hAS,hAT,hAQ,hAW,hAxis,hAxisGerm,
    hW,hQtCap,hQtSphere,qT,hq,hqRange,τlo,τhi,δ,hlo,hlohi,hhi,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
    A₂,hA₂,hApostSource,hA₂Source,hA₂Target,hA₂Formula,hA₂Inv,hA₂Safe,hA₂W,hA₂Axis,
    hB₁Smooth,hB₁Rank,U,hUOpen,hCU,hUC,hUI,hO₂,hO₂C,hO₂I,hO₂Off,
    hBFront,hSelf₂,hMixed₂,hQFibre,hCapGerm,hTransport,hMatch⟩

end Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow

#print axioms Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
