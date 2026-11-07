import AccumulatedSuppliedMatchTarget
import OriginalQtProtectedSecondCapFingerTarget
import OriginalQtCapFingerCurrentMatchedWindowMatchAux
import NativePipingSelectedCapRoomsCore
import NativePipingLensHalfPlaneStripCore
import AccumulatedCapExitCore
import NativeCapFingerSurvivorRoomCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingAccumulatedSuppliedMatch
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualOriginalQtCapFingerCurrentMatchedWindow (matched_window_of_current_endpoint_reads)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativePipingSelectedCapRooms (nativePipingSelectedCapRoomsTarget_holds)
open ActualNativePipingLensHalfPlaneStrip (nativePipingLensHalfPlaneStripTarget_holds)
open ActualNativePipingAccumulatedCapExit (nativePipingAccumulatedCapExitTarget_holds)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRightTangentTarget_holds)

open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

theorem nativePipingAccumulatedSuppliedMatchTarget_holds :
    nativePipingAccumulatedSuppliedMatchTarget := by
  intro X ι _ _ _ _ S g R E i j D C β₂ f O₂ Pacc p y t₀ Fs γ A₂ Qsafe
    K Wacc Γ yₑ hSupport hOff hβSmooth hβRank hfSmooth hfStartRank hPacc hFrontW hFixed
    hMixedCurrent hp hy hyExit hTime hArc hStart hExit hCapIff hStartFibre
    hExitFibre hStartGerm hCurrentCompl hA₂Q hA₂Axis
  have hArcFields := hArc
  obtain ⟨hγ₀,hγ₁,hγinj,hγsmooth,hγreg,hγint,_hγder,hγout,_hPhys,_hPhysReg,hEmb,hFibre,
    hStartOld,_hEndOld,_hCapOld,_hCapImageOld,_hAvoid⟩ := hArcFields
  have hDifferent : y ≠ yₑ := by
    intro he
    let s₀ : Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
    let s₁ : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
    have hs : s₀ = s₁ := hEmb.injective (hStart.trans ((congrArg f he).trans hExit.symm))
    exact zero_ne_one (congrArg Subtype.val hs)
  have hβp : β₂ p = f y := by simpa only [hγ₀] using hStart
  have hβUnique : ∀ z ∈ complexLens, β₂ z = β₂ p → z = p := by
    intro z hz he
    simpa only [hγ₀] using hFibre 0 ⟨le_rfl,zero_le_one⟩ z hz (by simpa only [hγ₀] using he)
  obtain ⟨U₀,U₁,hU₀,hU₁,hyU,hΔU,hU₀Ball,hU₁Ball,hUD,hFront,hIso⟩ :=
    nativePipingSelectedCapRoomsTarget_holds X R β₂ f p y yₑ
      hβSmooth.continuous hfSmooth.continuous hp hy hyExit hDifferent hβp hMixedCurrent hβUnique
  have ht : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hTime
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  obtain ⟨c,σ,V,dLens,hc,hσsmooth,hV,hVσ,hAxisV,hσγ,hσedge,hSide,hDSource,hDTarget,
    hDForward,hDInverse,_hDAxis⟩ :=
    nativePipingLensHalfPlaneStripTarget_holds γ t₀ ht hγ₁ hγinj.injOn hγsmooth
      (fun t _ => hγreg t) hγint hγout
  refine ⟨c,σ,V,dLens,hc,hσsmooth,hV,hVσ,hAxisV,hσγ,hσedge,hSide,hDSource,hDTarget,hDForward,hDInverse,?_⟩
  have hOldCompl := nativeCapFingerSurvivorRightTangentTarget_holds
    X β₂ f g p y hStartGerm.symm hCurrentCompl
  have hOldAtStart : ∀ z : ℂ, z = p → ∀ h : g y = β₂ z,
      IsCompl (mfderiv IPlane JFour β₂ z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) := by
    intro z hz h
    subst z
    exact hOldCompl h
  obtain ⟨_hExitEq,_hExitNormal,_hExitNonzero,_hExitNot,Ψ,hΨ₀,hΨy,hΨinv,hΨT,hΨeq,hΨCapEq,
    hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans⟩ :=
    nativePipingAccumulatedCapExitTarget_holds X ι S g R E i j D C β₂ f O₂ Pacc
      hSupport hOff hβSmooth hPacc hFrontW hFixed γ y t₀ hStartOld.symm
      hTime hγ₁ hγsmooth (hγreg 0) hγout (by rw [hγ₀]; exact hβRank p (interior_subset hp))
      (hOldAtStart (γ 0) hγ₀ hStartOld.symm) c σ hc hσsmooth hσγ hσedge U₁ hU₁ hΔU
  have hΨTarget : Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Paccᶜ) :=
    fun _ hz => ⟨(hΨT hz).1,hU₁Ball (hΨT hz).2.1,(hΨT hz).2.2⟩
  refine ⟨Ψ,hΨ₀,hΨy,hΨinv,hΨTarget,hΨeq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,?_⟩
  let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
  obtain ⟨L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,
    a,b,Ewin,hES,hET,hEW,hEF,hEI,hATarget,hBTarget,haCenter,hbCenter,
    haBall,hbBall,hab,haFront,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart,hbExit,hEStrip,hLens⟩ :=
    matched_window_of_current_endpoint_reads X β₂ f γ R p y yₑ Qsafeᶜ A₂ σ V dLens
      Ψ (f ∘ ψ) U₀ U₁ hβSmooth hfSmooth hβRank hfStartRank hγ₀ hStart hCurrentCompl hA₂Q hA₂Axis
      hσsmooth hV hVσ hAxisV hσγ hSide hDSource hDTarget hDForward hFibre hΨ₀ hΨy
      hf₁Smooth hf₁Read hf₁Edge hf₁Trans hU₀ hU₁ hyU hΔU hU₀Ball hU₁Ball hUD hFront hIso
      hStartFibre hExitFibre hCapIff
  exact ⟨L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,
    a,b,Ewin,hES,hET,hEW,hEF,hEI,hATarget,hBTarget,haCenter,hbCenter,
    haBall,hbBall,hab,haFront,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart,hbExit,hEStrip,hLens⟩

end Poincare4D.ActualNativePipingAccumulatedSuppliedMatch

#print axioms Poincare4D.ActualNativePipingAccumulatedSuppliedMatch.nativePipingAccumulatedSuppliedMatchTarget_holds
