import NativeWhitneySelectedCapFingerTarget
import NativePipingSelectedCapRoomsCore
import NativePipingLensHalfPlaneStripCore
import NativeWhitneyPipingEndpointNormalCore
import NativePipingExitSourceGermCore
import NativePipingStripDifferentialInputsCore
import NativePipingMatchedPhysicalStripCore
import NativePipingEndpointSourceChartsCore
import NativePipingSimultaneousWindowsCore
import NativePipingCompactCapClearanceCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySelectedCapFinger
open ManifoldRelativeImmersion (IPlane JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualImmersionSelfPairs (tangentTransport)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open CleanArcRealization (axis)
open CoreReembedding

open WholeWhitneyCollar (upper)
open ActualCollarImmersionBridge (planeCoordinates)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

/-- Construct the actual cap modification from the already supplied SAME original arc and safe window. -/
theorem nativeWhitneySelectedCapFingerTarget_holds : nativeWhitneySelectedCapFingerTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O K hSupport hOff hβ hg hβrank hgrank hgInt hfinite
    p y t₀ Favoid γ hp hy hy₁ hyne ht₀ hArc hyFiber hy₁Fiber hCompl Q A hSQ hASafe hA
  obtain ⟨hγ₀,hγ₁,hγinj,hγsmooth,hγreg,hγint,_hγder,hγout,_hPhys,_hPhysReg,
    _hEmb,hFiber,hStart,hEnd,hCapIff,_hCapImage,_hAvoid⟩ := hArc
  have hβp : β p = g y := by simpa only [hγ₀] using hStart
  have hyK : y ∈ K := ball_subset_closedBall hy
  have hβunique : ∀ z ∈ complexLens, β z = β p → z = p := by
    intro z hz he
    simpa only [hγ₀] using hFiber 0 ⟨le_rfl, zero_le_one⟩ z hz (by simpa only [hγ₀] using he)
  obtain ⟨U₀,U₁,hU₀,hU₁,hyU,hΔU,hU₀Ball,hU₁Ball,hUD,hFront,hIso⟩ :=
    ActualNativePipingSelectedCapRooms.nativePipingSelectedCapRoomsTarget_holds
      X R β g p y (D.Δ t₀) hβ.continuous hg.continuous hp hy hy₁ hyne hβp hfinite hβunique
  have ht : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos], by linarith [D.etaPos]⟩
  obtain ⟨c,σ,V,dLens,hc,hσsmooth,hV,hVσ,hAxisV,hσγ,hσedge,hSide,hDSource,hDTarget,
    hDForward,_hDInverse,_hDAxis⟩ :=
    ActualNativePipingLensHalfPlaneStrip.nativePipingLensHalfPlaneStripTarget_holds
      γ t₀ ht hγ₁ hγinj.injOn hγsmooth (fun t _ => hγreg t) hγint hγout
  have hσ₀ : σ 0 = p := by simpa only [Complex.ofReal_zero,hγ₀] using hσγ 0
  have hσAxisSource : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source := hAxisV.trans hVσ
  have hσAxisLens : ∀ t ∈ Icc (0 : ℝ) 1, σ (t : ℂ) ∈ complexLens := by
    intro t ht
    exact (hSide (t : ℂ) (hAxisV ⟨t,ht,rfl⟩)).2 (by simpa using ht.2)
  have hStartCompl : IsCompl (mfderiv IPlane JFour β (γ 0)).range
      (((tangentTransport hStart.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) := by
    have aux : ∀ (z : ℂ), z = p → ∀ he : g y = β z,
        IsCompl (mfderiv IPlane JFour β z).range
          (((tangentTransport he).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) := by
      intro z hz he
      subst z
      exact hCompl he
    exact aux (γ 0) hγ₀ hStart.symm
  obtain ⟨_hEndEq,_hNormalRead,hNormal,_hExitNot,_hStartNot⟩ :=
    ActualNativeWhitneyPipingEndpointNormal.nativeWhitneyPipingEndpointNormalTarget_holds
      X ι S g R E i j D C β O hSupport hOff hβ γ y t₀ hStart.symm ht₀ hγ₁ hγsmooth
      (hγreg 0) hγout (by rw [hγ₀]; exact hβrank p (interior_subset hp)) hStartCompl
  let ψ : ℂ → ℂ := fun z => D.Δ (t₀+c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
  let f₁ : ℂ → X := g ∘ ψ
  let βs : ℂ → X := β ∘ σ
  let f₀ : ℂ → X := fun z => g (y+z)
  obtain ⟨Ψ,hΨ₀,hΨy,_hΨinv,hΨTarget,_hΨeq,hf₁Smooth,hf₁Read,_hf₁At,hf₁Edge,hf₁Trans⟩ :=
    ActualNativePipingExitSourceGerm.nativePipingExitSourceGermTarget_holds
      X ι S g R E i j D C β O hSupport hOff hβ γ t₀ c σ ht₀ hγ₁ hc hσsmooth hσγ hσedge
      hNormal U₁ hU₁ hΔU
  obtain ⟨hβsSmooth,hf₀Smooth,hβsRank,hf₀At,hf₀Rank,hStartDisjoint⟩ :=
    ActualNativePipingStripDifferentialInputs.nativePipingStripDifferentialInputsTarget_holds
      X β g σ p y hβ hg hσsmooth hσAxisSource hσAxisLens hβrank hσ₀ hβp.symm (hgrank y hyK)
      (hCompl hβp.symm)
  have hAAxis : ∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = βs (t : ℂ) := by
    intro t ht
    simpa only [βs,Function.comp_apply,hσγ] using hA t ht
  obtain ⟨L,M,δ,_hδ,hMT,hMStrip,hMAxis,_hMThick,_hMBox,hMStart,hMExit⟩ :=
    ActualNativePipingMatchedPhysicalStrip.nativePipingMatchedPhysicalStripTarget_holds
      X A βs f₀ f₁ univ univ Ψ.source isOpen_univ isOpen_univ Ψ.open_source
      hβsSmooth.contMDiffOn hf₀Smooth.contMDiffOn hf₁Smooth (subset_univ _) (mem_univ _) hΨ₀
      hAAxis hβsRank hf₀At hf₀Rank hStartDisjoint hf₁Trans hf₁Edge
  have hMRead : ∀ t ∈ Icc (0 : ℝ) 1, M (axis t) = β (γ t) := by
    intro t ht
    simpa only [βs,Function.comp_apply,hσγ] using (hMAxis t ht).2.1
  obtain ⟨a₀,b₀,ha₀Zero,hb₀Zero,ha₀U,hb₀U,_ha₀b₀,hb₀Ψ,_ha₀Fun,_ha₀Inv,hb₀Fun,_hb₀Inv,
    ha₀Center,hb₀Center,ha₀Read,_hb₀Read⟩ :=
    ActualNativePipingEndpointSourceCharts.nativePipingEndpointSourceChartsTarget_holds
      y L Ψ hΨ₀ U₀ U₁ hU₀ hU₁ hyU (by simpa only [hΨy] using hΔU) hUD
  have hStartFormula : ∀ x ∈ a₀.source, g x = (f₀ ∘ L) (a₀ x) := by
    intro x hx
    exact congrArg g (ha₀Read x hx).symm
  have hExitFormula : ∀ x ∈ b₀.source, g x = f₁ (b₀ x) := by
    intro x hx
    simpa only [hb₀Fun] using (hf₁Read x (hb₀Ψ hx)).symm
  have hMStartFiber : ∀ x ∈ K, g x = M (axis 0) → x = a₀.symm 0 := by
    intro x hx he
    rw [ha₀Center]
    exact hyFiber x hx (he.trans ((hMRead 0 ⟨le_rfl,zero_le_one⟩).trans hStart))
  have hMEndFiber : ∀ x ∈ K, g x = M (axis 1) → x = b₀.symm 0 := by
    intro x hx he
    rw [hb₀Center,hΨy]
    exact hy₁Fiber x hx (he.trans ((hMRead 1 ⟨zero_le_one,le_rfl⟩).trans hEnd))
  have hMInterior : ∀ t ∈ Ioo (0 : ℝ) 1, M (axis t) ∉ g '' K := by
    intro t ht he
    rw [hMRead t ⟨ht.1.le,ht.2.le⟩] at he
    rcases (hCapIff t ⟨ht.1.le,ht.2.le⟩).1 he with h0 | h1
    · exact (ne_of_gt ht.1) h0
    · exact (ne_of_lt ht.2) h1
  obtain ⟨a,b,B,_hBS,hBT,_haFun,_hbFun,haInv,hbInv,_hBFun,_hBInv,
    haZero,hbZero,haAS,hbBS,haBall,hbBall,hab,hAxis,hCover,haStart,hbExit,_hBStrip,hLens⟩ :=
    ActualNativePipingSimultaneousWindows.nativePipingSimultaneousWindowsTarget_holds
      X β hβ γ σ V dLens hV hVσ hAxisV hσγ hDSource hDTarget hDForward
      (fun z hz t ht => hFiber t ht z hz) M (fun t ht => (hMAxis t ht).1) hMStrip
      R g hg a₀ b₀ ha₀Zero hb₀Zero (ha₀U.trans hU₀Ball) (hb₀U.trans hU₁Ball)
      (hUD.mono ha₀U hb₀U) (f₀ ∘ L) f₁ hStartFormula hExitFormula
      (hMStart.mono fun _ h => h.2) (hMExit.mono fun _ h => h.2)
      hMStartFiber hMEndFiber hMInterior
  have haCenter : a.symm 0 = y := (congrFun haInv 0).trans ha₀Center
  have hbCenter : b.symm 0 = D.Δ t₀ := (congrFun hbInv 0).trans (hb₀Center.trans hΨy)
  have haFront : Disjoint a.source (g ⁻¹' (β '' frontier complexLens)) :=
    hFront.mono_left (haAS.trans ha₀U)
  have hBA : B.target ⊆ A.target := hBT.trans hMT
  have hySource : y ∈ a.source := by
    rw [← haCenter]
    exact a.map_target haZero
  have hLensRead : ∀ z ∈ complexLens, β z ∈ B.target →
      ∃ v : ℂ, (v,0) ∈ B.source ∧ v.re ≤ 1 ∧ β z = B (v,0) := by
    intro z hz hzB
    obtain ⟨_hzV,v,_hvV,hvRe,_hvz,hvB,hβB⟩ := hLens z hz hzB
    exact ⟨v,hvB,hvRe,hβB⟩
  obtain ⟨Rsrc,r,hr,Pmove,H,hRsrc,h4r,hr1,hClosed,hMoveSource,hPdef,hPcompact,hPsource,
    hHsmooth,hH₀,hFixed,hRank,hModel,hDouble,hLensIff,hDelete,hProtect⟩ :=
    ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds
      X R g hg hgrank hgInt a b haZero hbZero haBall hbBall hab B (fun t ht => (hAxis t ht).1)
      hCover haStart hbExit β p y Q hLensRead hp ⟨hySource,hyK⟩ hβp
      (fun z hz x hx => hIso z hz x ⟨ha₀U (haAS hx.1),hx.2⟩) (hBA.trans hASafe)
  have hGerm (t : ℝ) (x : ℂ) (hx : x ∉ Pmove) : (H t) =ᶠ[𝓝 x] g := by
    filter_upwards [hPcompact.isClosed.isOpen_compl.mem_nhds hx] with z hz
    exact hFixed t hz
  have hQOutside (x : ℂ) (hx : g x ∈ Q) : x ∉ Pmove := by
    intro hxp
    have hqx : H 0 x ∈ Q := by simpa only [hH₀] using hx
    exact Set.disjoint_left.1 (hProtect 0).1 ⟨x,hxp,rfl⟩ hqx
  have hSphereExact : ∀ t : ℝ, ∀ s : CellBoundary 3, ∀ x : ℂ, S s = H t x ↔ S s = g x := by
    intro t s x
    by_cases hxp : x ∈ Pmove
    · have hS : S s ∈ Q := hSQ ⟨s,rfl⟩
      constructor
      · intro he
        exact False.elim (Set.disjoint_left.1 (hProtect t).1 ⟨x,hxp,rfl⟩ (he ▸ hS))
      · intro he
        exact False.elim (hQOutside x (he ▸ hS) hxp)
    · rw [hFixed t hxp]
  have hFrontGerm : ∀ (t : ℝ) (x : ℂ), g x ∈ β '' frontier complexLens → (H t) =ᶠ[𝓝 x] g := by
    intro t x hx
    apply hGerm t x
    intro hxp
    exact Set.disjoint_left.1 haFront (hPsource hxp) hx
  have hRimGerm : ∀ (t : ℝ) (x : ℂ), x ∈ sphere (0 : ℂ) R → (H t) =ᶠ[𝓝 x] g := by
    intro t x hx
    apply hGerm t x
    intro hxp
    have hb := mem_ball_zero_iff.1 (haBall (hPsource hxp))
    exact (ne_of_lt hb) (mem_sphere_zero_iff_norm.1 hx)
  exact ⟨a,b,B,Rsrc,r,hr,Pmove,H,haZero,hbZero,haCenter,hbCenter,haBall,hbBall,hab,haFront,hBA,
    hAxis,hCover,haStart,hbExit,hLensRead,hRsrc,h4r,hr1,hClosed,hMoveSource,hPdef,hPcompact,hPsource,
    hHsmooth,hH₀,hFixed,hRank,hModel,hDouble,hLensIff,hDelete,hProtect,hSphereExact,
    fun t x hx => hGerm t x (hQOutside x hx),hFrontGerm,hRimGerm⟩

end Poincare4D.ActualNativeWhitneySelectedCapFinger

#print axioms Poincare4D.ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_holds
