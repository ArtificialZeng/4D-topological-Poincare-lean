import NativeWhitneyPipingEndpointNormalLiteral
import NativeWhitneyLensSeamCoordinatesCore
import NativeWhitneyLowerTwistFitCalculus
import NativePairDerivativeAlgebra
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyPipingEndpointNormal
open WholeWhitneyCollar (Plane lens upper lensUpper planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualSupport)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitSource_coord lowerTwistFitSupport)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyLensSeamCoordinates
  (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyCollarPaste (nativeEdgeStrip)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualImmersionSelfPairs (tangentTransport)
open ActualLocalPairTransversality (tangentTransport_apply_native)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

/-- The end velocity is read in the original cap chart after passing through
the true upper strip, while the start uses the actual complementary cap pair. -/
theorem nativeWhitneyPipingEndpointNormalTarget_holds :
    nativeWhitneyPipingEndpointNormalTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O d hSupport hOff hSmooth γ y t₀ h₀
    ht₀ hγ₁ hγ hReg hOut hRank hCompl v₀ v₁
  have hTimeStrip : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hTime : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hTimeStrip.1,D.etaPos],by linarith [hTimeStrip.2,D.etaPos]⟩
  have hTimeMiddle : t₀ ∈ Ioo D.l D.u :=
    ⟨by linarith [hTimeStrip.1,D.lowerTime,D.etaPos],
      by linarith [hTimeStrip.2,D.upperTime,D.etaPos]⟩
  let t : unitInterval := ⟨t₀,hTime.1.le,hTime.2.le⟩
  let q := planeCoordinates.symm (upper t₀)
  have hUpperFront : upper t₀ ∈ frontier lens :=
    (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hqFrontPlane : q ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm (upper t₀)) ∈ frontier lens
    rwa [planeCoordinates.apply_symm_apply]
  have hFrontEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hqFront : q ∈ frontier complexLens := hFrontEq ▸ hqFrontPlane
  have hqOff : q ∉ closure O := fun h => hqFront.2 (hSupport h)
  have hqOutside : q ∉ lowerTwistActualSupport C.δ := by
    rintro ⟨w,hw,he⟩
    have hFront : lowerTwistFitSource C.δ w ∈ planeCoordinates ⁻¹' frontier lens :=
      he.symm ▸ hqFrontPlane
    have hZero := ((C.twist.fit.source_side w (C.twist.fit.support_in_domain hw)).2.1).mp hFront
    have hRead : planeCoordinates q = (1/2+C.δ*(w.1-1/2),C.δ*w.2) :=
      (congrArg planeCoordinates he).symm.trans (lowerTwistFitSource_coord C.δ w)
    have hSnd := congrArg Prod.snd hRead
    change (planeCoordinates (planeCoordinates.symm (upper t₀))).2 = C.δ*w.2 at hSnd
    rw [planeCoordinates.apply_symm_apply,hZero,mul_zero] at hSnd
    have hp : 0 < (upper t₀).2 := mul_pos hTime.1 (sub_pos.mpr hTime.2)
    exact hp.ne' hSnd
  have hRelative : β =ᶠ[𝓝 q] d := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show q ∈ (closure O)ᶜ from hqOff)]
      with x hx
    exact hOff hx
  have hUnchanged : β =ᶠ[𝓝 q] D.β :=
    hRelative.trans (C.twist.exterior_germ q hqOutside)
  obtain ⟨hSeamSmooth,hSeamInv,hSeamAxis⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds.1 true
  let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart true
  let ρ : ℝ → Plane := seamEdgeChart true ∘ (planeCoordinates ∘ γ)
  have hρ : ContDiff ℝ ∞ ρ := hSeamSmooth.comp (planeCoordinates.contDiff.comp hγ)
  have hAxis : seamEdgeChart true (t₀,0) = upper t₀ := hSeamAxis t₀
  have hρ₁ : ρ 1 = (t₀,0) := by
    change seamEdgeChart true (planeCoordinates (γ 1)) = (t₀,0)
    rw [hγ₁,planeCoordinates.apply_symm_apply,← hAxis,hSeamInv]
  have hFR (s : ℝ) : F (ρ s) = γ s := by
    change planeCoordinates.symm (seamEdgeChart true (seamEdgeChart true (planeCoordinates (γ s)))) = γ s
    rw [hSeamInv,planeCoordinates.symm_apply_apply]
  have hBand : (t₀,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
    ⟨ht₀,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
  have hStrip : (t₀,0) ∈ nativeEdgeStrip D.η D.δ :=
    ⟨hTimeStrip,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
  have hOpenStrip : IsOpen (nativeEdgeStrip D.η D.δ) := isOpen_Ioo.prod isOpen_Ioo
  have hOpenProtect : IsOpen (seamEdgeChart true ⁻¹' interior D.K) :=
    isOpen_interior.preimage hSeamSmooth.continuous
  have hProtect : (t₀,0) ∈ seamEdgeChart true ⁻¹' interior D.K := by
    change seamEdgeChart true (t₀,0) ∈ interior D.K
    rw [hAxis]
    exact D.frontierK hUpperFront
  have hGerm : D.β ∘ F =ᶠ[𝓝 (t₀,0)] D.Q := by
    filter_upwards [hOpenStrip.mem_nhds hStrip,hOpenProtect.mem_nhds hProtect] with z hz hK
    calc
      D.β (F z) = D.H (seamEdgeChart true z) := D.protectedRead _ (interior_subset hK)
      _ = D.Q (seamEdgeChart true (seamEdgeChart true z)) := D.upperCollar ⟨z,hz,rfl⟩
      _ = D.Q z := congrArg D.Q (hSeamInv z)
  have hγT : Tendsto γ (𝓝 1) (𝓝 q) := by
    rw [show q = γ 1 from hγ₁.symm]
    exact hγ.continuous.continuousAt.tendsto
  have hρT : Tendsto ρ (𝓝 1) (𝓝 (t₀,0)) := by
    rw [← hρ₁]
    exact hρ.continuous.continuousAt.tendsto
  have hArcGerm : β ∘ γ =ᶠ[𝓝 1] D.Q ∘ ρ := by
    filter_upwards [hUnchanged.comp_tendsto hγT,hGerm.comp_tendsto hρT] with s hβs hQs
    change β (γ s) = D.Q (ρ s)
    change D.β (F (ρ s)) = D.Q (ρ s) at hQs
    rw [hFR] at hQs
    exact hβs.trans hQs
  have hEnd : β (γ 1) = D.Q (t₀,0) := by
    have h := hArcGerm.eq_of_nhds
    change β (γ 1) = D.Q (ρ 1) at h
    rwa [hρ₁] at h
  have hUpperAxis : D.Q (t₀,0) = g (D.Δ t₀) := D.upperRegular.axis t₀ hTimeStrip
  have h₁ : g (D.Δ t₀) = β (γ 1) := (hEnd.trans hUpperAxis).symm
  have hΦT : D.Q (t₀,0) ∈ D.ΦD.target := (D.upperJet.target_and_sheet _ hBand).1
  have hΦ : ContMDiffAt JFour TubeModel ∞ D.ΦD.symm (D.Q (t₀,0)) :=
    D.ΦD.symm.contMDiffOn.contMDiffAt (D.ΦD.open_target.mem_nhds hΦT)
  have hOpenBand : IsOpen (edgeBand (D.η/2) (1-D.η/2) D.δ) := isOpen_Ioo.prod isOpen_Ioo
  have hQ : ContMDiffAt planeModel JFour ∞ D.Q (t₀,0) :=
    D.upperRegular.smooth.contMDiffAt
      (hOpenBand.mem_nhds (show (t₀,0) ∈ edgeBand (D.η/2) (1-D.η/2) D.δ from hStrip))
  let read : Plane → ℂ × ℂ := D.ΦD.symm ∘ D.Q
  have hReadM : ContMDiffAt planeModel TubeModel ∞ read (t₀,0) := hΦ.comp _ hQ
  have hRead : ContDiffAt ℝ ∞ read (t₀,0) := by
    have hRead₁ : ContMDiffAt planeModel IPlane ∞ (Prod.fst ∘ read) (t₀,0) := hReadM.fst
    have hRead₂ : ContMDiffAt planeModel IPlane ∞ (Prod.snd ∘ read) (t₀,0) := hReadM.snd
    exact hRead₁.contDiffAt.prodMk hRead₂.contDiffAt
  let L := fderiv ℝ read (t₀,0)
  have hAxisDer : HasDerivAt (fun x : ℝ => (x,(0 : ℝ))) ((1,0) : Plane) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ))
  have hReadAxis : HasDerivAt (fun x : ℝ => read (x,0)) (L (1,0)) t₀ :=
    (hRead.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀ hAxisDer
  have hNormalAxis : HasDerivAt (fun x : ℝ => (read (x,0)).2) (L (1,0)).2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t₀ hReadAxis
  have hAxisZero : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 t₀] (fun x : ℝ => (read (x,0)).2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with x hx
    exact (congrArg Prod.snd (D.upperJet.axis_and_jet x hx).1).symm
  have hLong : (L (1,0)).2 = 0 :=
    (hNormalAxis.congr_of_eventuallyEq hAxisZero).unique (hasDerivAt_const t₀ (0 : ℂ))
  have hIn : (L (0,1)).2 = D.νD t₀ := (D.upperJet.axis_and_jet t₀ ht₀).2
  let w := deriv ρ 1
  have hρDeriv : HasDerivAt ρ w 1 := (hρ.differentiable (by simp) 1).hasDerivAt
  have hSndρ : HasDerivAt (Prod.snd ∘ ρ) w.2 1 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 1 hρDeriv
  have hSndEq : Prod.snd ∘ ρ = fun s => -(pipingUpperHeight ∘ γ) s := by
    funext s
    change (planeCoordinates (γ s)).1 * (1-(planeCoordinates (γ s)).1) -
      (planeCoordinates (γ s)).2 =
      -((planeCoordinates (γ s)).2 - (planeCoordinates (γ s)).1*(1-(planeCoordinates (γ s)).1))
    ring
  have hSndVel : w.2 = -deriv (pipingUpperHeight ∘ γ) 1 := by
    rw [← hSndρ.deriv, hSndEq]
    exact deriv.neg
  have hW : w = w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane) := by
    ext <;> simp
  have hNormalW : (L w).2 = (-deriv (pipingUpperHeight ∘ γ) 1) • D.νD t₀ := by
    calc
      (L w).2 = (L (w.1 • ((1,0) : Plane) + w.2 • ((0,1) : Plane))).2 :=
        congrArg (fun u => (L u).2) hW
      _ = w.1 • (L (1,0)).2 + w.2 • (L (0,1)).2 := by rw [map_add,map_smul,map_smul]; rfl
      _ = (-deriv (pipingUpperHeight ∘ γ) 1) • D.νD t₀ := by rw [hLong,hIn,hSndVel,smul_zero,zero_add]
  have hReadρ : HasDerivAt (read ∘ ρ) (L w) 1 := by
    have hF : HasFDerivAt read L (ρ 1) := by
      rw [hρ₁]
      exact (hRead.differentiableAt (by simp)).hasFDerivAt
    exact hF.comp_hasDerivAt 1 hρDeriv
  let c : ℝ → ℂ × ℂ := D.ΦD.symm ∘ (β ∘ γ)
  let n : ℝ → ℂ := Prod.snd ∘ c
  have hnGerm : n =ᶠ[𝓝 1] Prod.snd ∘ (read ∘ ρ) :=
    hArcGerm.mono fun _ h => congrArg (fun x => (D.ΦD.symm x).2) h
  have hn : deriv n 1 = (L w).2 := by
    have hD : HasDerivAt (Prod.snd ∘ (read ∘ ρ)) (L w).2 1 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 1 hReadρ
    exact (hD.congr_of_eventuallyEq hnGerm).deriv
  have hγM : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ γ := hγ.contMDiff
  have hArc : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β ∘ γ) := hSmooth.comp hγM
  have hΦEnd : ContMDiffAt JFour TubeModel ∞ D.ΦD.symm (β (γ 1)) := hEnd.symm ▸ hΦ
  have hCAt : ContMDiffAt 𝓘(ℝ,ℝ) TubeModel ∞ c 1 := hΦEnd.comp 1 hArc.contMDiffAt
  have hProjection : deriv n 1 = (mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ)).2 := by
    have hSndAt : MDifferentiableAt TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1) :=
      mdifferentiableAt_snd
    have hChain := mfderiv_comp_apply (1 : ℝ)
      hSndAt (hCAt.mdifferentiableAt (by simp)) (1 : ℝ)
    have hEq : mfderiv 𝓘(ℝ,ℝ) IPlane n 1 = fderiv ℝ n 1 := mfderiv_eq_fderiv
    have hSnd : mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1) =
        ContinuousLinearMap.snd ℝ ℂ ℂ := mfderiv_snd
    change mfderiv 𝓘(ℝ,ℝ) IPlane n 1 (1 : ℝ) =
      mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1)
        (mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ)) at hChain
    rw [hEq,hSnd] at hChain
    change (fderiv ℝ n 1) (1 : ℝ) = (mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ)).2 at hChain
    rwa [fderiv_apply_one_eq_deriv] at hChain
  have hChainEnd : mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ) =
      mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁ :=
    mfderiv_comp_apply (1 : ℝ) (hΦEnd.mdifferentiableAt (by simp))
      (hArc.mdifferentiableAt (by simp)) (1 : ℝ)
  have hValue : (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 =
      (-deriv (pipingUpperHeight ∘ γ) 1) • D.νD t₀ :=
    ((congrArg Prod.snd hChainEnd).symm.trans hProjection.symm).trans (hn.trans hNormalW)
  have hNormalNe : (mfderiv JFour TubeModel D.ΦD.symm (β (γ 1)) v₁).2 ≠ 0 := by
    rw [hValue]
    exact smul_ne_zero (neg_ne_zero.mpr hOut.ne') (D.upperJet.normal_ne_zero t₀)
  have hRangeEnd : v₁ ∉ (((tangentTransport h₁).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g (D.Δ t₀))).range) := by
    rintro ⟨u,hu⟩
    have hNative : (mfderiv IPlane JFour g (D.Δ t₀)) u = v₁ := by
      change tangentTransport h₁ ((mfderiv IPlane JFour g (D.Δ t₀)) u) = v₁ at hu
      exact (tangentTransport_apply_native h₁ ((mfderiv IPlane JFour g (D.Δ t₀)) u)).symm.trans hu
    obtain ⟨_,_,_,_,_,_,_,_,hChart⟩ := D.upperChart
    obtain ⟨_,_,_,_,hOverlap⟩ := hChart t₀ hTimeMiddle
    have hKernel := hOverlap.2.2.2.2.2 v₁
    have hZero := hKernel.mpr ⟨u,hNative⟩
    rw [h₁] at hZero
    exact hNormalNe hZero
  let A := mfderiv IPlane JFour β (γ 0)
  have hVel₀ : v₀ = A (deriv γ 0) := by
    dsimp only [v₀]
    rw [mfderiv_comp (0 : ℝ) (hSmooth.mdifferentiableAt (by simp)) (hγM.mdifferentiableAt (by simp))]
    change A (mfderiv 𝓘(ℝ,ℝ) IPlane γ 0 (1 : ℝ)) = _
    rw [mfderiv_eq_fderiv]
    change A ((fderiv ℝ γ 0) (1 : ℝ)) = A (deriv γ 0)
    exact congrArg (fun z : ℂ => A z) fderiv_apply_one_eq_deriv
  have hRangeStart : v₀ ∉ (((tangentTransport h₀).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g y)).range) := by
    intro hCap
    have hLens : v₀ ∈ A.range := ⟨deriv γ 0,hVel₀.symm⟩
    have hBoth : v₀ ∈ A.range ⊓ (((tangentTransport h₀).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range) := ⟨hLens,hCap⟩
    change IsCompl A.range _ at hCompl
    rw [hCompl.disjoint.eq_bot] at hBoth
    have hZero : v₀ = 0 := by simpa using hBoth
    exact hReg (hRank ((hVel₀.symm.trans hZero).trans (map_zero _).symm))
  exact ⟨h₁,hValue,hNormalNe,hRangeEnd,hRangeStart⟩

end Poincare4D.ActualNativeWhitneyPipingEndpointNormal
#print axioms Poincare4D.ActualNativeWhitneyPipingEndpointNormal.nativeWhitneyPipingEndpointNormalTarget_holds
