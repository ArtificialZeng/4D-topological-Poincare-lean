import NativePipingExitSourceGermLiteral
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativePipingExitSourceGerm
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (lens upper lensUpper)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open CollarFillingInsertion (lens_frontier_iff)
open DifferentialGeometry.Analysis (exists_localInverse_of_hasFDerivAt_equiv)

private theorem exitComplexColumns {w : ℂ} {a b : ℝ} (hw : w ≠ 0)
    (h : a • w + b • (Complex.I * w) = 0) : a = 0 ∧ b = 0 := by
  have hFact : (((a : ℂ) + (b : ℂ) * Complex.I) * w) = 0 := by
    rw [add_mul,mul_assoc,← Complex.real_smul,← Complex.real_smul]
    exact h
  have hSum := (mul_eq_zero.mp hFact).resolve_right hw
  exact ⟨by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re hSum,
    by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im hSum⟩

theorem nativePipingExitSourceGermTarget_holds : nativePipingExitSourceGermTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O hSupport hOff hβ
    γ t₀ c σMap ht₀ _hγ₁ hc hσ hAxis hVertical hNormal U hU hyU y n ψ f₁ βs
  have hTimeStrip : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hTime : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hTimeStrip.1,D.etaPos],by linarith [hTimeStrip.2,D.etaPos]⟩
  have hMiddle : t₀ ∈ Ioo D.l D.u :=
    ⟨by linarith [hTimeStrip.1,D.lowerTime,D.etaPos],
      by linarith [hTimeStrip.2,D.upperTime,D.etaPos]⟩
  obtain ⟨_,_,_,_,_,hDelta,_,hDeltaRegular,hChart⟩ := D.upperChart
  obtain ⟨_,_,_,_,hOverlap⟩ := hChart t₀ hMiddle
  obtain ⟨hWD,hg,_,hyWD,hgy,hKernel⟩ := hOverlap
  let w : ℂ := deriv D.Δ t₀
  have hw : w ≠ 0 := by
    have h := hDeltaRegular t₀ hMiddle
    rwa [fderiv_apply_one_eq_deriv] at h
  let l : ℂ →L[ℝ] ℝ := c • Complex.reCLM
  let s : ℂ → ℝ := fun z => t₀ + l z
  let U₀ := s ⁻¹' Ioo D.l D.u
  have hs : ContDiff ℝ ∞ s := contDiff_const.add l.contDiff
  have hU₀ : IsOpen U₀ := isOpen_Ioo.preimage hs.continuous
  have hs₀ : s 0 = t₀ := by simp [s]
  have hU₀₀ : (0 : ℂ) ∈ U₀ := by
    change s 0 ∈ Ioo D.l D.u
    rwa [hs₀]
  have hψ₀ : ψ 0 = y := by simp [ψ,y]
  let V := U₀ ∩ ψ ⁻¹' (D.WD ∩ U)
  let N : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight n
  have hψU : ContDiffOn ℝ ∞ ψ U₀ := by
    change ContDiffOn ℝ ∞ (fun z => (D.Δ ∘ s) z + N z) U₀
    exact (hDelta.comp hs.contDiffOn (fun _ hz => hz)).add N.contDiff.contDiffOn
  have hV : IsOpen V :=
    hψU.continuousOn.isOpen_inter_preimage hU₀ (hWD.inter hU)
  have hV₀ : (0 : ℂ) ∈ V :=
    ⟨hU₀₀,show ψ 0 ∈ D.WD ∩ U from hψ₀.symm ▸ ⟨hyWD,hyU⟩⟩
  have hsDer : HasFDerivAt s l (0 : ℂ) :=
    (hasFDerivAt_const_add_iff t₀).2 l.hasFDerivAt
  have hDeltaAt := hDelta.contDiffAt (isOpen_Ioo.mem_nhds hMiddle)
  have hDeltaDer : HasDerivAt D.Δ w (s 0) := by
    rw [hs₀]
    exact (hDeltaAt.differentiableAt (by simp)).hasDerivAt
  let J : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).comp l + N
  have hψDer : HasFDerivAt ψ J (0 : ℂ) :=
    (hDeltaDer.hasFDerivAt.comp (0 : ℂ) hsDer).add N.hasFDerivAt
  have hJApply (z : ℂ) : J z = (c*z.re) • w + z.im • (Complex.I*w) := rfl
  have hJInj : Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro z hz
    obtain ⟨ha,hb⟩ := exitComplexColumns hw ((hJApply z).symm.trans hz)
    exact Complex.ext ((mul_eq_zero.mp ha).resolve_left hc) hb
  let Jₑ : ℂ ≃L[ℝ] ℂ :=
    (J.toLinearMap.linearEquivOfInjective hJInj rfl).toContinuousLinearEquiv
  obtain ⟨P,hP₀,hPSub,hPSmooth,hPInvSmooth,hPRead⟩ :=
    exists_localInverse_of_hasFDerivAt_equiv (hψU.mono inter_subset_left) hV hV₀
      (show HasFDerivAt ψ Jₑ.toContinuousLinearMap (0 : ℂ) from hψDer)
  let Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞ := {
    toPartialEquiv := P.toPartialEquiv
    open_source := P.open_source
    open_target := P.open_target
    contMDiffOn_toFun := hPSmooth.contMDiffOn
    contMDiffOn_invFun := hPInvSmooth.contMDiffOn }
  have hΨ₀ : Ψ 0 = y := (hPRead 0).trans hψ₀
  have hTarget : Ψ.target ⊆ D.WD ∩ U := by
    intro x hx
    have h := (hPSub (P.map_target hx)).2
    change ψ (P.symm x) ∈ D.WD ∩ U at h
    have hRead : ψ (P.symm x) = x := (hPRead _).symm.trans (P.right_inv hx)
    exact hRead ▸ h
  have hfOn : ContMDiffOn IPlane JFour ∞ f₁ Ψ.source :=
    hg.comp_contMDiffOn ((hψU.mono (fun z hz => (hPSub hz).1)).contMDiffOn)
  have hShared :
      (fun u : ℝ => f₁ (u : ℂ)) =ᶠ[𝓝 0] fun u => βs (1 + (u : ℂ) * Complex.I) := by
    have hσTime : Continuous (fun u : ℝ => t₀+c*u) := by fun_prop
    have hTimeSet : ∀ᶠ u : ℝ in 𝓝 0, t₀+c*u ∈ Ioo (0 : ℝ) 1 :=
      (isOpen_Ioo.preimage hσTime).mem_nhds (by simpa using hTime)
    filter_upwards [hVertical,hTimeSet] with u hu ht
    let t : unitInterval := ⟨t₀+c*u,ht.1.le,ht.2.le⟩
    let z := planeCoordinates.symm (upper (t₀+c*u))
    have hzPlane : z ∈ planeCoordinates ⁻¹' frontier lens := by
      change planeCoordinates (planeCoordinates.symm (upper (t₀+c*u))) ∈ frontier lens
      rw [planeCoordinates.apply_symm_apply]
      exact (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
    have hzFront : z ∈ frontier complexLens :=
      (planeCoordinates.toHomeomorph.preimage_frontier lens) ▸ hzPlane
    have hOld : β z = g (D.Δ (t₀+c*u)) := by
      calc
        β z = _ := hOff (show z ∈ (closure O)ᶜ from fun hz => hzFront.2 (hSupport hz))
        _ = D.β z := C.twist.whole_frontier_fixed 1 hzPlane
        _ = g (D.Δ (t₀+c*u)) := (D.boundaryRead (t₀+c*u) t.property).2
    change g (D.Δ (t₀+c*(u : ℂ).re) + (u : ℂ).im • n) =
      β (σMap (1 + (u : ℂ) * Complex.I))
    rw [hu]
    simpa only [Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero] using hOld.symm
  have hSame : f₁ 0 = βs 1 := by simpa using hShared.self_of_nhds
  have hAxis₁ : σMap (1 : ℂ) = γ 1 := by simpa using hAxis 1
  have hCenter : g y = β (γ 1) := by
    change g (ψ 0) = β (σMap 1) at hSame
    rwa [hψ₀,hAxis₁] at hSame
  have hβs : ContMDiff IPlane JFour ∞ βs := hβ.comp hσ.contMDiff
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour βs 1
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g y
  have hψMF : mfderiv IPlane IPlane ψ 0 = J := by
    rw [mfderiv_eq_fderiv,hψDer.fderiv]
    rfl
  have hfMF : mfderiv IPlane JFour f₁ 0 = B.comp J := by
    have h := mfderiv_comp (0 : ℂ)
      (hg.mdifferentiableAt (x := ψ 0) (by simp))
      hψDer.differentiableAt.mdifferentiableAt
    rw [hψMF,hψ₀] at h
    exact h
  let Rℂ : ℝ → ℂ := fun u => (u : ℂ)
  have hRDer (u : ℝ) : HasFDerivAt Rℂ Complex.ofRealCLM u :=
    Complex.ofRealCLM.hasFDerivAt
  have hRJet (u : ℝ) : mfderiv 𝓘(ℝ,ℝ) IPlane Rℂ u (1 : ℝ) = (1 : ℂ) := by
    rw [mfderiv_eq_fderiv,(hRDer u).fderiv]
    rfl
  have hAxisMap : βs ∘ Rℂ = β ∘ γ := by
    funext u
    exact congrArg β (hAxis u)
  have hAReal : mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) 1 (1 : ℝ) = A (1 : ℂ) := by
    rw [← hAxisMap]
    have h := mfderiv_comp_apply (1 : ℝ)
      (hβs.mdifferentiableAt (x := Rℂ 1) (by simp))
      (hRDer 1).differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [hRJet,show Rℂ 1 = 1 by simp [Rℂ]] at h
    exact h
  let V₁ : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  let Q : ℝ → ℂ := fun u => 1 + V₁ u
  have hQEq (u : ℝ) : Q u = 1 + (u : ℂ)*Complex.I := by
    change 1 + u • Complex.I = _
    rw [Complex.real_smul]
  have hQ₀ : Q 0 = 1 := by simp [Q]
  have hQDer : HasFDerivAt Q V₁ 0 :=
    (hasFDerivAt_const_add_iff (1 : ℂ)).2 V₁.hasFDerivAt
  have hQJet : mfderiv 𝓘(ℝ,ℝ) IPlane Q 0 (1 : ℝ) = Complex.I := by
    rw [mfderiv_eq_fderiv,hQDer.fderiv]
    change (1 : ℝ) • Complex.I = Complex.I
    exact one_smul ℝ _
  have hSharedQ : f₁ ∘ Rℂ =ᶠ[𝓝 (0 : ℝ)] βs ∘ Q :=
    hShared.mono fun u hu => by simpa only [Function.comp_apply,hQEq] using hu
  have hFAt : MDifferentiableAt IPlane JFour f₁ 0 :=
    (hfOn.contMDiffAt (Ψ.open_source.mem_nhds hP₀)).mdifferentiableAt (by simp)
  have hRZero : Rℂ 0 = 0 := by simp [Rℂ]
  have hFReal : mfderiv 𝓘(ℝ,ℝ) JFour (f₁ ∘ Rℂ) 0 (1 : ℝ) = B (c • w) := by
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hFAt
      (hRDer 0).differentiableAt.mdifferentiableAt hRZero (1 : ℝ)
    rw [hRJet,hfMF] at h
    change _ = B (J (1 : ℂ)) at h
    have hJOne : J (1 : ℂ) = c • w := by simp [hJApply]
    exact h.trans (congrArg B hJOne)
  have hBImag : mfderiv 𝓘(ℝ,ℝ) JFour (βs ∘ Q) 0 (1 : ℝ) = A Complex.I := by
    have h := mfderiv_comp_apply (0 : ℝ)
      (hβs.mdifferentiableAt (x := Q 0) (by simp))
      hQDer.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [hQJet,hQ₀] at h
    exact h
  have hSharedJet : mfderiv 𝓘(ℝ,ℝ) JFour (f₁ ∘ Rℂ) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℝ) JFour (βs ∘ Q) 0 (1 : ℝ) := by
    have h : mfderiv 𝓘(ℝ,ℝ) JFour (f₁ ∘ Rℂ) 0 =
        (tangentSpaceCast JFour ((βs ∘ Q) 0) ((f₁ ∘ Rℂ) 0)).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,ℝ) JFour (βs ∘ Q) 0) := hSharedQ.mfderiv_eq
    exact DFunLike.congr_fun h (1 : ℝ)
  have hAImag : A Complex.I = B (c • w) :=
    hBImag.symm.trans (hSharedJet.symm.trans hFReal)
  have hFImag : mfderiv IPlane JFour f₁ 0 Complex.I = B n := by
    rw [hfMF]
    change B (J Complex.I) = B n
    simp [hJApply,n,w]
  let localChart := PartialDiffeomorph.isLocalDiffeomorphAt JFour TubeModel ∞ D.ΦD.symm hgy
  let L := localChart.mfderivToContinuousLinearEquiv (by simp)
  let K : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp L.toContinuousLinearMap
  have hProj (v : TangentSpace JFour (g y)) :
      K v = 0 ↔ v ∈ LinearMap.range B.toLinearMap := hKernel v
  have hKReal : K (A (1 : ℂ)) ≠ 0 := by
    change (mfderiv JFour TubeModel D.ΦD.symm (g y) (A (1 : ℂ))).2 ≠ 0
    rw [hCenter, ← hAReal]
    exact hNormal
  have hKImag : K (A Complex.I) = 0 := (hProj _).2 ⟨c • w,hAImag.symm⟩
  have hKExit : K (B n) = 0 := (hProj _).2 ⟨n,rfl⟩
  let P₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (L.toContinuousLinearMap.comp B)
  have hP₁Surj : Surjective P₁ := by
    intro z
    let v := L.symm (z,0)
    have hLv : L v = (z,0) := L.apply_symm_apply _
    have hKv : K v = 0 := by
      change (L v).2 = 0
      rw [hLv]
    obtain ⟨u,hu⟩ := (hProj v).1 hKv
    change B u = v at hu
    refine ⟨u,?_⟩
    change (L (B u)).1 = z
    rw [hu,hLv]
  have hP₁Inj : Injective P₁ :=
    LinearMap.injective_iff_surjective.mpr hP₁Surj
  have hBInj : Injective B :=
    fun _ _ he => hP₁Inj (congrArg (fun u => (L u).1) he)
  have hExit : mfderiv IPlane JFour f₁ 0 Complex.I ∉ LinearMap.range A.toLinearMap := by
    rw [hFImag]
    rintro ⟨z,hz⟩
    change ℂ at z
    change A z = B n at hz
    have hExpand : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hLin : K (A z) = z.re • K (A (1 : ℂ)) := by
      let L₀ := K.comp A
      change L₀ z = z.re • L₀ (1 : ℂ)
      have hL₀ : L₀ Complex.I = 0 := hKImag
      calc
        L₀ z = L₀ (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L₀ hExpand
        _ = _ := by rw [map_add,map_smul,map_smul,hL₀,smul_zero,add_zero]
    have hCoeff : z.re = 0 := by
      have h := congrArg K hz
      rw [hLin,hKExit] at h
      exact (smul_eq_zero.mp h).resolve_right hKReal
    have hPure : z = z.im • Complex.I := by
      simpa only [hCoeff,zero_smul,zero_add] using hExpand
    have hBEqual : B ((z.im*c) • w) = B n := by
      calc
        B ((z.im*c) • w) = z.im • B (c • w) := by rw [mul_smul,map_smul]
        _ = z.im • A Complex.I := congrArg (fun v => z.im • v) hAImag.symm
        _ = A (z.im • Complex.I) := (map_smul A _ _).symm
        _ = A z := congrArg A hPure.symm
        _ = _ := hz
    have hSource : (z.im*c) • w = Complex.I*w := hBInj hBEqual
    have hBad : (-(z.im*c)) • w + (1 : ℝ) • (Complex.I*w) = 0 := by
      rw [one_smul,← hSource,neg_smul,neg_add_cancel]
    exact one_ne_zero (exitComplexColumns hw hBad).2
  exact ⟨Ψ,hP₀,hΨ₀,hΨ₀ ▸ Ψ.left_inv hP₀,hTarget,fun z _ => hPRead z,hfOn,
    fun x hx => congrArg g ((hPRead (Ψ.symm x)).symm.trans (Ψ.right_inv hx)),
    hSame,hShared,hExit⟩

end Poincare4D.ActualNativePipingExitSourceGerm

#print axioms Poincare4D.ActualNativePipingExitSourceGerm.nativePipingExitSourceGermTarget_holds
