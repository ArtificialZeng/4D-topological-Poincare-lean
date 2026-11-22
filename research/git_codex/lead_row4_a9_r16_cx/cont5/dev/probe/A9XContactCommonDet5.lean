import A9XContactNativeDet5
import A9XCoreImmersion5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def coreMeetGauge {Q : LevelTree} (a : PortIndex Q 1) (u : Plane) : Plane :=
  rightArmSource a (u.re,u.im)

private theorem coreMeetGauge_regular {Q : LevelTree} (a : PortIndex Q 1) :
    DifferentiableAt ℝ (coreMeetGauge a) rightArmCorePlaneParam ∧
      Function.Surjective (fderiv ℝ (coreMeetGauge a) rightArmCorePlaneParam) := by
  let B : Plane →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
  have hB : Function.Surjective B := by
    rintro ⟨x,y⟩
    exact ⟨⟨x,y⟩,rfl⟩
  have hϕ := rightArmSource_regular a rightArmContactParam (by norm_num [rightArmContactParam])
  have hd₀ : HasFDerivAt (rightArmSource a) (fderiv ℝ (rightArmSource a) rightArmContactParam)
      (B rightArmCorePlaneParam) := (hϕ.1.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (coreMeetGauge a)
      ((fderiv ℝ (rightArmSource a) rightArmContactParam).comp B) rightArmCorePlaneParam :=
    hd₀.comp rightArmCorePlaneParam B.hasFDerivAt
  exact ⟨hd.differentiableAt,hd.fderiv.symm ▸ hϕ.2.2.comp hB⟩

private def unscaleGeneratorCLM : FourSpace →L[ℝ] FourSpace :=
  ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((16/3 : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem joinedCore_rootContact_determinant {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) :
    let p := rightArmTorusParam a
    let z := rightArmSource a rightArmContactParam
    let T := joinedTorus a
    let F := sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
      inwardTorusSource T p (T p)
    let G := fun w : Plane => C.chart (T p).val.val (joinedCore a w).val.val
    LinearMap.det ((fderiv ℝ F (inwardTorusSource.chart p p)).coprod (fderiv ℝ G z)).toLinearMap ≠ 0 := by
  let p := rightArmTorusParam a
  let z := rightArmSource a rightArmContactParam
  let x := inwardTorusSource.chart p p
  let y := rightArmCorePlaneParam
  let T := joinedTorus a
  let u := (T p).val
  let e := strictNativeChart a
  let F := sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
    inwardTorusSource T p (T p)
  let G := fun w : Plane => C.chart u.val (joinedCore a w).val.val
  let F₀ := rightArmTorusNativeSheet a
  let G₀ := rightArmCoreNativeSheet a
  let A := coreMeetGauge a
  have hu : u.val ∈ e.target := Row34R3.inwardTorus_in_nativeChart Q a _ _ p
  let w : strictStrip := ⟨e.symm u.val,strictNativeChart_source a ▸ e.map_target hu⟩
  have hw : strictNative a w = u.val :=
    (strictNativeChart_apply a w).symm.trans (e.right_inv hu)
  let H₀ := C.chart u.val ∘ e
  let H := H₀ ∘ unscaleGenerator
  have hW : strictNative a w ∈ C.regular := by
    rw [hw]
    exact hcover u (inwardTorus_off_boundary S a _ _ p)
  have hH₀ : DifferentiableAt ℝ H₀ w.val ∧
      Function.Bijective (fderiv ℝ H₀ w.val) := by
    simpa only [hw] using normalize_to_compatible_rank S C hC a w hW
  have hp := (inwardTorusSource.chart p).left_inv (inwardTorusSource.mem_source p (mem_univ p))
  have hroot : F₀ x = stripScaling w.val := by
    change coreRawRead a (T ((inwardTorusSource.chart p).symm x)).val = _
    rw [show (inwardTorusSource.chart p).symm x = p from hp]
    rfl
  have hscale (v : FourSpace) : unscaleGenerator (stripScaling v) = v :=
    stripScaling_inj5 (stripScaling_unscaleGenerator _)
  have h0 : F₀ x = G₀ y := by
    change coreRawRead a (T ((inwardTorusSource.chart p).symm x)).val =
      coreRawRead a (joinedCore a z).val
    rw [show (inwardTorusSource.chart p).symm x = p from hp,rightArmContact_actual a]
  have hc : unscaleGenerator (F₀ x) = w.val := hroot ▸ hscale w.val
  have hH' : HasFDerivAt H ((fderiv ℝ H₀ w.val).comp unscaleGeneratorCLM) (F₀ x) := by
    have h₁ : HasFDerivAt H₀ (fderiv ℝ H₀ w.val) (unscaleGenerator (F₀ x)) :=
      hc.symm ▸ hH₀.1.hasFDerivAt
    exact h₁.comp _ unscaleGeneratorCLM.hasFDerivAt
  have hH : Function.Injective (fderiv ℝ H (F₀ x)) := by
    rw [hH'.fderiv]
    exact hH₀.2.1.comp (fun v t he => by
      change unscaleGenerator v = unscaleGenerator t at he
      simpa only [stripScaling_unscaleGenerator] using congrArg stripScaling he)
  have hread (v : Handle Q) (hv : v ∈ e.target) :
      H (stripScaling (e.symm v)) = C.chart u.val v := by
    change C.chart u.val (e (unscaleGenerator (stripScaling (e.symm v)))) = _
    rw [hscale,e.right_inv hv]
  have hF : F = H ∘ F₀ := by
    funext v
    let q := (inwardTorusSource.chart p).symm v
    change C.chart u.val (T q).val.val = H (stripScaling (e.symm (T q).val.val))
    exact (hread _ (Row34R3.inwardTorus_in_nativeChart Q a _ _ q)).symm
  have hG : G ∘ A =ᶠ[𝓝 y] H ∘ G₀ := by
    let B : Plane → ℝ × ℝ := fun u => (u.re,u.im)
    have hB : Continuous B := Complex.continuous_re.prodMk Complex.continuous_im
    have ht : Filter.Tendsto B (𝓝 y) (𝓝 rightArmContactParam) := hB.continuousAt
    filter_upwards [ht.eventually (joinedRightArm_native_germ a)] with v hv
    obtain ⟨hs,he⟩ := hv
    let k : strictStrip := ⟨_,hs⟩
    have he' : (joinedCore a (A v)).val = strictStageRead a k := he
    have hk : (joinedCore a (A v)).val.val ∈ e.target := by
      rw [he',strictNativeChart_target]
      exact ⟨k,rfl⟩
    exact (hread (joinedCore a (A v)).val.val hk).symm
  have hfd := (rightArmTorusNativeSheet_regular a).1
  have hgd : DifferentiableAt ℝ G₀ y := by
    let B : Plane →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod Complex.imCLM
    have hr := (rightArmRaw_regular (Q.sign 1 a.1 a.2) rightArmContactParam
      (by norm_num [rightArmContactParam])).1
    have hd : DifferentiableAt ℝ (rightArmRaw (Q.sign 1 a.1 a.2) ∘ B) y :=
      (hr.differentiableAt (by simp)).comp y B.differentiableAt
    have he : G₀ =ᶠ[𝓝 y] rightArmRaw (Q.sign 1 a.1 a.2) ∘ B := rightArmCoreNativeSheet_germ a
    exact hd.congr_of_eventuallyEq he
  have hgd' : DifferentiableAt ℝ G z := by
    have hg := (joinedCore_stage_to_root_regular S C hC hcover a z
      (joinedCore_regular_at_contact S a)).1
    rw [rightArmContact_actual a] at hg
    exact hg.differentiableAt (by simp)
  have hfderiv : fderiv ℝ F x = (fderiv ℝ H (F₀ x)).comp (fderiv ℝ F₀ x) := by
    rw [hF,fderiv_comp x hH'.differentiableAt hfd]
  have hA' : DifferentiableAt ℝ A y ∧ Function.Surjective (fderiv ℝ A y) := coreMeetGauge_regular a
  obtain ⟨hAd,hAs⟩ := hA' 
  have hgderiv : (fderiv ℝ G z).comp (fderiv ℝ A y) =
      (fderiv ℝ H (F₀ x)).comp (fderiv ℝ G₀ y) := by
    have hdH : DifferentiableAt ℝ H (G₀ y) := h0 ▸ hH'.differentiableAt
    have haz : A y = z := rfl
    have hdG : DifferentiableAt ℝ G (A y) := haz.symm ▸ hgd'
    calc
      _ = fderiv ℝ (G ∘ A) y := by rw [fderiv_comp y hdG hAd,haz]
      _ = fderiv ℝ (H ∘ G₀) y := hG.fderiv_eq
      _ = _ := by rw [fderiv_comp y hdH hgd,h0]
  have hN : Function.Injective ((fderiv ℝ F₀ x).coprod (fderiv ℝ G₀ y)) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ht
    exact rightArmNative_determinant_ne_zero a (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ht)
  change LinearMap.det ((fderiv ℝ F x).coprod (fderiv ℝ G z)).toLinearMap ≠ 0
  intro he
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
  apply LinearMap.ker_eq_bot.mpr
  rintro ⟨v,w₁⟩ ⟨v',w₂⟩ h
  obtain ⟨k,hk⟩ := hAs w₁
  obtain ⟨k',hk'⟩ := hAs w₂
  have h₁ := congrArg (fun D : Plane →L[ℝ] FourSpace => D k) hgderiv
  have h₂ := congrArg (fun D : Plane →L[ℝ] FourSpace => D k') hgderiv
  simp only [ContinuousLinearMap.comp_apply,hk,hk'] at h₁ h₂
  change fderiv ℝ F x v + fderiv ℝ G z w₁ = fderiv ℝ F x v' + fderiv ℝ G z w₂ at h
  rw [h₁,h₂,hfderiv] at h
  simp only [ContinuousLinearMap.comp_apply,← map_add] at h
  have he₁ : (v,k) = (v',k') := hN (hH h)
  have hh : k = k' := congrArg Prod.snd he₁
  rw [← hh] at hk'
  have hv : v = v' := congrArg Prod.fst he₁
  exact Prod.ext hv (hk.symm.trans hk')

end Poincare4D.A9X
