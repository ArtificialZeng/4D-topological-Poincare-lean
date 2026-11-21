import A9XPositiveGerm4
import A9XSeamCurvature4
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open GlobalSelfPlumbing (portRadius)

private def re₁ : FourSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
private def im₁ : FourSpace →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
private def re₂ : FourSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
private def im₂ : FourSpace →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem scalar_kernel (L : ℂ →L[ℝ] ℝ) :
    ∃ v : ℂ, v ≠ 0 ∧ L v = 0 := by
  by_cases h₁ : L 1 = 0
  · exact ⟨1,one_ne_zero,h₁⟩
  · let v : ℂ := L Complex.I • (1 : ℂ) - L 1 • Complex.I
    have hn : v ≠ 0 := by
      intro h
      apply h₁
      have he := congrArg Complex.im h
      simpa only [v,Complex.sub_im,Complex.smul_im,Complex.one_im,smul_eq_mul,mul_zero,
        Complex.I_im,mul_one,zero_sub,Complex.zero_im,neg_eq_zero] using he
    refine ⟨v,hn,?_⟩
    change L (L Complex.I • (1 : ℂ) - L 1 • Complex.I) = 0
    rw [map_sub,map_smul,map_smul]
    change L Complex.I * L 1 - L 1 * L Complex.I = 0
    ring

private def seamHeight (d : ℝ) : ℝ := 3*portRadius*d*(1-d)

private theorem seamHeight_pos {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1/8)) : 0 < seamHeight d :=
  mul_pos (mul_pos (by norm_num [portRadius]) hd.1) (by linarith [hd.2])

private theorem seamHeight_injective : InjOn seamHeight (Icc (0 : ℝ) (1/8)) := by
  intro x hx y hy he
  unfold seamHeight at he
  have hz : (x-y)*(1-x-y) = 0 := by
    norm_num [portRadius] at he
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith [hx.2,hy.2]))

/-- No (C^2) rank-two sheet through the literal positive port join can
have its image locally in the sharp two-branch carrier. -/
theorem positiveRightShape_no_C2_rank {Q : LevelTree} (a : PortIndex Q 1)
    {f : ℂ → FourSpace} {p : ℂ} (hf : ContDiffAt ℝ 2 f p)
    (h₀ : (f p).1.im = portRadius)
    (hshape : ∀ᶠ x in 𝓝 p, positiveRightShape a (f x)) :
    ¬ Function.Injective (fderiv ℝ f p) := by
  intro hinj
  let c := (FiniteKinkPorts.center (rightPort a)).re
  let D := fderiv ℝ f p
  have hD := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hcenter : re₁ (f p) = c := by
    rcases hshape.self_of_nhds.2 with hl | ⟨d,hd,_,hi⟩
    · exact hl.2
    have hp := seamHeight_pos hd
    change (f p).1.im = portRadius + seamHeight d at hi
    rw [h₀] at hi
    linarith
  have hmin : IsLocalMin (re₁ ∘ f) p := by
    filter_upwards [hshape] with x hx
    change re₁ (f p) ≤ (f x).1.re
    rw [hcenter]
    rcases hx.2 with hl | ⟨d,hd,he,_⟩
    · exact hl.2.ge
    rw [he]
    have hp : 0 ≤ 6*d^2-4*d^3 := by
      rw [show 6*d^2-4*d^3 = d^2*(6-4*d) by ring]
      exact mul_nonneg (sq_nonneg _) (by linarith [hd.2])
    exact le_add_of_nonneg_right hp
  have hmin₂ : IsLocalMin (re₂ ∘ f) p := by
    filter_upwards [hshape] with x hx
    change (f p).2.re ≤ (f x).2.re
    rw [hx.1,hshape.self_of_nhds.1]
  have hd₁ : re₁.comp D = 0 :=
    (re₁.hasFDerivAt.comp p hD).fderiv.symm.trans hmin.fderiv_eq_zero
  have hd₂ : re₂.comp D = 0 :=
    (re₂.hasFDerivAt.comp p hD).fderiv.symm.trans hmin₂.fderiv_eq_zero
  have hh : ∃ v : ℂ, im₁ (D v) ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨v,hv,hz⟩ := scalar_kernel (im₂.comp D)
    apply hv
    apply hinj
    rw [map_zero]
    exact Prod.ext (Complex.ext (DFunLike.congr_fun hd₁ v) (hn v))
      (Complex.ext (DFunLike.congr_fun hd₂ v) hz)
  obtain ⟨v,hv⟩ := hh
  let V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L : ℝ → ℂ := fun t => p + V t
  have hL₀ : L 0 = p := by simp [L]
  have hLc : ContDiff ℝ 2 L := contDiff_const.add V.contDiff
  let X : ℝ → ℝ := fun t => re₁ (f (L t)) - c
  let Y : ℝ → ℝ := fun t => im₁ (f (L t)) - portRadius
  have hx : ContDiffAt ℝ 2 X 0 :=
    (re₁.contDiff.contDiffAt.comp 0 ((hL₀.symm ▸ hf : ContDiffAt ℝ 2 f (L 0)).comp 0
      hLc.contDiffAt)).sub contDiffAt_const
  have hy : ContDiffAt ℝ 2 Y 0 :=
    (im₁.contDiff.contDiffAt.comp 0 ((hL₀.symm ▸ hf : ContDiffAt ℝ 2 f (L 0)).comp 0
      hLc.contDiffAt)).sub contDiffAt_const
  have hy₀ : Y 0 = 0 := by unfold Y; rw [hL₀]; exact sub_eq_zero.mpr h₀
  have hYd : HasFDerivAt Y (im₁.comp (D.comp V)) 0 := by
    have hld : HasFDerivAt L V 0 := V.hasFDerivAt.const_add p
    exact ((im₁.hasFDerivAt.comp 0 ((show HasFDerivAt f D (L 0) from hL₀.symm ▸ hD).comp 0 hld))).sub_const _
  let M := im₁.comp (D.comp V)
  have hiM : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have hs : t * im₁ (D v) = 0 := by
      change im₁ (D (t • v)) = 0 at ht
      simpa only [map_smul,smul_eq_mul] using ht
    exact (mul_eq_zero.mp hs).resolve_right hv
  let eL := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hiM,LinearMap.injective_iff_surjective.mp hiM⟩).toContinuousLinearEquiv
  have hYd' : HasFDerivAt Y (eL : ℝ →L[ℝ] ℝ) 0 := hYd
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hy.toOpenPartialHomeomorph Y hYd' hn
  have htgt : (0 : ℝ) ∈ e.target := hy₀ ▸ hy.image_mem_toOpenPartialHomeomorph_target hYd' hn
  have hi₀ : e.symm 0 = 0 := by
    have he : e.symm (Y 0) = 0 := hy.localInverse_apply_image hYd' hn
    rwa [hy₀] at he
  have hinv : ContDiffAt ℝ 2 e.symm 0 := hy₀ ▸ hy.to_localInverse hYd' hn
  let J := e.symm ∘ seamHeight
  have hh₀ : seamHeight 0 = 0 := by simp [seamHeight]
  have hJ₀ : J 0 = 0 := by change e.symm (seamHeight 0) = _; rw [hh₀,hi₀]
  have hheight : ContDiff ℝ 2 seamHeight := by unfold seamHeight; fun_prop
  have hJ : ContDiffAt ℝ 2 J 0 := (hh₀.symm ▸ hinv).comp 0 hheight.contDiffAt
  let g := X ∘ J
  have hg : ContDiffAt ℝ 2 g 0 := (hJ₀.symm ▸ hx).comp 0 hJ
  have hgerm : ∀ᶠ d in 𝓝 (0 : ℝ), positiveRightShape a (f (L (J d))) ∧ Y (J d) = seamHeight d := by
    have hlc : ContinuousAt (L ∘ J) 0 := hLc.continuous.continuousAt.comp hJ.continuousAt
    have hsh : ∀ᶠ d in 𝓝 (0 : ℝ), positiveRightShape a (f (L (J d))) := by
      have hm : {x | positiveRightShape a (f x)} ∈ 𝓝 (L (J 0)) := by rwa [hJ₀,hL₀]
      exact hlc.preimage_mem_nhds hm
    have ht : ∀ᶠ d in 𝓝 (0 : ℝ), seamHeight d ∈ e.target :=
      hheight.continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hh₀.symm ▸ htgt))
    filter_upwards [hsh,ht] with d hs hd
    exact ⟨hs,e.right_inv hd⟩
  obtain ⟨r,hr,hrg⟩ := Metric.mem_nhds_iff.mp hgerm
  let ε := min r (1/8)
  have hε : 0 < ε := lt_min hr (by norm_num)
  apply seamPolynomial_no_C2 hε ?_ ?_ hg
  · intro d hd
    have hball : d ∈ ball (0 : ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonpos hd.2]
      linarith [hd.1,min_le_left r (1/8)]
    obtain ⟨hsh,hY⟩ := hrg hball
    change (f (L (J d))).1.im - portRadius = seamHeight d at hY
    change (f (L (J d))).1.re - c = 0
    rcases hsh.2 with hl | ⟨d',hd',_,hi⟩
    · exact sub_eq_zero.mpr hl.2
    have hz := seamHeight_pos hd'
    have hn := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 3*portRadius by norm_num [portRadius]) hd.2) (by linarith [hd.2] : 0 ≤ 1-d)
    change (f (L (J d))).1.im = portRadius + seamHeight d' at hi
    change seamHeight d ≤ 0 at hn
    linarith
  · intro d hd
    by_cases he : d = 0
    · subst d
      change X (J 0) = seamPolynomial 0
      unfold X
      rw [hJ₀,hL₀,hcenter]
      norm_num [seamPolynomial]
    have hball : d ∈ ball (0 : ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hd.1]
      exact hd.2.trans_le (min_le_left _ _)
    have hd' : d ∈ Ioo (0 : ℝ) (1/8) :=
      ⟨lt_of_le_of_ne hd.1 (Ne.symm he),hd.2.trans_le (min_le_right _ _)⟩
    obtain ⟨hsh,hY⟩ := hrg hball
    change (f (L (J d))).1.im - portRadius = seamHeight d at hY
    rcases hsh.2 with hl | ⟨q,hq,hxq,hyq⟩
    · have hp := seamHeight_pos hd'
      linarith [hl.1]
    change (f (L (J d))).1.im = portRadius + seamHeight q at hyq
    have hq' : q = d := seamHeight_injective ⟨hq.1.le,hq.2.le⟩ ⟨hd.1,hd'.2.le⟩ (by linarith)
    change (f (L (J d))).1.re - c = seamPolynomial d
    rw [hxq,hq']
    change c + seamPolynomial d - c = _
    ring

end Poincare4D.A9X
