import RoundLensGlobalAlpha

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

/-- The actual derivative is triangular: its first row detects the real
component, and the remaining diagonal coefficient is positive inside the strip. -/
theorem roundLensFormula_fderiv_injective (z : ℂ) (ht : 0<sourceDenom z) :
    Injective (fderiv ℝ roundLensFormula z) := by
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hd := (hasFDerivAt_const (1:ℝ) z).sub (hre.pow 2)
  have hsqrt := hd.sqrt ht.ne'
  have hfirst := ((hasFDerivAt_const (1:ℝ) z).add hre).mul_const (2:ℝ)⁻¹
  have hsecond := (hd.add (him.mul hsqrt)).mul_const (8:ℝ)⁻¹
  have hsame : ∀ w : ℂ, roundLensFormula w =
      ((1+w.re)*(2:ℝ)⁻¹,(1-w.re^2+w.im*Real.sqrt (1-w.re^2))*(8:ℝ)⁻¹) := by
    intro w
    simp only [roundLensFormula,div_eq_mul_inv]
  have hF := (hfirst.prodMk hsecond).congr_of_eventuallyEq (Filter.Eventually.of_forall hsame)
  rw [hF.fderiv]
  intro v w heq
  have hf := congrArg Prod.fst heq
  have hs := congrArg Prod.snd heq
  simp only [ContinuousLinearMap.prod_apply,add_apply,
    sub_apply,smul_apply,
    zero_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    smul_eq_mul] at hf hs
  have hx : v.re=w.re := by linarith
  apply Complex.ext hx
  have hpos : 0<Real.sqrt (1-z.re^2) := Real.sqrt_pos.mpr ht
  apply mul_right_cancel₀ hpos.ne'
  rw [hx] at hs
  simp only [Pi.sub_apply] at hs
  nlinarith only [hs]

theorem sourceAlpha_rank_on_disk (z : ℂ) (hz : z∈closedBall (0:ℂ) 1)
    (hc : z∉roundCorners) : Injective (fderiv ℝ sourceAlpha z) := by
  obtain ⟨V,hV,hzV,hEq⟩ := sourceAlpha_germ z hz hc
  have he : sourceAlpha =ᶠ[𝓝 z] roundLensFormula :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hzV) hEq
  rw [he.fderiv_eq]
  exact roundLensFormula_fderiv_injective z (sourceDenom_pos_on_disk z hz hc)

/-- A globally defined continuous source, smooth away from the two original
corners, with exact whole-disk formula and actual open germs and rank. -/
theorem roundLensSmoothSourceTarget_holds : roundLensSmoothSourceTarget := by
  refine ⟨sourceAlpha,sourceAlpha_continuous,sourceAlpha_smooth_off_corners,
    sourceAlpha_eqOn_disk,?_⟩
  intro z hz hc
  exact ⟨sourceAlpha_rank_on_disk z hz hc,sourceAlpha_germ z hz hc⟩

end Poincare4D.ActualRoundLensSource
