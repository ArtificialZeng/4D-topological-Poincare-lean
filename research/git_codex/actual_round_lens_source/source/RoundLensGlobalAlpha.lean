import RoundLensGeometry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

@[fun_prop] theorem complex_re_smooth : ContDiff ℝ ∞ Complex.re :=
  Complex.reCLM.contDiff

@[fun_prop] theorem complex_im_smooth : ContDiff ℝ ∞ Complex.im :=
  Complex.imCLM.contDiff

def sourceDenom (z : ℂ) : ℝ := 1-z.re^2

def sourceCutoff (r : ℝ) : ℝ := Real.smoothTransition (3-r)

def sourceAlpha (z : ℂ) : Plane :=
  ((1+z.re)/2, if 0<sourceDenom z then
    sourceCutoff (z.im^2/sourceDenom z) * (roundLensFormula z).2 else 0)

theorem sourceCutoff_smooth : ContDiff ℝ ∞ sourceCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem sourceCutoff_bounds (r : ℝ) : sourceCutoff r∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem sourceCutoff_one (r : ℝ) (hr : r≤2) : sourceCutoff r=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem sourceCutoff_zero (r : ℝ) (hr : 3≤r) : sourceCutoff r=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem sourceDenom_smooth : ContDiff ℝ ∞ sourceDenom := by
  unfold sourceDenom
  fun_prop

theorem sourceAlpha_eq_formula (z : ℂ) (ht : 0<sourceDenom z)
    (hr : z.im^2≤2*sourceDenom z) : sourceAlpha z=roundLensFormula z := by
  have hc := sourceCutoff_one (z.im^2/sourceDenom z) ((div_le_iff₀ ht).mpr hr)
  simp only [sourceAlpha,ite_eq_left ht,hc,one_mul,roundLensFormula]

theorem sourceAlpha_eq_baseline (z : ℂ) (hz : 3*sourceDenom z<z.im^2) :
    sourceAlpha z=((1+z.re)/2,0) := by
  by_cases ht : 0<sourceDenom z
  · have hc := sourceCutoff_zero (z.im^2/sourceDenom z) ((le_div_iff₀ ht).mpr hz.le)
    simp only [sourceAlpha,ite_eq_left ht,hc,zero_mul]
  · simp only [sourceAlpha,ite_eq_right ht]

theorem sourceAlpha_smooth_at_strip (z : ℂ) (ht : 0<sourceDenom z) :
    ContDiffAt ℝ ∞ sourceAlpha z := by
  have he : ∀ᶠ w in 𝓝 z, 0<sourceDenom w :=
    (isOpen_lt continuous_const sourceDenom_smooth.continuous).mem_nhds ht
  have hinner : ContDiffAt ℝ ∞ (fun w : ℂ =>
      ((1+w.re)/2, sourceCutoff (w.im^2/sourceDenom w) * (roundLensFormula w).2)) z := by
    have hden := sourceDenom_smooth.contDiffAt (x:=z)
    have hsqrt := hden.sqrt ht.ne'
    have hre : ContDiffAt ℝ ∞ (fun w : ℂ => (1+w.re)/2) z := by fun_prop
    have him : ContDiffAt ℝ ∞ (fun w : ℂ => w.im) z := by fun_prop
    have hrat := (him.pow 2).div hden ht.ne'
    have hcut := sourceCutoff_smooth.contDiffAt.comp z hrat
    have hraw : ContDiffAt ℝ ∞ (fun w : ℂ => (roundLensFormula w).2) z :=
      (hden.add (him.mul hsqrt)).div_const 8
    exact hre.prodMk (hcut.mul hraw)
  apply hinner.congr_of_eventuallyEq
  filter_upwards [he] with w hw
  simp only [sourceAlpha,ite_eq_left hw]

theorem sourceAlpha_smooth_at_baseline (z : ℂ) (hz : 3*sourceDenom z<z.im^2) :
    ContDiffAt ℝ ∞ sourceAlpha z := by
  have ho : IsOpen {w : ℂ | 3*sourceDenom w<w.im^2} :=
    isOpen_lt (continuous_const.mul sourceDenom_smooth.continuous)
      (Complex.continuous_im.pow 2)
  have he : sourceAlpha =ᶠ[𝓝 z] (fun w : ℂ => ((1+w.re)/2,(0:ℝ))) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact sourceAlpha_eq_baseline w hw
  have hb : ContDiffAt ℝ ∞ (fun w : ℂ => ((1+w.re)/2,(0:ℝ))) z := by fun_prop
  exact hb.congr_of_eventuallyEq he

theorem sourceDenom_pos_on_disk (z : ℂ) (hz : z∈closedBall (0:ℂ) 1)
    (hc : z∉roundCorners) : 0<sourceDenom z := by
  have hb := (disk_iff_squares z).mp hz
  have ht : 0≤ sourceDenom z := by dsimp [sourceDenom]; nlinarith [sq_nonneg z.im]
  by_contra hn
  have ht0 : sourceDenom z=0 := by linarith
  have hy0 : z.im=0 := by dsimp [sourceDenom] at ht0; nlinarith [sq_nonneg z.im]
  have hx : z.re= -1 ∨ z.re=1 := by
    dsimp [sourceDenom] at ht0
    have hf : (z.re-1)*(z.re+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h
    · right; linarith
    · left; linarith
  apply hc
  rcases hx with hx | hx
  · left
    apply Complex.ext <;> simp [hx,hy0]
  · right
    apply Complex.ext <;> simp [hx,hy0]

theorem sourceAlpha_germ (z : ℂ) (hz : z∈closedBall (0:ℂ) 1)
    (hc : z∉roundCorners) :
    ∃ V : Set ℂ, IsOpen V ∧ z∈V ∧ EqOn sourceAlpha roundLensFormula V := by
  let V : Set ℂ := {w | 0<sourceDenom w ∧ w.im^2<2*sourceDenom w}
  have ht := sourceDenom_pos_on_disk z hz hc
  have hb := (disk_iff_squares z).mp hz
  refine ⟨V,?_,?_,?_⟩
  · exact (isOpen_lt continuous_const sourceDenom_smooth.continuous).inter
      (isOpen_lt (Complex.continuous_im.pow 2)
        (continuous_const.mul sourceDenom_smooth.continuous))
  · exact ⟨ht,by dsimp [sourceDenom] at ht ⊢; nlinarith⟩
  · intro w hw
    exact sourceAlpha_eq_formula w hw.1 hw.2.le

theorem sourceAlpha_eqOn_disk : EqOn sourceAlpha roundLensFormula (closedBall (0:ℂ) 1) := by
  intro z hz
  by_cases hc : z∈roundCorners
  · rcases hc with rfl | h
    · norm_num [sourceAlpha,sourceDenom,roundLensFormula]
    · subst z
      norm_num [sourceAlpha,sourceDenom,roundLensFormula]
  · obtain ⟨V,_,hzV,hV⟩ := sourceAlpha_germ z hz hc
    exact hV hzV

theorem sourceAlpha_smooth_at_noncorner (z : ℂ) (hz : z∉roundCorners) :
    ContDiffAt ℝ ∞ sourceAlpha z := by
  by_cases ht : 0<sourceDenom z
  · exact sourceAlpha_smooth_at_strip z ht
  · apply sourceAlpha_smooth_at_baseline
    have hle : sourceDenom z≤0 := le_of_not_gt ht
    by_contra hn
    have he : sourceDenom z=0 := by nlinarith [sq_nonneg z.im]
    have hi : z.im=0 := by nlinarith [sq_nonneg z.im]
    have hx : z.re= -1 ∨ z.re=1 := by
      dsimp [sourceDenom] at he
      have hf : (z.re-1)*(z.re+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with h|h
      · right; linarith
      · left; linarith
    apply hz
    rcases hx with hx | hx
    · left
      apply Complex.ext <;> simp [hx,hi]
    · right
      apply Complex.ext <;> simp [hx,hi]

theorem sourceAlpha_second_bound (z : ℂ) :
    ‖(sourceAlpha z).2‖≤‖(roundLensFormula z).2‖ := by
  by_cases ht : 0<sourceDenom z
  · simp only [sourceAlpha,ite_eq_left ht,norm_mul]
    have hbounds := sourceCutoff_bounds (z.im^2/sourceDenom z)
    rw [Real.norm_of_nonneg hbounds.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hbounds.2
  · simp only [sourceAlpha,ite_eq_right ht,norm_zero]
    exact norm_nonneg _

theorem sourceAlpha_smooth_off_corners : ContDiffOn ℝ ∞ sourceAlpha roundCornersᶜ :=
  fun z hz => (sourceAlpha_smooth_at_noncorner z hz).contDiffWithinAt

theorem sourceAlpha_continuousAt_zero (z : ℂ) (hz : (roundLensFormula z).2=0) :
    ContinuousAt sourceAlpha z := by
  have hbound := sourceAlpha_second_bound z
  have ha : (sourceAlpha z).2=0 := by simpa only [hz,norm_zero,norm_le_zero_iff] using hbound
  have ht : Tendsto (fun w => ‖(roundLensFormula w).2‖) (𝓝 z) (𝓝 0) := by
    simpa only [hz,norm_zero] using (roundLensFormula_continuous.snd.continuousAt (x:=z)).tendsto.norm
  have hsec : ContinuousAt (fun w => (sourceAlpha w).2) z := by
    change Tendsto _ _ (𝓝 ((sourceAlpha z).2))
    rw [ha]
    exact squeeze_zero_norm sourceAlpha_second_bound ht
  have hfirst : ContinuousAt (fun w : ℂ => (1+w.re)/2) z := by fun_prop
  exact hfirst.prodMk hsec

theorem sourceAlpha_continuous : Continuous sourceAlpha := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hc : z∈roundCorners
  · apply sourceAlpha_continuousAt_zero
    rcases hc with rfl | h
    · norm_num [roundLensFormula]
    · subst z
      norm_num [roundLensFormula]
  · exact (sourceAlpha_smooth_at_noncorner z hc).continuousAt

end Poincare4D.ActualRoundLensSource
