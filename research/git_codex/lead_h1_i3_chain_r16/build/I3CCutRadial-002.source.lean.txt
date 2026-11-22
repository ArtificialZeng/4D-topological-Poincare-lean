import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem derivative_proportional_of_regular_level_germ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hdf : fderiv ℝ f x ≠ 0) (hdg : fderiv ℝ g x ≠ 0)
    (hEq : ∀ᶠ z in 𝓝 x, f z = f x → g z = g x) :
    ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ g x = a • fderiv ℝ f x := by
  have hmin : IsLocalMinOn g {z | f z = f x} x := by
    change ∀ᶠ z in 𝓝[{z | f z = f x}] x, g x ≤ g z
    filter_upwards [hEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzf
    exact le_of_eq (hz hzf).symm
  obtain ⟨a, b, hab, he⟩ := (show IsLocalExtrOn g {z | f z = f x} x from Or.inl hmin)
    |>.exists_multipliers_of_hasStrictFDerivAt_1d
      (hf.hasStrictFDerivAt (by simp)) (hg.hasStrictFDerivAt (by simp))
  have ha : a ≠ 0 := by
    intro hz
    have hb0 : b • fderiv ℝ g x = 0 := by simpa [hz] using he
    have hb : b = 0 := (smul_eq_zero.mp hb0).resolve_right hdg
    exact hab (by simp [hz, hb])
  have hb : b ≠ 0 := by
    intro hz
    have ha0 : a • fderiv ℝ f x = 0 := by simpa [hz] using he
    exact ha ((smul_eq_zero.mp ha0).resolve_right hdf)
  refine ⟨(-a)/b, div_ne_zero (neg_ne_zero.mpr ha) hb, ?_⟩
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) he
  change a * fderiv ℝ f x v + b * fderiv ℝ g x v = 0 at hv
  change fderiv ℝ g x v = ((-a)/b) * fderiv ℝ f x v
  calc
    fderiv ℝ g x v = ((-a) * fderiv ℝ f x v) / b :=
      (eq_div_iff hb).mpr (by linarith only [hv, mul_comm (fderiv ℝ g x v) b])
    _ = _ := by ring

/-- A nonzero planar level derivative is nonzero on the radial direction
when the entire unit circle is in that level. -/
theorem disk_cut_radial_ne {g : E → ℝ} {c : ℝ} {z : E}
    (hg : ContDiffAt ℝ ∞ g z) (hc : ∀ w ∈ sphere 0 1, g w = c)
    (hz : z ∈ sphere 0 1) (hreg : fderiv ℝ g z ≠ 0) :
    fderiv ℝ g z z ≠ 0 := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  let f : E → ℝ := fun v => ‖v‖ ^ 2
  have hf0 : ContDiff ℝ ∞ f := contDiff_norm_sq ℝ
  have hd : fderiv ℝ f z z = 2 := by
    change fderiv ℝ (fun v : E => ‖v‖ ^ 2) z z = 2
    rw [fderiv_norm_sq_apply]
    simp [hnorm]
  have hdf : fderiv ℝ f z ≠ 0 := by
    intro he
    rw [he,ContinuousLinearMap.zero_apply] at hd
    norm_num at hd
  have heq : ∀ᶠ v in 𝓝 z, f v = f z → g v = g z := .of_forall (by
    intro v hv
    have hvn : ‖v‖ = 1 := by dsimp [f] at hv; nlinarith [norm_nonneg v, hnorm]
    exact (hc v (mem_sphere_zero_iff_norm.mpr hvn)).trans (hc z hz).symm)
  obtain ⟨a,ha,h⟩ := derivative_proportional_of_regular_level_germ
    hf0.contDiffAt hg hdf hreg heq
  rw [h,ContinuousLinearMap.smul_apply,smul_eq_mul,hd]
  exact mul_ne_zero ha (by norm_num)

theorem disk_cut_radial_negative {g : E → ℝ} {c : ℝ} {z : E}
    (hg : ContDiffAt ℝ ∞ g z) (hc : ∀ w ∈ sphere 0 1, g w = c)
    (hz : z ∈ sphere 0 1) (hreg : fderiv ℝ g z ≠ 0)
    (hSide : ∀ w ∈ ball 0 1, c < g w) :
    fderiv ℝ g z z < 0 := by
  let f (t : ℝ) := g (t • z) - c
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight z
  have hL (t : ℝ) : L t = t • z := by simp [L,ContinuousLinearMap.smulRight_apply]
  have ht : L 1 = z := by rw [hL,one_smul]
  have hgD : HasFDerivAt g (fderiv ℝ g z) (L 1) := by
    rw [ht]
    exact (hg.differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt f (fderiv ℝ g z z) 1 := by
    have h := ((hgD.comp (1:ℝ) L.hasFDerivAt).hasDerivAt).sub_const c
    simpa only [f,Function.comp_apply,ContinuousLinearMap.comp_apply,hL,one_smul] using h
  have hf : f 1 = 0 := by simp [f,hc z hz]
  have hleft : Tendsto (slope f 1) (𝓝[<] (1 : ℝ)) (𝓝 (fderiv ℝ g z z)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1 : ℝ) ∉ Iio 1)).mp hd.hasDerivWithinAt
  apply lt_of_le_of_ne _ (disk_cut_radial_ne hg hc hz hreg)
  apply le_of_tendsto hleft
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 (1:ℝ))]
    with t hlt hpos
  rw [slope_def_field,hf,sub_zero]
  have hNorm : ‖t • z‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg hpos.le,mem_sphere_zero_iff_norm.mp hz,mul_one]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
    (hSide _ (mem_ball_zero_iff.mpr (hNorm.trans_lt hlt))).le) (sub_nonpos.mpr hlt.le)

theorem disk_cut_radial_positive {g : E → ℝ} {c : ℝ} {z : E}
    (hg : ContDiffAt ℝ ∞ g z) (hc : ∀ w ∈ sphere 0 1, g w = c)
    (hz : z ∈ sphere 0 1) (hreg : fderiv ℝ g z ≠ 0)
    (hSide : ∀ w ∈ ball 0 1, g w < c) :
    0 < fderiv ℝ g z z := by
  have hD := hg.differentiableAt (by simp)
  have hMD : fderiv ℝ (-g) z ≠ 0 := by rw [fderiv_neg]; exact neg_ne_zero.mpr hreg
  have h := disk_cut_radial_negative hg.neg (fun w hw => congrArg Neg.neg (hc w hw))
    hz hMD (fun w hw => neg_lt_neg (hSide w hw))
  change fderiv ℝ (-g) z z < 0 at h
  rwa [fderiv_neg,ContinuousLinearMap.neg_apply,neg_lt_zero] at h

end Poincare4D.H1.Handle.I3C
