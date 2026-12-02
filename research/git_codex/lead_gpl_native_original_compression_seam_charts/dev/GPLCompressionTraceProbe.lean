import GPLCompressionMeridian

noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped ContDiff
namespace Poincare4D.Thm51Rows34

local instance : Fact (Module.finrank ℝ CylSVec = 2 + 1) := ⟨by simp [CylSVec]⟩

private def meridianLine (u : S1) (upper : Bool) (s : ℝ) : CylSVec :=
  WithLp.toLp 2 ![(u : ℂ).re, (u : ℂ).im, (if upper then 1 else -1) * ((1 + s) / 2)]

private theorem meridianLine_ne_zero (u : S1) (upper : Bool) (s : ℝ) :
    meridianLine u upper s ≠ 0 := by
  intro h
  have hz : (u : ℂ) = 0 := by
    apply Complex.ext
    · exact congrArg (fun x : CylSVec => x 0) h
    · exact congrArg (fun x : CylSVec => x 1) h
  have hn := mem_sphere_zero_iff_norm.mp u.property
  rw [hz, norm_zero] at hn
  norm_num at hn

private theorem centered_meridian (u : S1) (upper : Bool) {s : ℝ} (hs : -1 < s) :
    CylSv (compressionMeridian u upper s) = (1 + max s 0)⁻¹ • meridianLine u upper s := by
  have hxy : ((compressionMeridian u upper s).val.1 : ℂ) = (1 + max s 0)⁻¹ • (u : ℂ) := rfl
  apply PiLp.ext
  intro i
  fin_cases i
  · change (((compressionMeridian u upper s).val.1 : ℂ).re) = _
    rw [hxy]
    simp [meridianLine, PiLp.smul_apply, Complex.real_smul]
  · change (((compressionMeridian u upper s).val.1 : ℂ).im) = _
    rw [hxy]
    simp [meridianLine, PiLp.smul_apply, Complex.real_smul]
  · change ((compressionMeridian u upper s).val.2 : ℝ) - 1 / 2 =
      (1 + max s 0)⁻¹ * ((if upper then 1 else -1) * ((1 + s) / 2))
    rcases le_total s 0 with hside | hcap
    · rw [compressionMeridian_height u upper hside hs.le, max_eq_right hside]
      cases upper <;> simp <;> ring
    · have hd : min (max (-s / 2) 0) (1 / 2) = 0 := by
        rw [max_eq_right (by linarith : -s / 2 ≤ 0)]
        exact min_eq_left (by norm_num)
      change (if upper then 1 - min (max (-s / 2) 0) (1 / 2) else
        min (max (-s / 2) 0) (1 / 2)) - 1 / 2 = _
      rw [hd, max_eq_left hcap]
      have hpos : 0 < 1 + s := by linarith
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        field_simp [hpos.ne'] <;> ring

private theorem round_meridian (u : S1) (upper : Bool) {s : ℝ} (hs : -1 < s) :
    (cylinderSphereHomeomorph (compressionMeridian u upper s) : CylSVec) =
      ‖meridianLine u upper s‖⁻¹ • meridianLine u upper s := by
  rw [cylinderSphereHomeomorph_apply, centered_meridian u upper hs]
  have h : 0 < (1 + max s 0)⁻¹ := inv_pos.mpr (by linarith [le_max_right s 0])
  rw [norm_smul, Real.norm_of_nonneg h.le, smul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ h.ne']

/-- The same physical meridian which changes branch at the rim is smooth
in the actual native source chart. The radial gauge disappears under
normalization on a neighborhood of the seam. -/
theorem compressionMeridian_chart_smooth (u : S1) (upper : Bool) :
    ContDiffAt ℝ ∞
      (fun s : ℝ => compressionChartAt (compressionMeridian u upper 0)
        (compressionMeridian u upper s)) 0 := by
  let q := cylinderSphereHomeomorph (compressionMeridian u upper 0)
  let p := -q
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere p)).repr
  let w := meridianLine u upper
  have hw : ContDiff ℝ ∞ w := by
    apply PiLp.contDiff_toLp.comp
    exact contDiff_pi.mpr (by
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const.mul ((contDiff_const.add contDiff_id).div_const 2))
  let F := fun s : ℝ => ‖w s‖⁻¹ • w s
  have hf : ContDiffAt ℝ ∞ F 0 :=
    ((hw.contDiffAt.norm (meridianLine_ne_zero u upper 0)).inv
      (norm_ne_zero_iff.mpr (meridianLine_ne_zero u upper 0))).smul hw.contDiffAt
  have hfq : F 0 = (q : CylSVec) := (round_meridian u upper (by norm_num : (-1 : ℝ) < 0)).symm
  have hq : (q : CylSVec) ∈ {z : CylSVec | innerSL ℝ (p : CylSVec) z ≠ (1 : ℝ)} := by
    change innerSL ℝ (p : CylSVec) (q : CylSVec) ≠ (1 : ℝ)
    intro h
    have he : p = q := (sphere_ext_iff _ _).mpr h
    exact (ne_neg_of_mem_unit_sphere ℝ q) he.symm
  have hh : ContDiffAt ℝ ∞ (stereoToFun (p : CylSVec)) (F 0) := by
    rw [hfq]
    apply contDiffOn_stereoToFun.contDiffAt
    have ho : IsOpen {z : CylSVec | innerSL ℝ (p : CylSVec) z ≠ (1 : ℝ)} :=
      (isClosed_eq (innerSL ℝ (p : CylSVec)).continuous continuous_const).isOpen_compl
    exact ho.mem_nhds hq
  have hread : ContDiffAt ℝ ∞ (fun s : ℝ =>
      Complex.orthonormalBasisOneI.repr.symm (L (stereoToFun (p : CylSVec) (F s)))) 0 :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp 0
      (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp 0 (hh.comp 0 hf)))
  apply hread.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds (show (0 : ℝ) ∈ Ioi (-1) by norm_num)] with s hs
  change Complex.orthonormalBasisOneI.repr.symm
      (L (stereoToFun (p : CylSVec) (cylinderSphereHomeomorph (compressionMeridian u upper s)))) = _
  rw [round_meridian u upper hs]

end Poincare4D.Thm51Rows34
