import GPLCompressionReads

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
    change ((1 + max s 0)⁻¹ • (u : ℂ)).re = (1 + max s 0)⁻¹ * (u : ℂ).re
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · change (((compressionMeridian u upper s).val.1 : ℂ).im) = _
    rw [hxy]
    change ((1 + max s 0)⁻¹ • (u : ℂ)).im = (1 + max s 0)⁻¹ * (u : ℂ).im
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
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
    ((hw.contDiffAt.norm ℝ (meridianLine_ne_zero u upper 0)).inv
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

/-- A nonzero admitted side derivative rules out differentiability of
at least one literal source-chart read, using one common ambient read
at the rim for both source points. -/
theorem literalCompression_chart_conflict {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {τ : C(S1 × S1, X)}
    (K : TorusCompression τ) (read : X → V) (u : S1) {v : V}
    (hv : HasDerivAt (fun s : ℝ => read (τ (u, compressionPhase K.phase (s / 2)))) v 0)
    (hn : v ≠ 0) :
    ¬ ∀ upper : Bool,
      DifferentiableAt ℝ (read ∘ K.sphere ∘ (compressionChartAt (compressionMeridian u upper 0)).symm)
        (compressionChartAt (compressionMeridian u upper 0) (compressionMeridian u upper 0)) := by
  intro h
  have hd (upper : Bool) :
      DifferentiableAt ℝ (fun s : ℝ => read (K.sphere (compressionMeridian u upper s))) 0 := by
    let c := compressionChartAt (compressionMeridian u upper 0)
    have he : (fun s : ℝ => read (K.sphere (compressionMeridian u upper s))) =ᶠ[𝓝 0]
        ((read ∘ K.sphere ∘ c.symm) ∘ fun s => c (compressionMeridian u upper s)) := by
      filter_upwards [(continuous_compressionMeridian u upper).continuousAt.eventually
        (c.open_source.mem_nhds (mem_compressionChartAt _))] with s hs
      change read (K.sphere (compressionMeridian u upper s)) =
        read (K.sphere (c.symm (c (compressionMeridian u upper s))))
      rw [c.left_inv hs]
    exact ((h upper).comp 0 ((compressionMeridian_chart_smooth u upper).differentiableAt
      (by simp))).congr_of_eventuallyEq he
  exact compressionMeridian_derivative_conflict K read u hv hn ⟨hd false, hd true⟩

open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- This is the common actual ambient read at the lower and upper copies
of the same rim value of the original compression. -/
def row3CompressionRimRead {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (u : S1) : Complement Q → FourSpace :=
  let M := Row4Design.coreAmbient E
  let p := compressionMeridian u false 0
  M.charts.chart (M.into ((R.compression a.1 a.2).sphere p)) ∘ M.into

theorem row3Compression_rim_overlap {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (u : S1) (upper : Bool) :
    let M := Row4Design.coreAmbient E
    let K := R.compression a.1 a.2
    let c := M.charts.chart (M.into (K.sphere (compressionMeridian u false 0)))
    ∀ᶠ s : ℝ in 𝓝 0, M.into (K.sphere (compressionMeridian u upper s)) ∈ c.source := by
  dsimp only
  let M := Row4Design.coreAmbient E
  let K := R.compression a.1 a.2
  let x := M.into (K.sphere (compressionMeridian u false 0))
  have hx : x ∈ M.charts.regular :=
    row3Compression_side_regular R E a _ (compressionMeridian_side u false le_rfl)
  have he : M.into (K.sphere (compressionMeridian u upper 0)) = x := by
    cases upper
    · rfl
    · exact congrArg M.into (compressionMeridian_cap_same K u le_rfl).symm
  have hc : Continuous (fun s => M.into (K.sphere (compressionMeridian u upper s))) :=
    M.into.continuous.comp (K.sphere.continuous.comp (continuous_compressionMeridian u upper))
  apply hc.continuousAt.eventually ((M.charts.chart x).open_source.mem_nhds ?_)
  change M.into (K.sphere (compressionMeridian u upper 0)) ∈ (M.charts.chart x).source
  rw [he]
  exact M.charts.mem_source x hx

/-- On the actual Row3 compression and the actual core ambient, a nonzero
admitted angular derivative in the common rim chart precludes the two
native source reads from both being smooth. -/
theorem row3Compression_chart_conflict {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (u : S1) {v : FourSpace}
    (hv : HasDerivAt (fun s : ℝ => row3CompressionRimRead R E a u
      (R.torus a.1 a.2 (u, compressionPhase (R.compression a.1 a.2).phase (s / 2)))) v 0)
    (hn : v ≠ 0) :
    ¬ ∀ upper : Bool,
      let c := compressionChartAt (compressionMeridian u upper 0)
      ContDiffAt ℝ ∞
        (row3CompressionRimRead R E a u ∘ (R.compression a.1 a.2).sphere ∘ c.symm)
        (c (compressionMeridian u upper 0)) := by
  intro h
  exact literalCompression_chart_conflict (R.compression a.1 a.2) _ u hv hn
    (fun upper => (h upper).differentiableAt (by simp))

end Poincare4D.Thm51Rows34
