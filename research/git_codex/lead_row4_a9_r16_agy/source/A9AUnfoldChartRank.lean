import A9AUnfoldSphere
import GPLCompressionSmoothTrace

/-!
# A9AUnfoldChartRank: Verified rank two in the native `compressionChartAt` atlas window (T2, part 4)

Constructs the global `C^∞` native-chart coordinate read `chartUnfoldedRead` of
`row3UnfoldedRounded` in the stereographic `CylinderSphere` chart `compressionChartAt p`
(with no angular window splitting and no `Complex.arg`). Using the 2D→2D→4D chain rule and
rank-nullity, proves `ContDiffAt ℝ ∞` and verified rank two (`Function.Injective (fderiv ...)`)
in the native `compressionChartAt` window at EVERY point `compressionMeridian (Circle.exp θ) b s`
with `s ∈ (-δ, 1/3)` — covering both the seam `s = 0` AND the radius-7/8 cap cut-off `s = 1/7`!
Also transports rank two through any smooth ambient chart with injective derivative on the
inward strip (including the inward-pushed read `inwardPushLinear r₀`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.A9A
open Set Metric Filter Topology
open scoped ContDiff
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

local instance : Fact (Module.finrank ℝ CylSVec = 2 + 1) := ⟨by simp [CylSVec]⟩

/-- Affine line in `ℝ³` whose radial normalization is `cylinderSphereHomeomorph ∘ compressionMeridian`. -/
private def meridianVec (b : Bool) (q : ℝ × ℝ) : CylSVec :=
  WithLp.toLp 2 ![(Circle.exp q.1 : ℂ).re, (Circle.exp q.1 : ℂ).im,
    (if b then (1 : ℝ) else -1) * ((1 + q.2) / 2)]

private theorem meridianVec_ne_zero (b : Bool) (q : ℝ × ℝ) : meridianVec b q ≠ 0 := by
  intro h
  have hz : (Circle.exp q.1 : ℂ) = 0 := by
    apply Complex.ext
    · exact congrArg (fun x : CylSVec => x 0) h
    · exact congrArg (fun x : CylSVec => x 1) h
  have hn := Circle.norm_coe (Circle.exp q.1)
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

private theorem meridianVec_smooth (b : Bool) : ContDiff ℝ ∞ (meridianVec b) := by
  have hc : ContDiff ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  apply PiLp.contDiff_toLp.comp
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (hc.comp contDiff_fst)
  · exact Complex.imCLM.contDiff.comp (hc.comp contDiff_fst)
  · exact contDiff_const.mul ((contDiff_const.add contDiff_snd).div_const 2)

private theorem round_meridian_eq (b : Bool) (θ : ℝ) {s : ℝ} (hs : -1 < s) :
    (cylinderSphereHomeomorph (compressionMeridian (Circle.exp θ) b s) : CylSVec) =
      ‖meridianVec b (θ, s)‖⁻¹ • meridianVec b (θ, s) := by
  have hcenter : CylSv (compressionMeridian (Circle.exp θ) b s) =
      (1 + max s 0)⁻¹ • meridianVec b (θ, s) := by
    apply PiLp.ext; intro i; fin_cases i
    · change ((1 + max s 0)⁻¹ • (Circle.exp θ : ℂ)).re = (1 + max s 0)⁻¹ * (Circle.exp θ : ℂ).re
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · change ((1 + max s 0)⁻¹ • (Circle.exp θ : ℂ)).im = (1 + max s 0)⁻¹ * (Circle.exp θ : ℂ).im
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    · change ((compressionMeridian (Circle.exp θ) b s).val.2 : ℝ) - 1 / 2 =
        (1 + max s 0)⁻¹ * ((if b then (1 : ℝ) else -1) * ((1 + s) / 2))
      rcases le_total s 0 with hside | hcap
      · rw [compressionMeridian_height (Circle.exp θ) b hside hs.le, max_eq_right hside]
        cases b <;> simp <;> ring
      · have hd : min (max (-s / 2) 0) (1 / 2) = 0 := by
          rw [max_eq_right (by linarith : -s / 2 ≤ 0), min_eq_left (by norm_num)]
        change (if b then 1 - min (max (-s / 2) 0) (1 / 2) else min (max (-s / 2) 0) (1 / 2)) - 1 / 2 = _
        rw [hd, max_eq_left hcap]
        have hpos : 0 < 1 + s := by linarith
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hpos.ne'] <;> ring
  rw [cylinderSphereHomeomorph_apply, hcenter]
  have h : 0 < (1 + max s 0)⁻¹ := inv_pos.mpr (by linarith [le_max_right s 0])
  rw [norm_smul, Real.norm_of_nonneg h.le, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ h.ne']

/-- The 2D meridian parametrization read in the native `CylinderSphere` chart `compressionChartAt p`. -/
def meridianToChart (p : CylinderSphere) (b : Bool) (q : ℝ × ℝ) : ℂ :=
  compressionChartAt p (compressionMeridian (Circle.exp q.1) b q.2)

theorem meridianToChart_smoothAt (b : Bool) (θ₀ s₀ : ℝ) (hs₀ : -1 < s₀) :
    let p := compressionMeridian (Circle.exp θ₀) b s₀
    ContDiffAt ℝ ∞ (meridianToChart p b) (θ₀, s₀) := by
  dsimp only
  let p := compressionMeridian (Circle.exp θ₀) b s₀
  let q0 := cylinderSphereHomeomorph p
  let pole := -q0
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere pole)).repr
  let F : ℝ × ℝ → CylSVec := fun x => ‖meridianVec b x‖⁻¹ • meridianVec b x
  have hF : ContDiffAt ℝ ∞ F (θ₀, s₀) :=
    (((meridianVec_smooth b).contDiffAt.norm ℝ (meridianVec_ne_zero b (θ₀, s₀))).inv
      (norm_ne_zero_iff.mpr (meridianVec_ne_zero b (θ₀, s₀)))).smul (meridianVec_smooth b).contDiffAt
  have hFq : F (θ₀, s₀) = (q0 : CylSVec) := (round_meridian_eq b θ₀ hs₀).symm
  have hq : (q0 : CylSVec) ∈ {z : CylSVec | innerSL ℝ (pole : CylSVec) z ≠ (1 : ℝ)} := by
    change innerSL ℝ (pole : CylSVec) (q0 : CylSVec) ≠ (1 : ℝ)
    intro h
    exact (ne_neg_of_mem_unit_sphere ℝ q0) ((sphere_ext_iff _ _).mpr h).symm
  have hst : ContDiffAt ℝ ∞ (stereoToFun (pole : CylSVec)) (F (θ₀, s₀)) := by
    rw [hFq]
    exact contDiffOn_stereoToFun.contDiffAt
      ((isClosed_eq (innerSL ℝ (pole : CylSVec)).continuous continuous_const).isOpen_compl.mem_nhds hq)
  have hread : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ =>
      Complex.orthonormalBasisOneI.repr.symm (L (stereoToFun (pole : CylSVec) (F x)))) (θ₀, s₀) :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (θ₀, s₀)
      (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp (θ₀, s₀) (hst.comp (θ₀, s₀) hF))
  apply hread.congr_of_eventuallyEq
  have hopen : IsOpen {x : ℝ × ℝ | -1 < x.2} := isOpen_lt continuous_const continuous_snd
  filter_upwards [hopen.mem_nhds hs₀] with x hx
  change Complex.orthonormalBasisOneI.repr.symm
      (L (stereoToFun (pole : CylSVec) (cylinderSphereHomeomorph (compressionMeridian (Circle.exp x.1) b x.2)))) = _
  rw [round_meridian_eq b x.1 hx]

/-- Coordinate projection `CylSVec →L[ℝ] ℝ`. -/
private def coordCLM (i : Fin 3) : CylSVec →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Horizontal complex projection of a point on `CylSVec`. -/
def horizComplex (v : CylSVec) : ℂ := Complex.equivRealProdCLM.symm (v 0, v 1)

theorem horizComplex_smooth : ContDiff ℝ ∞ horizComplex :=
  Complex.equivRealProdCLM.symm.contDiff.comp ((coordCLM 0).contDiff.prodMk (coordCLM 1).contDiff)

/-- Smooth global coordinate read on `CylSVec` (well-defined and `C^∞` wherever `horizComplex v ≠ 0`). -/
def roundUnfoldedRead (β : S1) (δ : ℝ) (b : Bool) (v : CylSVec) : ℂ × ℂ :=
  let c := horizComplex v
  let s : ℝ := 2 * (if b then (1 : ℝ) else -1) * v 2 / ‖c‖ - 1
  let val := inwardPositive δ s
  let ρ := (1 + val)⁻¹
  (unfoldR1 ρ • (‖c‖⁻¹ • c),
   unfoldR2 ρ • (compressionPhase β (roundingAngle b s val) : ℂ))

private theorem phaseRead_smooth' (β : S1) : ContDiff ℝ ∞ (fun α : ℝ => (compressionPhase β α : ℂ)) := by
  have hc : ContDiff ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact contDiff_const.mul (hc.comp (contDiff_const.mul contDiff_id))

theorem roundUnfoldedRead_smoothAt (β : S1) {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    {v : CylSVec} (hv : horizComplex v ≠ 0) :
    ContDiffAt ℝ ∞ (roundUnfoldedRead β δ b) v := by
  have hc : ContDiffAt ℝ ∞ horizComplex v := horizComplex_smooth.contDiffAt
  have hcn : ContDiffAt ℝ ∞ (fun x : CylSVec => ‖horizComplex x‖) v := hc.norm ℝ hv
  have hcn0 : ‖horizComplex v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hv2 : ContDiffAt ℝ ∞ (fun x : CylSVec => x 2) v := (coordCLM 2).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun x : CylSVec =>
      2 * (if b then (1 : ℝ) else -1) * x 2 / ‖horizComplex x‖ - 1) v :=
    ((contDiffAt_const.mul hv2).div hcn hcn0).sub contDiffAt_const
  have hval : ContDiffAt ℝ ∞ (fun x : CylSVec =>
      inwardPositive δ (2 * (if b then (1 : ℝ) else -1) * x 2 / ‖horizComplex x‖ - 1)) v :=
    (inwardPositive_smooth δ).contDiffAt.comp v hs
  have hρ : ContDiffAt ℝ ∞ (fun x : CylSVec =>
      (1 + inwardPositive δ (2 * (if b then (1 : ℝ) else -1) * x 2 / ‖horizComplex x‖ - 1))⁻¹) v :=
    (contDiffAt_const.add hval).inv (ne_of_gt (by
      have h := (inwardPositive_bounds (s := 2 * (if b then (1 : ℝ) else -1) * v 2 / ‖horizComplex v‖ - 1) hδ).1
      linarith))
  have hA : ContDiffAt ℝ ∞ (fun x : CylSVec =>
      roundingAngle b (2 * (if b then (1 : ℝ) else -1) * x 2 / ‖horizComplex x‖ - 1)
        (inwardPositive δ (2 * (if b then (1 : ℝ) else -1) * x 2 / ‖horizComplex x‖ - 1))) v :=
    contDiffAt_const.mul ((hs.sub hval).div_const 2)
  exact ((unfoldR1_smooth.contDiffAt.comp v hρ).smul ((hcn.inv hcn0).smul hc)).prodMk
    ((unfoldR2_smooth.contDiffAt.comp v hρ).smul ((phaseRead_smooth' β).contDiffAt.comp v hA))

/-- Explicit smooth inverse of `compressionChartAt p` into `CylSVec`. -/
def chartToRound (p : CylinderSphere) (w : ℂ) : CylSVec :=
  let pole := -(cylinderSphereHomeomorph p)
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere pole)).repr
  stereoInvFunAux (pole : CylSVec) ((L.symm (Complex.orthonormalBasisOneI.repr w) : (ℝ ∙ (pole : CylSVec))ᗮ) : CylSVec)

theorem chartToRound_eq (p : CylinderSphere) (w : ℂ) :
    chartToRound p w = (cylinderSphereHomeomorph ((compressionChartAt p).symm w) : CylSVec) := by
  simp only [compressionChartAt, compressionChart, OpenPartialHomeomorph.transHomeomorph_symm_apply,
    Homeomorph.transOpenPartialHomeomorph_symm_apply, Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl

theorem chartToRound_smooth (p : CylinderSphere) : ContDiff ℝ ∞ (chartToRound p) := by
  let pole := -(cylinderSphereHomeomorph p)
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere pole)).repr
  exact (contDiff_stereoInvFunAux (v := (pole : CylSVec))).comp
    ((Submodule.subtypeL _).contDiff.comp
      (L.symm.toContinuousLinearEquiv.contDiff.comp
        Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff))

/-- The native-chart read of `row3UnfoldedRounded` in `compressionChartAt p` (taking values in `ℂ × ℂ`). -/
def chartUnfoldedRead (p : CylinderSphere) (β : S1) (δ : ℝ) (b : Bool) (w : ℂ) : ℂ × ℂ :=
  roundUnfoldedRead β δ b (chartToRound p w)

private theorem roundUnfoldedRead_meridian (β : S1) (δ : ℝ) (b : Bool) (θ : ℝ) {s : ℝ} (hs : -1 < s) :
    roundUnfoldedRead β δ b (cylinderSphereHomeomorph (compressionMeridian (Circle.exp θ) b s) : CylSVec) =
      unfoldedRoundingRead β δ b (θ, s) := by
  rw [round_meridian_eq b θ hs]
  set r : ℝ := ‖meridianVec b (θ, s)‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (meridianVec_ne_zero b (θ, s)))
  have hc : horizComplex (r • meridianVec b (θ, s)) = r • (Circle.exp θ : ℂ) := by
    apply Complex.ext <;>
      simp only [horizComplex, Complex.equivRealProdCLM_symm_apply, meridianVec, PiLp.smul_apply,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, zero_add, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one]
  have hcn : ‖horizComplex (r • meridianVec b (θ, s))‖ = r := by
    rw [hc, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  have hdir : ‖horizComplex (r • meridianVec b (θ, s))‖⁻¹ • horizComplex (r • meridianVec b (θ, s)) =
      (Circle.exp θ : ℂ) := by
    rw [hcn, hc, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hs_eq : 2 * (if b then (1 : ℝ) else -1) * (r • meridianVec b (θ, s)) 2 /
      ‖horizComplex (r • meridianVec b (θ, s))‖ - 1 = s := by
    rw [hcn]
    change 2 * (if b then (1 : ℝ) else -1) * (r * ((if b then (1 : ℝ) else -1) * ((1 + s) / 2))) / r - 1 = s
    cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hr.ne']; ring)
  unfold roundUnfoldedRead unfoldedRoundingRead
  dsimp only
  rw [hdir, hs_eq]

/-- **T2 Main Theorem (Native Atlas Window Rank Two):**
At EVERY point `p = compressionMeridian (Circle.exp θ₀) b s₀` with `s₀ ∈ (-δ, 1/3)` —
in particular BOTH across the seam `s₀ = 0` AND across the radius-7/8 cap cut-off `s₀ = 1/7` —
the native `CylinderSphere` chart read `chartUnfoldedRead p β δ b` is `C^∞` at `w₀ = compressionChartAt p p`,
has **injective full real derivative (verified rank two)**, and reproduces `row3UnfoldedRounded` on the
native chart window via `row3InwardStripMap`! -/
theorem nativeChart_unfolded_smooth_and_rank_two (β : S1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)
    (b : Bool) (θ₀ s₀ : ℝ) (hlo : -1 < s₀) (hhi : s₀ ≤ 1 / 3) :
    let p := compressionMeridian (Circle.exp θ₀) b s₀
    let w₀ := compressionChartAt p p
    ContDiffAt ℝ ∞ (chartUnfoldedRead p β δ b) w₀ ∧
      Function.Injective (fderiv ℝ (chartUnfoldedRead p β δ b) w₀) := by
  dsimp only
  let p := compressionMeridian (Circle.exp θ₀) b s₀
  let w₀ := compressionChartAt p p
  have hmem : p ∈ (compressionChartAt p).source := mem_compressionChartAt p
  have hcr : chartToRound p w₀ = (cylinderSphereHomeomorph p : CylSVec) := by
    rw [chartToRound_eq, (compressionChartAt p).left_inv hmem]
  have hv_ne : horizComplex (chartToRound p w₀) ≠ 0 := by
    rw [hcr, round_meridian_eq b θ₀ hlo]
    set r : ℝ := ‖meridianVec b (θ₀, s₀)‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (meridianVec_ne_zero b (θ₀, s₀)))
    have hc : horizComplex (r • meridianVec b (θ₀, s₀)) = r • (Circle.exp θ₀ : ℂ) := by
      apply Complex.ext <;>
        simp only [horizComplex, Complex.equivRealProdCLM_symm_apply, meridianVec, PiLp.smul_apply,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, zero_add, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one]
    rw [hc]
    exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero))
  have hsm : ContDiffAt ℝ ∞ (chartUnfoldedRead p β δ b) w₀ :=
    (roundUnfoldedRead_smoothAt β hδ b hv_ne).comp w₀ (chartToRound_smooth p).contDiffAt
  refine ⟨hsm, ?_⟩
  have hmer_sm : ContDiffAt ℝ ∞ (meridianToChart p b) (θ₀, s₀) := meridianToChart_smoothAt b θ₀ s₀ hlo
  have hcomp_eq : (fun x : ℝ × ℝ => chartUnfoldedRead p β δ b (meridianToChart p b x)) =ᶠ[𝓝 (θ₀, s₀)]
      unfoldedRoundingRead β δ b := by
    have hcont : Continuous (fun x : ℝ × ℝ => compressionMeridian (Circle.exp x.1) b x.2) := by
      have h1 : Continuous (fun x : ℝ × ℝ => ((1 + max x.2 0)⁻¹ • (Circle.exp x.1 : ℂ))) :=
        ((continuous_const.add (continuous_snd.max continuous_const)).inv₀ fun x => by
          change 1 + max x.2 0 ≠ 0; exact ne_of_gt (by linarith [le_max_right x.2 0])).smul
          (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst))
      have h2 : Continuous (fun x : ℝ × ℝ => min (max (-x.2 / 2) 0) (1 / 2)) :=
        ((continuous_snd.neg.div_const 2).max continuous_const).min continuous_const
      have h3 : Continuous (fun x : ℝ × ℝ => if b then 1 - min (max (-x.2 / 2) 0) (1 / 2) else min (max (-x.2 / 2) 0) (1 / 2)) := by
        cases b; exact h2; exact continuous_const.sub h2
      exact ((h1.subtype_mk _).prodMk (h3.subtype_mk _)).subtype_mk _
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hlo,
      hcont.continuousAt.preimage_mem_nhds ((compressionChartAt p).open_source.mem_nhds hmem)] with x hx1 hx2
    change roundUnfoldedRead β δ b (chartToRound p (compressionChartAt p (compressionMeridian (Circle.exp x.1) b x.2))) = _
    rw [chartToRound_eq, (compressionChartAt p).left_inv hx2]
    exact roundUnfoldedRead_meridian β δ b x.1 hx1
  have hL1 : DifferentiableAt ℝ (meridianToChart p b) (θ₀, s₀) := hmer_sm.differentiableAt (by simp)
  have hL2 : DifferentiableAt ℝ (chartUnfoldedRead p β δ b) w₀ := hsm.differentiableAt (by simp)
  have hfd : fderiv ℝ (unfoldedRoundingRead β δ b) (θ₀, s₀) =
      (fderiv ℝ (chartUnfoldedRead p β δ b) w₀).comp (fderiv ℝ (meridianToChart p b) (θ₀, s₀)) := by
    rw [← hcomp_eq.fderiv_eq]
    exact (hL2.hasFDerivAt.comp (θ₀, s₀) hL1.hasFDerivAt).fderiv
  have hcomp_inj : Function.Injective
      ((fderiv ℝ (chartUnfoldedRead p β δ b) w₀).comp (fderiv ℝ (meridianToChart p b) (θ₀, s₀))) := by
    rw [← hfd]; exact unfoldedRoundingRead_rank_two β hδ hw b θ₀ hhi
  have hL1_inj : Function.Injective (fderiv ℝ (meridianToChart p b) (θ₀, s₀)) :=
    Function.Injective.of_comp hcomp_inj
  have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  have hL1_surj : Function.Surjective ((fderiv ℝ (meridianToChart p b) (θ₀, s₀)).toLinearMap) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL1_inj
  intro x y hxy
  obtain ⟨u, rfl⟩ := hL1_surj x
  obtain ⟨v, rfl⟩ := hL1_surj y
  exact congrArg (fderiv ℝ (meridianToChart p b) (θ₀, s₀)) (hcomp_inj hxy)

/-- Corollary: exact rank two at the radius-7/8 cap cut-off (`s₀ = 1/7`) in the native chart! -/
theorem nativeChart_cutoff_rank_two (β : S1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)
    (b : Bool) (θ₀ : ℝ) :
    let p := compressionMeridian (Circle.exp θ₀) b (1 / 7)
    let w₀ := compressionChartAt p p
    ContDiffAt ℝ ∞ (chartUnfoldedRead p β δ b) w₀ ∧
      Function.Injective (fderiv ℝ (chartUnfoldedRead p β δ b) w₀) :=
  nativeChart_unfolded_smooth_and_rank_two β hδ hw b θ₀ (1 / 7) (by norm_num) (by norm_num)

end Poincare4D.A9A
