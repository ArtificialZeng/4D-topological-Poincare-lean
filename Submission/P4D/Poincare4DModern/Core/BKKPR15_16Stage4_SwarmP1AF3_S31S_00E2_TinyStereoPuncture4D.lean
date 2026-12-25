import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1B_CapBallsAndGL2Path4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00E2: Tiny Stereographic Puncture
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00E2_TinyStereoPuncture4D`)

Zero-ODE, ultra-compact proof of `s31s_exists_tiny_stereo_puncture` via a global `SmoothEucDiffeo 2`
`F = Ψ_gl ∘ Ψ_err` supported in `ball 0 (7/16)` matching `g ∘ s31sReflY flipY` on `closedBall 0 (2 * r_tiny)`:
1. `s31s_exists_local_linearize_diffeo2`: `banachContractionDiffeoEuc` realizing `M⁻¹ ∘ f` near `0`
   supported in `ball 0 (2 * r₁)`.
2. `s31s_exists_local_gl2_diffeo2`: iterated `banachContractionDiffeoEuc` along `S31SGL2PosPath`
   realizing `M ∈ GL⁺(2, ℝ)` on `closedBall 0 r_gl` supported in `ball 0 (7/16)`.
3. `s31s_exists_tiny_stereo_puncture`: glues `s31sInvStereoPlus (4 • R_sgn u)` (`‖u‖ < 9/16`) and
   `s31sInvStereoMinus (F ((r_rad ‖u‖ / ‖u‖) • R_sgn u))` (`1/4 < ‖u‖ < 1 + 1/16`) on their exact
   overlap `{1/4 < ‖u‖ < 9/16}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31STinyStereoPuncture

/-- Helper: scale-invariant smooth radial bump on `Euc 2`, `= 1` on `closedBall 0 r`, `= 0` outside `ball 0 (2 * r)`. -/
private def s31sRadialBump2D (r : ℝ) (x : Euc 2) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - ‖x‖ ^ 2) / (3 * r ^ 2))

private lemma s31sRadialBump2D_cd (r : ℝ) : ContDiff ℝ ∞ (s31sRadialBump2D r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub s31s_contDiff_norm_sq_euc2).div_const _)

private lemma s31sRadialBump2D_bounds (r : ℝ) (x : Euc 2) :
    0 ≤ s31sRadialBump2D r x ∧ s31sRadialBump2D r x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma s31sRadialBump2D_one {r : ℝ} (hr : 0 < r) {x : Euc 2} (hx : ‖x‖ ≤ r) :
    s31sRadialBump2D r x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * r ^ 2)]
    nlinarith [norm_nonneg x])

private lemma s31sRadialBump2D_zero {r : ℝ} (hr : 0 < r) {x : Euc 2} (hx : 2 * r ≤ ‖x‖) :
    s31sRadialBump2D r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity))

private lemma s31sRadialBump2D_scale {r : ℝ} (hr : 0 < r) (x : Euc 2) :
    s31sRadialBump2D r x = s31sRadialBump2D 1 (r⁻¹ • x) := by
  unfold s31sRadialBump2D
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
  congr 1; field_simp [hr.ne']

/-- Step 1: Compactly-supported linearization diffeomorphism `Ψ_err : SmoothEucDiffeo 2` matching
`h_id(x) = x + h(x)` on `closedBall 0 r₁` (`h 0 = 0`, `fderiv h 0 = 0`) and `id` outside `ball 0 (2 * r₁)`. -/
private lemma s31s_exists_local_linearize_diffeo2
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {h : Euc 2 → Euc 2} (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc 2) r_dom))
    (hh_0 : h 0 = 0) (hh_fd0 : fderiv ℝ h 0 = 0) :
    ∃ (r₁ : ℝ) (Ψ_err : SmoothEucDiffeo 2),
      0 < r₁ ∧ 2 * r₁ < min r_dom (7 / 16) ∧
      (∀ x : Euc 2, 2 * r₁ ≤ ‖x‖ → Ψ_err.toEquiv x = x) ∧
      (∀ x : Euc 2, ‖x‖ ≤ r₁ → Ψ_err.toEquiv x = x + h x) := by
  obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall (0 : Euc 2) 2).exists_bound_of_continuousOn
    ((s31sRadialBump2D_cd 1).continuous_fderiv (by simp)).continuousOn
  let C_b : ℝ := max 1 Cχ
  have hCb_pos : 0 < C_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ1_bd (y : Euc 2) : ‖fderiv ℝ (s31sRadialBump2D 1) y‖ ≤ C_b := by
    by_cases hy : ‖y‖ ≤ 2
    · exact (hCχ y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_right _ _)
    · have hev : s31sRadialBump2D 1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
        exact s31sRadialBump2D_zero zero_lt_one (by linarith)
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hCb_pos.le]
  let ε : ℝ := 1 / (4 * (2 * C_b + 1))
  have hε_pos : 0 < ε := by positivity
  have hfd_cont : ContinuousAt (fderiv ℝ h) 0 := by
    have h1 := hh_cd.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)
    have hca := h1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))
    refine hca.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom)] with x hx
    exact fderivWithin_of_isOpen Metric.isOpen_ball hx
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := Metric.continuousAt_iff.mp hfd_cont ε hε_pos
  let r₁ : ℝ := min (min (r_dom / 4) (7 / 40)) (ρ₀ / 4)
  have hr₁_pos : 0 < r₁ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have h2r₁_dom : 2 * r₁ < r_dom := by have : r₁ ≤ r_dom / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2r₁_716 : 2 * r₁ < 7 / 16 := by have : r₁ ≤ 7 / 40 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h2r₁_ρ₀ : 2 * r₁ < ρ₀ := by have : r₁ ≤ ρ₀ / 4 := min_le_right _ _; linarith
  have hfd_small : ∀ x : Euc 2, ‖x‖ ≤ 2 * r₁ → ‖fderiv ℝ h x‖ ≤ ε := fun x hx => by
    have h1 := hρ₀_lt (show dist x 0 < ρ₀ by rw [dist_zero_right]; linarith)
    rw [hh_fd0, dist_zero_right] at h1; exact h1.le
  have hh_small : ∀ x : Euc 2, ‖x‖ ≤ 2 * r₁ → ‖h x‖ ≤ 2 * r₁ * ε := fun x hx => by
    have hdiff : ∀ z ∈ Metric.closedBall (0 : Euc 2) (2 * r₁), DifferentiableAt ℝ h z :=
      fun z hz => (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [mem_closedBall_zero_iff.mp hz])))).differentiableAt (by simp)
    have hbd : ∀ z ∈ Metric.closedBall (0 : Euc 2) (2 * r₁), ‖fderiv ℝ h z‖ ≤ ε :=
      fun z hz => hfd_small z (mem_closedBall_zero_iff.mp hz)
    have hmv := (convex_closedBall (0 : Euc 2) (2 * r₁)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hx)
    rw [hh_0, sub_zero, sub_zero] at hmv; nlinarith [hε_pos]
  let g (x : Euc 2) : Euc 2 := s31sRadialBump2D r₁ x • h x
  have hg_zero : ∀ x : Euc 2, 2 * r₁ ≤ ‖x‖ → g x = 0 := fun x hx => by
    simp [g, s31sRadialBump2D_zero hr₁_pos hx]
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < r_dom
    · exact ((s31sRadialBump2D_cd r₁).contDiffAt).smul (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 * r₁ < ‖x‖ by linarith [not_lt.mp hx])] with y hy
        exact hg_zero y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hχr_bd (x : Euc 2) : ‖fderiv ℝ (s31sRadialBump2D r₁) x‖ ≤ C_b / r₁ := by
    have heq : s31sRadialBump2D r₁ = fun y => s31sRadialBump2D 1 (r₁⁻¹ • y) := funext (s31sRadialBump2D_scale hr₁_pos)
    rw [heq]
    have hcomp := ((s31sRadialBump2D_cd 1).differentiable (by simp) _).hasFDerivAt.comp x
      ((r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt)
    change ‖fderiv ℝ (s31sRadialBump2D 1 ∘ (r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2))) x‖ ≤ C_b / r₁
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ (s31sRadialBump2D 1) (r₁⁻¹ • x)).comp (r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2))‖
        ≤ ‖fderiv ℝ (s31sRadialBump2D 1) (r₁⁻¹ • x)‖ * ‖r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_b * r₁⁻¹ := by
          refine mul_le_mul (hχ1_bd _) ?_ (norm_nonneg _) hCb_pos.le
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hr₁_pos.le) (ContinuousLinearMap.norm_id_le)
      _ = C_b / r₁ := by rw [div_eq_mul_inv]
  have hg_bd (x : Euc 2) : ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    by_cases hx : ‖x‖ ≤ 2 * r₁
    · have hh_d : DifferentiableAt ℝ h x :=
        (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
      have hχ_d : DifferentiableAt ℝ (s31sRadialBump2D r₁) x := (s31sRadialBump2D_cd r₁).differentiable (by simp) x
      have hfd := (hχ_d.hasFDerivAt.smul hh_d.hasFDerivAt).fderiv
      change ‖fderiv ℝ (s31sRadialBump2D r₁ • h) x‖ ≤ 1 / 2
      rw [hfd]
      have h1 : ‖(fderiv ℝ (s31sRadialBump2D r₁) x).smulRight (h x)‖ ≤ (C_b / r₁) * (2 * r₁ * ε) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖fderiv ℝ (s31sRadialBump2D r₁) x y‖ * ‖h x‖
            ≤ (‖fderiv ℝ (s31sRadialBump2D r₁) x‖ * ‖y‖) * ‖h x‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (s31sRadialBump2D r₁) x).le_opNorm y) (norm_nonneg _)
          _ = (‖fderiv ℝ (s31sRadialBump2D r₁) x‖ * ‖h x‖) * ‖y‖ := by ring
          _ ≤ ((C_b / r₁) * (2 * r₁ * ε)) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hχr_bd x) (hh_small x hx) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      have h2 : ‖s31sRadialBump2D r₁ x • fderiv ℝ h x‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (s31sRadialBump2D_bounds r₁ x).1]
        exact (mul_le_mul_of_nonneg_left (hfd_small x hx) (s31sRadialBump2D_bounds r₁ x).1).trans
          (mul_le_of_le_one_left hε_pos.le (s31sRadialBump2D_bounds r₁ x).2)
      have hcalc : (C_b / r₁) * (2 * r₁ * ε) + ε = (2 * C_b + 1) * ε := by field_simp [hr₁_pos.ne']
      have hval : (2 * C_b + 1) * ε = 1 / 4 := by dsimp only [ε]; field_simp [show 2 * C_b + 1 ≠ 0 by linarith]
      exact (norm_add_le _ _).trans (by linarith [h1, h2, hcalc, hval])
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy using hg_zero y hy.le
      rw [hev.fderiv_eq, fderiv_fun_const]; norm_num
  refine ⟨r₁, banachContractionDiffeoEuc g hg_cd hg_bd, hr₁_pos, lt_min h2r₁_dom h2r₁_716,
    fun x hx => by change x + g x = x; rw [hg_zero x hx, add_zero],
    fun x hx => by change x + s31sRadialBump2D r₁ x • h x = x + h x; rw [s31sRadialBump2D_one hr₁_pos hx, one_smul]⟩

/-- Step 2: Compactly-supported `GL⁺(2, ℝ)` realization `Ψ_gl : SmoothEucDiffeo 2` matching `M` on
`closedBall 0 r_gl` and `id` outside `ball 0 (7 / 16)`. -/
private lemma s31s_exists_local_gl2_diffeo2
    (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < LinearMap.det M.toLinearMap) :
    ∃ (r_gl : ℝ) (Ψ_gl : SmoothEucDiffeo 2),
      0 < r_gl ∧ r_gl ≤ 3 / 16 ∧
      (∀ x : Euc 2, 7 / 16 ≤ ‖x‖ → Ψ_gl.toEquiv x = x) ∧
      (∀ x : Euc 2, ‖x‖ ≤ r_gl → Ψ_gl.toEquiv x = M x) := by
  obtain ⟨P⟩ := s31s_exists_gl2_pos_path M hdet
  let χ (x : Euc 2) : ℝ := s31sRadialBump2D (3 / 16) x
  have hχ_cd : ContDiff ℝ ∞ χ := s31sRadialBump2D_cd (3 / 16)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Euc 2) (3 / 8)).exists_bound_of_continuousOn
    (hχ_cd.continuous_fderiv (by simp)).continuousOn
  let C_χ : ℝ := max 1 C0
  have hCχ_pos : 0 < C_χ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ_fd_bd (x : Euc 2) : ‖fderiv ℝ χ x‖ ≤ C_χ := by
    by_cases hx : ‖x‖ ≤ 3 / 8
    · exact (hC0 x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_right _ _)
    · have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy
        exact s31sRadialBump2D_zero (by norm_num) (by linarith)
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hCχ_pos.le]
  let K_op : ℝ := (C_χ * (3 / 8) + 1) * (P.C_der * P.C_inv)
  have hKop_pos : 0 < K_op := mul_pos (by positivity) (mul_pos P.hCder_pos P.hCinv_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * K_op)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hStep_mk : ∀ j : ℕ, ∃ φ : SmoothEucDiffeo 2,
      (∀ x : Euc 2, 3 / 8 ≤ ‖x‖ → φ.toEquiv x = x) ∧
      (∀ x : Euc 2, ‖x‖ ≤ 3 / 16 → φ.toEquiv x = P.A (((j + 1 : ℕ) : ℝ) / N) (P.Ainv ((j : ℝ) / N) x)) := by
    intro j
    let t₁ : ℝ := (j : ℝ) / (N : ℝ); let t₂ : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
    let L : Euc 2 →L[ℝ] Euc 2 := (P.A t₂ - P.A t₁).comp (P.Ainv t₁)
    have hL_norm : ‖L‖ ≤ P.C_der * P.C_inv / (N : ℝ) := by
      have ht_diff : |t₂ - t₁| = 1 / (N : ℝ) := by
        dsimp only [t₁, t₂]; push_cast
        rw [show ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) by ring,
          abs_of_pos (by positivity)]
      calc ‖L‖ ≤ ‖P.A t₂ - P.A t₁‖ * ‖P.Ainv t₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (P.C_der * |t₂ - t₁|) * P.C_inv := mul_le_mul (P.hA_lip t₁ t₂) (P.hAinv_bd t₁) (norm_nonneg _) (mul_nonneg P.hCder_pos.le (abs_nonneg _))
        _ = P.C_der * P.C_inv / (N : ℝ) := by rw [ht_diff]; ring
    let g (x : Euc 2) : Euc 2 := χ x • L x
    have hg_cd : ContDiff ℝ ∞ g := hχ_cd.smul L.contDiff
    have hg_zero (x : Euc 2) (hx : 3 / 8 ≤ ‖x‖) : g x = 0 := by
      have h0 : s31sRadialBump2D (3 / 16) x = 0 := s31sRadialBump2D_zero (by norm_num) (by linarith)
      simp [g, χ, h0]
    have hg_bd (x : Euc 2) : ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
      by_cases hx : ‖x‖ ≤ 3 / 8
      · have hfd := ((hχ_cd.differentiable (by simp) x).hasFDerivAt.smul L.hasFDerivAt).fderiv
        change ‖fderiv ℝ (χ • (L : Euc 2 → Euc 2)) x‖ ≤ 1 / 2; rw [hfd]
        have h1 : ‖(fderiv ℝ χ x).smulRight (L x)‖ ≤ C_χ * ((3 / 8) * ‖L‖) := by
          have hLx : ‖L x‖ ≤ (3 / 8) * ‖L‖ := (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
          simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
          calc ‖fderiv ℝ χ x y‖ * ‖L x‖
              ≤ (‖fderiv ℝ χ x‖ * ‖y‖) * ‖L x‖ :=
                mul_le_mul_of_nonneg_right ((fderiv ℝ χ x).le_opNorm y) (norm_nonneg _)
            _ = (‖fderiv ℝ χ x‖ * ‖L x‖) * ‖y‖ := by ring
            _ ≤ (C_χ * ((3 / 8) * ‖L‖)) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hχ_fd_bd x) hLx (norm_nonneg _) hCχ_pos.le) (norm_nonneg _)
        have h2 : ‖χ x • L‖ ≤ ‖L‖ := by
          rw [norm_smul, Real.norm_of_nonneg (s31sRadialBump2D_bounds (3 / 16) x).1]
          exact mul_le_of_le_one_left (norm_nonneg L) (s31sRadialBump2D_bounds (3 / 16) x).2
        have hN_gt : 4 * K_op < (N : ℝ) := lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
        have hdiv : K_op / (N : ℝ) < 1 / 4 := by rw [div_lt_iff₀ hN_pos]; linarith
        have hprod : (C_χ * (3 / 8) + 1) * ‖L‖ ≤ K_op / (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hL_norm (show 0 ≤ C_χ * (3 / 8) + 1 by positivity)
          dsimp only [K_op]; linarith [show (C_χ * (3 / 8) + 1) * (P.C_der * P.C_inv / (N : ℝ)) =
            (C_χ * (3 / 8) + 1) * (P.C_der * P.C_inv) / (N : ℝ) by ring]
        exact (norm_add_le _ _).trans (by linarith)
      · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy using hg_zero y hy.le
        rw [hev.fderiv_eq, fderiv_fun_const]; norm_num
    refine ⟨banachContractionDiffeoEuc g hg_cd hg_bd,
      fun x hx => by change x + g x = x; rw [hg_zero x hx, add_zero],
      fun x hx => by
        change x + s31sRadialBump2D (3 / 16) x • (P.A t₂ (P.Ainv t₁ x) - P.A t₁ (P.Ainv t₁ x)) = _
        rw [s31sRadialBump2D_one (by norm_num : (0 : ℝ) < 3 / 16) hx, one_smul, P.hInv_right]; abel⟩
  choose φ hφ_out hφ_in using hStep_mk
  let compD : ℕ → SmoothEucDiffeo 2 := fun k => Nat.rec (SmoothEucDiffeo.refl 2) (fun j acc => acc.trans (φ j)) k
  let r_gl : ℝ := (3 / 16 : ℝ) / P.C_A
  have hrgl_pos : 0 < r_gl := div_pos (by norm_num) P.hCA_pos
  have hrgl_le : r_gl ≤ 3 / 16 := div_le_self (by norm_num) (by
    have h1 : ‖P.A 0‖ ≤ P.C_A := P.hA_bd 0 ⟨le_rfl, zero_le_one⟩
    rw [P.hA_zero 0 le_rfl] at h1
    have hid : ‖ContinuousLinearMap.id ℝ (Euc 2)‖ = 1 := ContinuousLinearMap.norm_id
    linarith)
  have hcomp_out : ∀ k (x : Euc 2), 3 / 8 ≤ ‖x‖ → (compD k).toEquiv x = x := fun k => by
    induction k with
    | zero => intro x _; rfl
    | succ j ih => intro x hx; change (φ j).toEquiv ((compD j).toEquiv x) = x; rw [ih x hx, hφ_out j x hx]
  have hcomp_in : ∀ k ≤ N, ∀ x : Euc 2, ‖x‖ ≤ r_gl → (compD k).toEquiv x = P.A ((k : ℝ) / N) x := fun k => by
    induction k with
    | zero => intro _ x _; change x = P.A (((0 : ℕ) : ℝ) / N) x; rw [Nat.cast_zero, zero_div, P.hA_zero 0 le_rfl]; rfl
    | succ j ih =>
      intro hjN x hx
      have hj_le : (j : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hjN))
      have hAnorm : ‖P.A ((j : ℝ) / N) x‖ ≤ 3 / 16 := by
        calc ‖P.A ((j : ℝ) / N) x‖ ≤ ‖P.A ((j : ℝ) / N)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ P.C_A * r_gl := mul_le_mul (P.hA_bd _ ⟨by positivity, hj_le⟩) hx (norm_nonneg x) P.hCA_pos.le
          _ = 3 / 16 := by dsimp only [r_gl]; field_simp [P.hCA_pos.ne']
      change (φ j).toEquiv ((compD j).toEquiv x) = _
      rw [ih (Nat.le_of_succ_le hjN) x hx, hφ_in j _ hAnorm, P.hInv_left]
  refine ⟨r_gl, compD N, hrgl_pos, hrgl_le, fun x hx => hcomp_out N x (by linarith), fun x hx => ?_⟩
  rw [hcomp_in N le_rfl x hx, div_self hN_pos.ne', P.hA_one 1 le_rfl]

set_option maxHeartbeats 800000 in
/-- **Tiny-Disc Stereographic Puncture (`s31s_exists_tiny_stereo_puncture`)**. -/
theorem s31s_exists_tiny_stereo_puncture
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (hg_0 : g 0 = 0)
    (hg_bij : Function.Bijective (fderiv ℝ g 0)) :
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioo (0 : ℝ) (1 + 1 / 8)) ∧
      (∀ ρ, 0 < ρ → ρ < 1 + 1 / 8 → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny)) := by
  let J_g : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ g 0
  let J_eq : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective J_g.toLinearMap hg_bij).toContinuousLinearEquiv
  have hdet_ne : LinearMap.det J_g.toLinearMap ≠ 0 := by
    have hcomp : J_eq.symm.toLinearMap.comp J_g.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => J_eq.symm_apply_apply v
    have hmul : LinearMap.det J_eq.symm.toLinearMap * LinearMap.det J_g.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one hmul
  let flipY : Bool := if 0 < LinearMap.det J_g.toLinearMap then false else true
  let R_sgn : Euc 2 →L[ℝ] Euc 2 := s31sReflY flipY
  let M : Euc 2 →L[ℝ] Euc 2 := J_g.comp R_sgn
  have hM_det : 0 < LinearMap.det M.toLinearMap := by
    change 0 < LinearMap.det (J_g.toLinearMap.comp R_sgn.toLinearMap)
    rw [LinearMap.det_comp, s31sReflY_det]
    by_cases hp : 0 < LinearMap.det J_g.toLinearMap
    · simp [flipY, hp]
    · have hneg : LinearMap.det J_g.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hp) hdet_ne
      simp [flipY, hp]; linarith
  let Minv : Euc 2 →L[ℝ] Euc 2 := R_sgn.comp J_eq.symm.toContinuousLinearMap
  have hMinv_left (v : Euc 2) : Minv (M v) = v := by
    change R_sgn (J_eq.symm (J_g (R_sgn v))) = v
    have h1 : J_eq.symm (J_g (R_sgn v)) = R_sgn v := J_eq.symm_apply_apply _
    rw [h1, s31sReflY_invol]
  have hMinv_right (v : Euc 2) : M (Minv v) = v := by
    change J_g (R_sgn (R_sgn (J_eq.symm v))) = v
    rw [s31sReflY_invol]; exact J_eq.apply_symm_apply v
  let f (x : Euc 2) : Euc 2 := g (R_sgn x)
  have hf_cd : ContDiffOn ℝ ∞ f (Metric.ball (0 : Euc 2) r_dom) :=
    hg_cd.comp R_sgn.contDiff.contDiffOn fun x hx => by
      rw [mem_ball_zero_iff, s31sReflY_norm]; exact mem_ball_zero_iff.mp hx
  let h (x : Euc 2) : Euc 2 := Minv (f x) - x
  have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc 2) r_dom) := (Minv.contDiff.comp_contDiffOn hf_cd).sub contDiffOn_id
  have hh_0 : h 0 = 0 := by simp [h, f, hg_0]
  have hh_fd0 : fderiv ℝ h 0 = 0 := by
    have hg_d : DifferentiableAt ℝ g 0 := (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))).differentiableAt (by simp)
    have hf_fd : HasFDerivAt f M 0 := by
      have hg_at : HasFDerivAt g J_g (R_sgn 0) := by rw [map_zero]; exact hg_d.hasFDerivAt
      exact hg_at.comp 0 R_sgn.hasFDerivAt
    have hcomp : HasFDerivAt h (Minv.comp M - ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (Minv.hasFDerivAt.comp 0 hf_fd).sub (hasFDerivAt_id 0)
    rw [hcomp.fderiv]; ext v; simp [hMinv_left]
  obtain ⟨r₁, Ψ_err, hr₁0, h2r₁_lt, hΨerr_out, hΨerr_in⟩ := s31s_exists_local_linearize_diffeo2 hr_dom hh_cd hh_0 hh_fd0
  obtain ⟨r_gl, Ψ_gl, hrgl0, _, hΨgl_out, hΨgl_in⟩ := s31s_exists_local_gl2_diffeo2 M hM_det
  let F : SmoothEucDiffeo 2 := Ψ_err.trans Ψ_gl
  have hF_out : ∀ x : Euc 2, 7 / 16 ≤ ‖x‖ → F.toEquiv x = x := fun x hx => by
    change Ψ_gl.toEquiv (Ψ_err.toEquiv x) = x
    rw [hΨerr_out x (by linarith [min_le_right r_dom (7 / 16 : ℝ)]), hΨgl_out x hx]
  have hMinvf_cont : ContinuousAt (fun x => Minv (f x)) 0 :=
    Minv.continuous.continuousAt.comp (hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))).continuousAt
  obtain ⟨r₂, hr₂0, hr₂_sub⟩ := Metric.continuousAt_iff.mp hMinvf_cont r_gl hrgl0
  let r_tiny : ℝ := min (min (r_dom / 8) (r₁ / 4)) (min (r₂ / 4) (1 / 16))
  have hrtiny0 : 0 < r_tiny := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have h4rtiny : 4 * r_tiny < r_dom := by have : r_tiny ≤ r_dom / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h2rtiny_r1 : 2 * r_tiny ≤ r₁ := by have : r_tiny ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h2rtiny_r2 : 2 * r_tiny < r₂ := by have : r_tiny ≤ r₂ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hrtiny_16 : r_tiny ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hF_in : ∀ x : Euc 2, ‖x‖ ≤ 2 * r_tiny → F.toEquiv x = f x := fun x hx => by
    change Ψ_gl.toEquiv (Ψ_err.toEquiv x) = f x
    rw [hΨerr_in x (by linarith), show x + h x = Minv (f x) by dsimp only [h]; abel]
    have hnorm : ‖Minv (f x)‖ ≤ r_gl := by
      have h1 := hr₂_sub (show dist x 0 < r₂ by rw [dist_zero_right]; linarith)
      simp only [f, map_zero, hg_0, dist_zero_right] at h1; exact h1.le
    rw [hΨgl_in _ hnorm, hMinv_right]
  -- Smooth strictly decreasing radius map `r_rad(ρ)` on `(0, 1 + 1/8)`: `1/(4*ρ)` on `≤ 9/16`, linear `r_tiny*(1+(1-ρ)/2)` on `≥ 13/16`!
  let s_r (ρ : ℝ) : ℝ := Real.smoothTransition ((ρ - 9 / 16) / (1 / 4))
  let L_lin (ρ : ℝ) : ℝ := r_tiny * (1 + (1 - ρ) / 2)
  let r_rad (ρ : ℝ) : ℝ := (1 - s_r ρ) * (1 / (4 * ρ)) + s_r ρ * L_lin ρ
  have hsr_cd : ContDiff ℝ ∞ s_r := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hrrad_cd : ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) :=
    ((contDiff_const.sub hsr_cd).contDiffOn.mul (contDiffOn_const.div (contDiff_const.mul contDiff_id).contDiffOn
      fun ρ (hρ : 0 < ρ) => (mul_pos (by norm_num) hρ).ne')).add
      (hsr_cd.contDiffOn.mul (contDiff_const.mul (contDiff_const.add ((contDiff_const.sub contDiff_id).div_const _))).contDiffOn)
  have hrrad_le916 : ∀ ρ, ρ ≤ 9 / 16 → r_rad ρ = 1 / (4 * ρ) := fun ρ hρ => by
    have h0 : s_r ρ = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    simp [r_rad, h0]
  have hrrad_ge1316 : ∀ ρ, 13 / 16 ≤ ρ → r_rad ρ = L_lin ρ := fun ρ hρ => by
    have h1 : s_r ρ = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
    simp [r_rad, h1]
  have hrrad_deriv_neg : ∀ ρ, 0 < ρ → ρ < 1 + 1 / 8 → deriv r_rad ρ < 0 := fun ρ hρ0 hρhi => by
    have hsr_hd : HasDerivAt s_r (deriv s_r ρ) ρ := (hsr_cd.differentiable (by simp) ρ).hasDerivAt
    have hsr_nonneg : 0 ≤ deriv s_r ρ := by
      have hcomp : HasDerivAt s_r (deriv Real.smoothTransition ((ρ - 9 / 16) / (1 / 4)) * (1 / (1 / 4))) ρ :=
        ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by norm_num) _).hasDerivAt.comp ρ
          (((hasDerivAt_id ρ).sub_const (9 / 16 : ℝ)).div_const (1 / 4 : ℝ))
      rw [hcomp.deriv]
      exact mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)
    have hinv_hd : HasDerivAt (fun x : ℝ => 1 / (4 * x)) (-(1 / (4 * ρ ^ 2))) ρ := by
      have h1 := ((hasDerivAt_id ρ).const_mul (4 : ℝ)).inv (by positivity : 4 * ρ ≠ 0)
      convert h1 using 1
      · funext x; simp [one_div]
      · dsimp only [id_eq]; field_simp [hρ0.ne']
    have hL_hd : HasDerivAt L_lin (-r_tiny / 2) ρ := by
      have h1 : L_lin = fun x : ℝ => r_tiny * (3 / 2) + (-r_tiny / 2) * x := by funext x; dsimp only [L_lin]; ring
      rw [h1]; simpa using ((hasDerivAt_id ρ).const_mul (-r_tiny / 2)).const_add (r_tiny * (3 / 2))
    have hrad_hd := (((hasDerivAt_const ρ (1 : ℝ)).sub hsr_hd).mul hinv_hd).add (hsr_hd.mul hL_hd)
    have hrr_eq : r_rad = ((fun _ => (1 : ℝ)) - s_r) * (fun x => 1 / (4 * x)) + s_r * L_lin := rfl
    rw [hrr_eq, hrad_hd.deriv]
    have hs0 : 0 ≤ s_r ρ := Real.smoothTransition.nonneg ((ρ - 9 / 16) / (1 / 4))
    have hs1 : s_r ρ ≤ 1 := Real.smoothTransition.le_one ((ρ - 9 / 16) / (1 / 4))
    have hL_lt : L_lin ρ < 1 / (4 * ρ) := by
      have h1 : L_lin ρ < 3 / 32 := by dsimp only [L_lin]; nlinarith
      have h2 : 2 / 9 < 1 / (4 * ρ) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hterm1 : deriv s_r ρ * (L_lin ρ - 1 / (4 * ρ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsr_nonneg (by linarith)
    have hterm2 : (1 - s_r ρ) * (-(1 / (4 * ρ ^ 2))) + s_r ρ * (-r_tiny / 2) < 0 := by
      have ha : 0 < 1 / (4 * ρ ^ 2) := by positivity
      have hb : 0 < r_tiny / 2 := half_pos hrtiny0
      by_cases hs : s_r ρ = 0
      · rw [hs]; linarith
      · have hpos : 0 < s_r ρ := lt_of_le_of_ne hs0 (Ne.symm hs)
        nlinarith [mul_nonneg (show 0 ≤ 1 - s_r ρ by linarith) ha.le]
    dsimp only [Pi.sub_apply]
    linarith
  have hrrad_anti : StrictAntiOn r_rad (Set.Ioo (0 : ℝ) (1 + 1 / 8)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 + 1 / 8))
      (hrrad_cd.continuousOn.mono (by exact fun _ h => h.1))
      (fun ρ hρ => by rw [interior_Ioo] at hρ; exact hrrad_deriv_neg ρ hρ.1 hρ.2)
  have hrrad_pos : ∀ ρ, 0 < ρ → ρ < 1 + 1 / 8 → 0 < r_rad ρ := fun ρ hρ0 hρhi => by
    have hs0 : 0 ≤ s_r ρ := Real.smoothTransition.nonneg ((ρ - 9 / 16) / (1 / 4))
    have hs1 : s_r ρ ≤ 1 := Real.smoothTransition.le_one ((ρ - 9 / 16) / (1 / 4))
    have hLpos : 0 < L_lin ρ := by dsimp only [L_lin]; nlinarith
    have hIpos : 0 < 1 / (4 * ρ) := by positivity
    dsimp only [r_rad]
    by_cases hs : s_r ρ = 0
    · rw [hs]; linarith
    · have hspos : 0 < s_r ρ := lt_of_le_of_ne hs0 (Ne.symm hs)
      nlinarith [mul_nonneg (show 0 ≤ 1 - s_r ρ by linarith) hIpos.le]
  let δ_σ : ℝ := 1 / 16
  let T_map (u : Euc 2) : Euc 2 := (r_rad ‖u‖ / ‖u‖) • R_sgn u
  let σ_tiny (u : Euc 2) : Euc 3 :=
    if ‖u‖ ≤ 1 / 2 then s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • R_sgn u))
    else s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map u)))
  have hT_norm (u : Euc 2) (hu0 : 0 < ‖u‖) (huhi : ‖u‖ < 1 + 1 / 8) : ‖T_map u‖ = r_rad ‖u‖ := by
    dsimp only [T_map]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hrrad_pos _ hu0 huhi).le hu0.le), s31sReflY_norm, div_mul_cancel₀ _ hu0.ne']
  have hOverlap : ∀ u : Euc 2, 1 / 4 < ‖u‖ → ‖u‖ < 9 / 16 →
      s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • R_sgn u)) =
      s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map u))) := fun u hlo hhi => by
    have hu0 : 0 < ‖u‖ := by linarith
    have hrr : r_rad ‖u‖ = 1 / (4 * ‖u‖) := hrrad_le916 ‖u‖ hhi.le
    have hTn : 7 / 16 ≤ ‖T_map u‖ := by rw [hT_norm u hu0 (by linarith), hrr, le_div_iff₀ (by positivity)]; linarith
    rw [hF_out _ hTn]
    have hw_ne : (4 : ℝ) • R_sgn u ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm, norm_zero] at this; linarith
    rw [s31sInvStereoPlus_eq_invStereoMinus hw_ne]
    congr 2
    dsimp only [T_map]; rw [hrr, norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm, smul_smul]
    congr 1; field_simp [hu0.ne']
  have hσ_in_916 : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
      σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • R_sgn u)) := fun u hu => by
    dsimp only [σ_tiny]; split_ifs with hle
    · rfl
    · exact (hOverlap u (by linarith) hu).symm
  have hσ_out_14 : ∀ u : Euc 2, 1 / 4 < ‖u‖ →
      σ_tiny u = s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map u))) := fun u hu => by
    dsimp only [σ_tiny]; split_ifs with hle
    · exact hOverlap u hu (by linarith)
    · rfl
  have hT_cd : ContDiffOn ℝ ∞ T_map {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + 1 / 8} := by
    have hnorm_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => ‖u‖) {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + 1 / 8} :=
      fun u hu => (contDiffAt_norm ℝ (norm_pos_iff.mp hu.1)).contDiffWithinAt
    exact ((hrrad_cd.comp hnorm_cd fun _ hu => hu.1).div hnorm_cd fun _ hu => hu.1.ne').smul R_sgn.contDiff.contDiffOn
  have hT_imm : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < 1 + 1 / 8 → Function.Injective (fderiv ℝ T_map u) := fun u hu0 huhi => by
    have hnorm_at : HasFDerivAt (fun x : Euc 2 => ‖x‖) ((‖u‖⁻¹ : ℝ) • innerSL ℝ u) u := by
      have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
        simpa only [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt
      have hrt : HasDerivAt Real.sqrt (1 / (2 * ‖u‖)) (‖u‖ ^ 2) := by
        simpa [Real.sqrt_sq hu0.le] using Real.hasDerivAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)
      have hcomp : HasFDerivAt (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2)) ((1 / (2 * ‖u‖)) • ((2 : ℝ) • innerSL ℝ u)) u :=
        hrt.comp_hasFDerivAt u hsq
      have heq : (fun x : Euc 2 => Real.sqrt (‖x‖ ^ 2)) = fun x => ‖x‖ := funext fun x => Real.sqrt_sq (norm_nonneg x)
      rw [heq] at hcomp; convert hcomp using 1; ext v; simp [smul_smul]
    let c_sc (ρ : ℝ) : ℝ := r_rad ρ / ρ
    have hc_hd : HasDerivAt c_sc ((deriv r_rad ‖u‖ * ‖u‖ - r_rad ‖u‖) / ‖u‖ ^ 2) ‖u‖ := by
      have h1 : HasDerivAt c_sc ((deriv r_rad ‖u‖ * ‖u‖ - r_rad ‖u‖ * 1) / ‖u‖ ^ 2) ‖u‖ :=
        ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hu0)).differentiableAt (by simp)).hasDerivAt.div (hasDerivAt_id ‖u‖) hu0.ne'
      rwa [mul_one] at h1
    have hT_fd : HasFDerivAt T_map
        ((r_rad ‖u‖ / ‖u‖) • R_sgn +
         ((((deriv r_rad ‖u‖ * ‖u‖ - r_rad ‖u‖) / ‖u‖ ^ 2) • ((‖u‖⁻¹ : ℝ) • innerSL ℝ u)).smulRight (R_sgn u))) u :=
      (hc_hd.comp_hasFDerivAt u hnorm_at).smul R_sgn.hasFDerivAt
    rw [hT_fd.fderiv]; rw [injective_iff_map_eq_zero]; intro v hv
    have hr_pos := hrrad_pos ‖u‖ hu0 huhi
    have hderiv_neg := hrrad_deriv_neg ‖u‖ hu0 huhi
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply] at hv
    have hR : R_sgn ((((deriv r_rad ‖u‖ * ‖u‖ - r_rad ‖u‖) / ‖u‖ ^ 2 * (‖u‖⁻¹ * ⟪u, v⟫)) • u) + (r_rad ‖u‖ / ‖u‖) • v) = 0 := by
      rw [add_comm] at hv
      simpa [map_add, map_smul, smul_smul] using hv
    have hcomb := (injective_iff_map_eq_zero _).mp (s31sReflY_injective flipY) _ hR
    have hinner := congrArg (fun w => ⟪u, w⟫) hcomb
    rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hcoef : (deriv r_rad ‖u‖ * ‖u‖ - r_rad ‖u‖) / ‖u‖ ^ 2 * (‖u‖⁻¹ * ⟪u, v⟫) * ‖u‖ ^ 2 +
        r_rad ‖u‖ / ‖u‖ * ⟪u, v⟫ = deriv r_rad ‖u‖ * ⟪u, v⟫ := by field_simp [hu0.ne']; ring
    rw [hcoef] at hinner
    have huv0 : ⟪u, v⟫ = 0 := (mul_eq_zero.mp hinner).resolve_left hderiv_neg.ne
    rw [huv0, mul_zero, mul_zero, zero_smul, zero_add] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_left (div_pos hr_pos hu0).ne'
  have hT_inj : Set.InjOn T_map {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + 1 / 8} := fun u₁ hu₁ u₂ hu₂ hEq => by
    have hn : r_rad ‖u₁‖ = r_rad ‖u₂‖ := by rw [← hT_norm u₁ hu₁.1 hu₁.2, ← hT_norm u₂ hu₂.1 hu₂.2, hEq]
    have hreq : ‖u₁‖ = ‖u₂‖ := hrrad_anti.injOn hu₁ hu₂ hn
    have hsc_pos : 0 < r_rad ‖u₁‖ / ‖u₁‖ := div_pos (hrrad_pos _ hu₁.1 hu₁.2) hu₁.1
    dsimp only [T_map] at hEq; rw [hreq] at hEq
    exact s31sReflY_injective flipY (smul_right_injective (Euc 2) (by rw [← hreq]; exact hsc_pos.ne') hEq)
  have hF_pres_le : ∀ x : Euc 2, ‖F.toEquiv x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 / 2 := fun x => by
    constructor
    · intro hle; by_contra hgt; push Not at hgt
      rw [hF_out x (by linarith)] at hle; linarith
    · intro hle; by_contra hgt; push Not at hgt
      have hfix := hF_out (F.toEquiv x) (by linarith)
      have heq := F.toEquiv.injective hfix; rw [heq] at hgt; linarith
  refine ⟨flipY, r_tiny, δ_σ, r_rad, σ_tiny, hrtiny0, h4rtiny, by norm_num [δ_σ], le_rfl,
    hrrad_cd, hrrad_anti, hrrad_pos, by rw [hrrad_ge1316 1 (by norm_num)]; simp [L_lin],
    fun ρ hlo hhi => by rw [hrrad_ge1316 ρ (by linarith)]; dsimp only [L_lin, δ_σ] at hhi ⊢; nlinarith,
    fun ρ hlo hhi => hrrad_deriv_neg ρ (by linarith) (by dsimp only [δ_σ] at hhi; linarith),
    ?_, ?_, ?_, ?_, fun u hu => hσ_in_916 u (by linarith), ?_, ?_⟩
  · intro u hu; rw [mem_ball_zero_iff] at hu
    by_cases hlt : ‖u‖ < 9 / 16
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with x hx using hσ_in_916 x hx
      exact (((s31sRotZ swarmZeroAngle).contDiff.comp (contDiff_s31sInvStereoPlus.comp (R_sgn.contDiff.const_smul (4 : ℝ)))).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hgt : 1 / 4 < ‖u‖ := by linarith [not_lt.mp hlt]
      have hop : IsOpen {x : Euc 2 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1 + 1 / 8} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hop0 : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + 1 / 8} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : σ_tiny =ᶠ[𝓝 u] fun x => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map x))) := by
        filter_upwards [hop.mem_nhds ⟨hgt, by dsimp only [δ_σ] at hu; linarith⟩] with x hx using hσ_out_14 x hx.1
      have hcd : ContDiffAt ℝ ∞ (fun x => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map x)))) u :=
        ((s31sRotZ swarmZeroAngle).contDiff.comp (contDiff_s31sInvStereoMinus.comp F.contDiff_toFun)).contDiffAt.comp u
          (hT_cd.contDiffAt (hop0.mem_nhds ⟨by linarith [hgt], by dsimp only [δ_σ] at hu; linarith⟩))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro u _; dsimp only [σ_tiny]; split_ifs <;> rw [s31sRotZ_norm]
    · exact s31sInvStereoPlus_norm _
    · exact s31sInvStereoMinus_norm _
  · intro u hu
    by_cases hlt : ‖u‖ < 9 / 16
    · have hev : σ_tiny =ᶠ[𝓝 u] fun x => s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • R_sgn x)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with x hx using hσ_in_916 x hx
      rw [hev.fderiv_eq]
      have hfd := (s31sRotZ swarmZeroAngle).hasFDerivAt.comp u
        ((contDiff_s31sInvStereoPlus.differentiable (by simp) _).hasFDerivAt.comp u ((4 : ℝ) • R_sgn).hasFDerivAt)
      change Function.Injective (fderiv ℝ (s31sRotZ swarmZeroAngle ∘ s31sInvStereoPlus ∘ ((4 : ℝ) • R_sgn)) u)
      rw [hfd.fderiv]
      exact (s31sRotZ_injective swarmZeroAngle).comp ((s31sInvStereoPlus_fderiv_inj _).comp
        ((smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)).comp (s31sReflY_injective flipY)))
    · have hgt : 1 / 4 < ‖u‖ := by linarith [not_lt.mp hlt]
      have hop : IsOpen {x : Euc 2 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1 + 1 / 8} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hop0 : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 1 + 1 / 8} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hev : σ_tiny =ᶠ[𝓝 u] fun x => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (F.toEquiv (T_map x))) := by
        filter_upwards [hop.mem_nhds ⟨hgt, by dsimp only [δ_σ] at hu; linarith⟩] with x hx using hσ_out_14 x hx.1
      rw [hev.fderiv_eq]
      have hTd : DifferentiableAt ℝ T_map u :=
        (hT_cd.contDiffAt (hop0.mem_nhds ⟨by linarith [hgt], by dsimp only [δ_σ] at hu; linarith⟩)).differentiableAt (by simp)
      have hFd : DifferentiableAt ℝ F.toEquiv (T_map u) := F.contDiff_toFun.differentiable (by simp) _
      have hF_inj : Function.Injective (fderiv ℝ F.toEquiv (T_map u)) := by
        have hcomp := ((F.contDiff_invFun.differentiable (by simp) _).hasFDerivAt.comp _ hFd.hasFDerivAt).fderiv
        have hid : (F.toEquiv.symm ∘ F.toEquiv) = id := funext F.toEquiv.left_inv
        rw [hid, fderiv_id] at hcomp
        intro a b hab
        have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
        have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [ha, hb, hab]
      have hfd := (s31sRotZ swarmZeroAngle).hasFDerivAt.comp u
        ((contDiff_s31sInvStereoMinus.differentiable (by simp) _).hasFDerivAt.comp u (hFd.hasFDerivAt.comp u hTd.hasFDerivAt))
      change Function.Injective (fderiv ℝ (s31sRotZ swarmZeroAngle ∘ s31sInvStereoMinus ∘ F.toEquiv ∘ T_map) u)
      rw [hfd.fderiv]
      exact (s31sRotZ_injective swarmZeroAngle).comp ((s31sInvStereoMinus_fderiv_inj _).comp (hF_inj.comp (hT_imm u (by linarith) (by dsimp only [δ_σ] at hu; linarith))))
  · intro u₁ hu₁ u₂ hu₂ hEq
    rw [mem_closedBall_zero_iff] at hu₁ hu₂
    by_cases h1 : ‖u₁‖ < 1 / 2
    · by_cases h2 : ‖u₂‖ < 1 / 2
      · rw [hσ_in_916 u₁ (by linarith), hσ_in_916 u₂ (by linarith)] at hEq
        exact s31sReflY_injective flipY (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)
          (s31sInvStereoPlus_injective (s31sRotZ_injective swarmZeroAngle hEq)))
      · exfalso; push Not at h2
        rw [hσ_in_916 u₁ (by linarith), hσ_out_14 u₂ (by linarith)] at hEq
        have hEq' := s31sRotZ_injective swarmZeroAngle hEq
        by_cases hu10 : u₁ = 0
        · subst hu10
          have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
          simp only [map_zero, smul_zero, s31sInvStereoPlus, norm_zero, zero_pow two_ne_zero, zero_sub, zero_add,
            div_one, Matrix.cons_val_zero] at h0
          linarith [s31sInvStereoMinus_fst_gt_neg_one (F.toEquiv (T_map u₂))]
        · have hw_ne : (4 : ℝ) • R_sgn u₁ ≠ 0 := by
            intro h0; exact hu10 (s31sReflY_injective flipY (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0) (by simpa using h0)))
          rw [s31sInvStereoPlus_eq_invStereoMinus hw_ne] at hEq'
          have hveq := s31sInvStereoMinus_injective hEq'
          have hnorm1 : 1 / 2 < ‖(‖(4 : ℝ) • R_sgn u₁‖ ^ 2)⁻¹ • ((4 : ℝ) • R_sgn u₁)‖ := by
            have hwn : ‖(4 : ℝ) • R_sgn u₁‖ = 4 * ‖u₁‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm]
            have hup : 0 < ‖u₁‖ := norm_pos_iff.mpr hu10
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hwn]
            have hfrac : ((4 * ‖u₁‖) ^ 2)⁻¹ * (4 * ‖u₁‖) = 1 / (4 * ‖u₁‖) := by field_simp [hup.ne']
            rw [hfrac, lt_div_iff₀ (by positivity)]; linarith
          have hnorm2 : ‖F.toEquiv (T_map u₂)‖ ≤ 1 / 2 := (hF_pres_le _).mpr (by
            rw [hT_norm u₂ (by linarith) (by dsimp only [δ_σ] at hu₂; linarith)]
            have hle : r_rad ‖u₂‖ ≤ r_rad (1 / 2) := by
              rcases eq_or_lt_of_le h2 with heq | hlt
              · rw [← heq]
              · exact (hrrad_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by dsimp only [δ_σ] at hu₂; linarith⟩ hlt).le
            rw [hrrad_le916 (1 / 2) (by norm_num)] at hle; linarith)
          rw [hveq] at hnorm1; linarith
    · push Not at h1
      by_cases h2 : ‖u₂‖ < 1 / 2
      · exfalso
        rw [hσ_out_14 u₁ (by linarith), hσ_in_916 u₂ (by linarith)] at hEq
        have hEq' := (s31sRotZ_injective swarmZeroAngle hEq).symm
        by_cases hu20 : u₂ = 0
        · subst hu20
          have h0 := congrArg (fun p : Euc 3 => p 0) hEq'
          simp only [map_zero, smul_zero, s31sInvStereoPlus, norm_zero, zero_pow two_ne_zero, zero_sub, zero_add,
            div_one, Matrix.cons_val_zero] at h0
          linarith [s31sInvStereoMinus_fst_gt_neg_one (F.toEquiv (T_map u₁))]
        · have hw_ne : (4 : ℝ) • R_sgn u₂ ≠ 0 := by
            intro h0; exact hu20 (s31sReflY_injective flipY (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0) (by simpa using h0)))
          rw [s31sInvStereoPlus_eq_invStereoMinus hw_ne] at hEq'
          have hveq := s31sInvStereoMinus_injective hEq'
          have hnorm2 : 1 / 2 < ‖(‖(4 : ℝ) • R_sgn u₂‖ ^ 2)⁻¹ • ((4 : ℝ) • R_sgn u₂)‖ := by
            have hwn : ‖(4 : ℝ) • R_sgn u₂‖ = 4 * ‖u₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm]
            have hup : 0 < ‖u₂‖ := norm_pos_iff.mpr hu20
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hwn]
            have hfrac : ((4 * ‖u₂‖) ^ 2)⁻¹ * (4 * ‖u₂‖) = 1 / (4 * ‖u₂‖) := by field_simp [hup.ne']
            rw [hfrac, lt_div_iff₀ (by positivity)]; linarith
          have hnorm1 : ‖F.toEquiv (T_map u₁)‖ ≤ 1 / 2 := (hF_pres_le _).mpr (by
            rw [hT_norm u₁ (by linarith) (by dsimp only [δ_σ] at hu₁; linarith)]
            have hle : r_rad ‖u₁‖ ≤ r_rad (1 / 2) := by
              rcases eq_or_lt_of_le h1 with heq | hlt
              · rw [← heq]
              · exact (hrrad_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by dsimp only [δ_σ] at hu₁; linarith⟩ hlt).le
            rw [hrrad_le916 (1 / 2) (by norm_num)] at hle; linarith)
          rw [hveq] at hnorm2; linarith
      · push Not at h2
        rw [hσ_out_14 u₁ (by linarith), hσ_out_14 u₂ (by linarith)] at hEq
        exact hT_inj ⟨by linarith, by dsimp only [δ_σ] at hu₁; linarith⟩ ⟨by linarith, by dsimp only [δ_σ] at hu₂; linarith⟩
          (F.toEquiv.injective (s31sInvStereoMinus_injective (s31sRotZ_injective swarmZeroAngle hEq)))
  · intro u hlo hhi
    rw [hσ_out_14 u (by linarith)]
    have hrr : r_rad ‖u‖ ≤ 2 * r_tiny := by
      rw [hrrad_ge1316 ‖u‖ (by linarith)]; dsimp only [L_lin]; nlinarith
    have hTn : ‖T_map u‖ ≤ 2 * r_tiny := by
      rw [hT_norm u (by linarith) (by dsimp only [δ_σ] at hhi; linarith)]; exact hrr
    rw [hF_in _ hTn]
    congr 2; dsimp only [f, T_map]
    rw [map_smul, s31sReflY_invol, div_eq_mul_inv, mul_smul]
  · intro p hp
    have hR_norm : ‖s31sRotZ (-swarmZeroAngle) p‖ = 1 := by rw [s31sRotZ_norm, hp]
    constructor
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, hvEq⟩
      rw [mem_closedBall_zero_iff] at hu; rw [mem_ball_zero_iff] at hv
      by_cases h1 : ‖u‖ < 1 / 2
      · by_cases hu0 : u = 0
        · subst hu0; rw [hσ_in_916 0 (by norm_num)] at hvEq
          have h0 := congrArg (fun q : Euc 3 => q 0) (s31sRotZ_injective swarmZeroAngle hvEq)
          simp only [map_zero, smul_zero, s31sInvStereoPlus, norm_zero, zero_pow two_ne_zero, zero_sub, zero_add,
            div_one, Matrix.cons_val_zero] at h0
          linarith [s31sInvStereoMinus_fst_gt_neg_one (g v)]
        · rw [hσ_in_916 u (by linarith)] at hvEq
          have hEq3 := s31sRotZ_injective swarmZeroAngle hvEq
          have hw_ne : (4 : ℝ) • R_sgn u ≠ 0 := by
            intro h0; exact hu0 (s31sReflY_injective flipY (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0) (by simpa using h0)))
          rw [s31sInvStereoPlus_eq_invStereoMinus hw_ne] at hEq3
          have hveq := s31sInvStereoMinus_injective hEq3
          have hgv : g v = F.toEquiv (R_sgn v) := by
            rw [hF_in (R_sgn v) (by rw [s31sReflY_norm]; linarith)]; dsimp only [f]; rw [s31sReflY_invol]
          have hnorm1 : 1 / 2 < ‖(‖(4 : ℝ) • R_sgn u‖ ^ 2)⁻¹ • ((4 : ℝ) • R_sgn u)‖ := by
            have hwn : ‖(4 : ℝ) • R_sgn u‖ = 4 * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm]
            have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hwn]
            have hfrac : ((4 * ‖u‖) ^ 2)⁻¹ * (4 * ‖u‖) = 1 / (4 * ‖u‖) := by field_simp [hup.ne']
            rw [hfrac, lt_div_iff₀ (by positivity)]; linarith
          have hnorm2 : ‖g v‖ ≤ 1 / 2 := by rw [hgv, hF_pres_le, s31sReflY_norm]; linarith
          rw [← hveq] at hnorm1; linarith
      · push Not at h1
        rw [hσ_out_14 u (by linarith)] at hvEq
        have hveq := s31sInvStereoMinus_injective (s31sRotZ_injective swarmZeroAngle hvEq)
        have hgv : g v = F.toEquiv (R_sgn v) := by
          rw [hF_in (R_sgn v) (by rw [s31sReflY_norm]; linarith)]; dsimp only [f]; rw [s31sReflY_invol]
        rw [hgv] at hveq
        have hTeq := F.toEquiv.injective hveq
        have hTge : r_tiny ≤ ‖T_map u‖ := by
          rw [hT_norm u (by linarith) (by linarith)]
          have hge : r_rad 1 ≤ r_rad ‖u‖ := by
            rcases eq_or_lt_of_le hu with heq | hlt
            · rw [heq]
            · exact (hrrad_anti ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt).le
          rw [hrrad_ge1316 1 (by norm_num)] at hge; simp only [L_lin, sub_self, zero_div, add_zero, mul_one] at hge; exact hge
        rw [← hTeq, s31sReflY_norm] at hTge; linarith
    · intro hnot
      let q := s31sRotZ (-swarmZeroAngle) p
      by_cases hq0 : q 0 = -1
      · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
        rw [hσ_in_916 0 (by norm_num)]
        have hq_eq : q = WithLp.toLp 2 ![(-1 : ℝ), 0, 0] := by
          have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hR_norm]; norm_num
          rw [hq0] at hsq
          have h1 : q 1 = 0 := by nlinarith only [hsq, sq_nonneg (q 1), sq_nonneg (q 2)]
          have h2 : q 2 = 0 := by nlinarith only [hsq, sq_nonneg (q 1), sq_nonneg (q 2)]
          ext i; fin_cases i <;> simp [hq0, h1, h2]
        have hinv0 : s31sInvStereoPlus ((4 : ℝ) • R_sgn 0) = q := by
          rw [hq_eq]; ext i; fin_cases i <;> simp [s31sInvStereoPlus]
        rw [hinv0]; exact s31sRotZ_inv_right swarmZeroAngle p
      · have hq0_gt : -1 < q 0 := by
          have hsq : q 0 ^ 2 ≤ 1 := by
            have := s31s_euc3_norm_sq q; rw [hR_norm] at this; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
          have hge : -1 ≤ q 0 := by nlinarith
          exact lt_of_le_of_ne hge (Ne.symm hq0)
        let y : Euc 2 := s31sStereoMinus q
        have hpy : p = s31sRotZ swarmZeroAngle (s31sInvStereoMinus y) := by
          dsimp only [y, q]; rw [s31sInvStereoMinus_stereo hR_norm hq0_gt, s31sRotZ_inv_right]
        let x : Euc 2 := F.toEquiv.symm y
        have hFx : F.toEquiv x = y := F.toEquiv.apply_symm_apply y
        have hx_ge : r_tiny ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          refine hnot ⟨R_sgn x, mem_ball_zero_iff.mpr (by rw [s31sReflY_norm]; exact hlt), ?_⟩
          have hgx : g (R_sgn x) = y := by rw [← hFx, hF_in x (by linarith)]
          dsimp only; rw [hgx, ← hpy]
        by_cases hx_gt : 1 / 2 < ‖x‖
        · have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx_gt; linarith
          let u : Euc 2 := (1 / (4 * ‖x‖ ^ 2)) • R_sgn x
          have hun : ‖u‖ = 1 / (4 * ‖x‖) := by
            dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), s31sReflY_norm]
            field_simp [norm_pos_iff.mpr hx_ne |>.ne']
          have hu_lt : ‖u‖ < 1 / 2 := by rw [hun, div_lt_iff₀ (by positivity)]; linarith
          refine ⟨u, mem_closedBall_zero_iff.mpr (by linarith), ?_⟩
          rw [hσ_in_916 u (by linarith), hpy]; congr 1
          have hw_ne : (4 : ℝ) • R_sgn u ≠ 0 := by
            intro h0; have hnorm0 := congrArg norm h0
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm, hun, norm_zero] at hnorm0
            have h4 : 4 * (1 / (4 * ‖x‖)) = ‖x‖⁻¹ := by field_simp [(norm_pos_iff.mpr hx_ne).ne']
            rw [h4] at hnorm0; exact (inv_pos.mpr (norm_pos_iff.mpr hx_ne)).ne' hnorm0
          rw [s31sInvStereoPlus_eq_invStereoMinus hw_ne]; congr 1
          rw [← hFx, hF_out x (by linarith)]
          dsimp only [u]; rw [map_smul, s31sReflY_invol, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
          have hcoef : ((4 * (1 / (4 * ‖x‖ ^ 2) * ‖x‖)) ^ 2)⁻¹ * 4 * (1 / (4 * ‖x‖ ^ 2)) = 1 := by
            field_simp [(norm_pos_iff.mpr hx_ne).ne']
          rw [hcoef, one_smul]
        · push Not at hx_gt
          have hIVT : ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, r_rad ρ = ‖x‖ := by
            have hcont : ContinuousOn r_rad (Set.Icc (1 / 2 : ℝ) 1) :=
              hrrad_cd.continuousOn.mono (by exact fun t ht => by change 0 < t; linarith [ht.1])
            have h12 : r_rad (1 / 2) = 1 / 2 := by rw [hrrad_le916 (1 / 2) (by norm_num)]; norm_num
            have h1 : r_rad 1 = r_tiny := by rw [hrrad_ge1316 1 (by norm_num)]; simp [L_lin]
            have hmem : ‖x‖ ∈ Set.Icc (r_rad 1) (r_rad (1 / 2)) := ⟨by rw [h1]; exact hx_ge, by rw [h12]; exact hx_gt⟩
            exact intermediate_value_Icc' (by norm_num) hcont hmem
          obtain ⟨ρ, ⟨hρ_lo, hρ_hi⟩, hρ_eq⟩ := hIVT
          have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hrtiny0 hx_ge
          let u : Euc 2 := (ρ / ‖x‖) • R_sgn x
          have hun : ‖u‖ = ρ := by
            dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), s31sReflY_norm, div_mul_cancel₀ _ hx_pos.ne']
          refine ⟨u, mem_closedBall_zero_iff.mpr (by linarith), ?_⟩
          rw [hσ_out_14 u (by linarith), hpy]; congr 2
          rw [← hFx]; congr 1
          dsimp only [T_map, u]; rw [hun, hρ_eq, map_smul, s31sReflY_invol, smul_smul]
          have hcoef : ‖x‖ / ρ * (ρ / ‖x‖) = 1 := by field_simp [hx_pos.ne', show ρ ≠ 0 by linarith]
          rw [hcoef, one_smul]

end S31STinyStereoPuncture

#print axioms s31s_exists_tiny_stereo_puncture

end Poincare4DModern.Core
