import Poincare4DModern.Core.BKKPR17_18SymContractGlue4D

/-!
# BKKPR Ch. 17: Smooth Symmetric Contraction Roof, Tube & Assembly (`BKKPR17_18SymContractRoof4D`)

Completes Steps 3.2–3.5 and Part 4 of the 4D smooth symmetric contraction of a punctured-torus
handle and an arbitrary positive-genus `SmoothModelSurfaceStage4D b` using BOTH dual caps
`C_A j` and `C_B j`:

1. **Part 1 (`botRoofMap2D`, `exists_botCollar_radius`, `archCapEllip4D`, `archCapBotCollar4D`)**:
   - Ellipse-to-circle collar (`ellipToCircle2D`) and bottom Taylor linearization collar (`g_bot`)
     connecting `archCapCore4D` (`‖y - (1, 0)‖ = 1/32`) to the round tube seam
     `torusLocalChart4D (R_tube • u, (-1/2 - symCs * v₀, symCs * v₁))`.
2. **Part 2 (`tubeNeck4D_rad_le`, `archCapVertTube4D`)**:
   - Vertical C-curve revolution tube (`tubeNeck4D R_tube (1/2) (2 * tubeHeight * symCs)`)
     connecting the flat roof `v₀ = -1/2` up to the base sheet `v₀ = 0`, strictly inside
     `R_tube / 2 ≤ ‖(α, β)‖ ≤ R_tube` (preserving the empty vertical shaft `‖(α, β)‖ ≤ R_tube / 3`!).
3. **Part 3 (`topChartPsi`, `exists_topCollar_radius`, `torusRoofCapB4D`)**:
   - Top Taylor linearization collar (`g_rev`) connecting `archCapVertTube4D` to the round
     puncture boundary `F_base (affDisc4D (1/8, 0) r_B (u, symCs • v))` of the thinned pair-of-pants
     base `F_base ∘ thinNormalMap4D symCs (1/2)`.
4. **Part 4 (`contractPuncturedTorusSym`, `symmetricContractSurfaceStage`)**:
   - Single `m = 3` call to `glueCapsIntoPuncturedBase4D` gluing `D_A^-`, `D_A^+`, and
     `torusRoofCapB4D` into `F_base_thin`, then gluing all `g` contracted handles into `S.baseMap`
     to produce `C : SmoothCap4D b` fixing an outer collar identically and preserving
     `SymTorusInvariant (R_tube j)` in every handle's `W_tor j` for ambient push-off!
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Poincare4DModern.Core

/-! ## Part 1 — Bottom Collar Linearization, Ellipse Collar & Bottom Taylor Collar -/

section BottomCollarAndEllip

/-- Exact 2D coordinate map `botRoofMap2D (α, β) = (1 + 8 * archHeight * α) • (cos β, sin β) - (1, 0)`
pulling `archMap4D symCs` on the flat roof back to `torusLocalChart4D`! -/
def botRoofMap2D (q : Euc2) : Euc2 :=
  (1 + 8 * archHeight * q 0) • rotAngle2D (q 1) torusBaseE0 - torusBaseE0

/-- Invertible diagonal differential `L_bot (dα, dβ) = (8 * archHeight * dα, dβ)` of `botRoofMap2D` at `0`. -/
def botRoofLinCLM : Euc2 →L[ℝ] Euc2 :=
  ({ toFun := fun q => WithLp.toLp 2 ![8 * archHeight * q 0, q 1]
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun s a => by ext i; fin_cases i <;> simp <;> ring } : Euc2 →ₗ[ℝ] Euc2).toContinuousLinearMap

/-- Inverse diagonal linear map `L_bot⁻¹ (x, y) = (x / (8 * archHeight), y)`. -/
def botRoofLinInvCLM : Euc2 →L[ℝ] Euc2 :=
  ({ toFun := fun q => WithLp.toLp 2 ![q 0 / (8 * archHeight), q 1]
     map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun s a => by ext i; fin_cases i <;> simp <;> ring } : Euc2 →ₗ[ℝ] Euc2).toContinuousLinearMap

lemma botRoofLinInv_leftInv (q : Euc2) : botRoofLinInvCLM (botRoofLinCLM q) = q := by
  have hH : archHeight ≠ 0 := by linarith only [archHeight_bounds.1]
  ext i; fin_cases i
  · change (8 * archHeight * q 0) / (8 * archHeight) = q 0; field_simp [hH]
  · rfl

lemma botRoofLinInv_rightInv (q : Euc2) : botRoofLinCLM (botRoofLinInvCLM q) = q := by
  have hH : archHeight ≠ 0 := by linarith only [archHeight_bounds.1]
  ext i; fin_cases i
  · change 8 * archHeight * (q 0 / (8 * archHeight)) = q 0; field_simp [hH]
  · rfl

lemma norm_botRoofLinCLM_le (q : Euc2) : ‖botRoofLinCLM q‖ ≤ 8 * ‖q‖ := by
  have hsq : ‖botRoofLinCLM q‖ ^ 2 ≤ (8 * ‖q‖) ^ 2 := by
    rw [mul_pow, euc2_norm_sq_expand, euc2_norm_sq_expand]
    change (8 * archHeight * q 0) ^ 2 + (q 1) ^ 2 ≤ 8 ^ 2 * (q 0 ^ 2 + q 1 ^ 2)
    have hH := archHeight_bounds
    have h1 : (8 * archHeight) ^ 2 ≤ 64 := by nlinarith only [hH.1, hH.2]
    nlinarith only [h1, sq_nonneg (q 0), sq_nonneg (q 1)]
  nlinarith only [hsq, norm_nonneg (botRoofLinCLM q), norm_nonneg q]

lemma norm_botRoofLinInvCLM_ge (q : Euc2) : (1 / 8 : ℝ) * ‖q‖ ≤ ‖botRoofLinInvCLM q‖ := by
  have h := norm_botRoofLinCLM_le (botRoofLinInvCLM q)
  rw [botRoofLinInv_rightInv] at h
  linarith only [h]

lemma botRoofMap2D_zero : botRoofMap2D 0 = 0 := by
  ext i; fin_cases i <;> simp [botRoofMap2D, rotAngle2D, torusBaseE0]

lemma contDiff_botRoofMap2D : ContDiff ℝ ∞ botRoofMap2D := by
  have hEq : botRoofMap2D = fun q : Euc2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(1 + 8 * archHeight * q 0) * Real.cos (q 1) - 1,
          (1 + 8 * archHeight * q 0) * Real.sin (q 1)] := by
    funext q; ext i; fin_cases i <;> simp [botRoofMap2D, rotAngle2D, torusBaseE0]
  rw [hEq]
  have hp0 : ContDiff ℝ ∞ (fun q : Euc2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun q : Euc2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact ((contDiff_const.add (contDiff_const.mul hp0)).mul (Real.contDiff_cos.comp hp1)).sub contDiff_const
  · exact (contDiff_const.add (contDiff_const.mul hp0)).mul (Real.contDiff_sin.comp hp1)

lemma hasFDerivAt_botRoofMap2D_zero : HasFDerivAt botRoofMap2D botRoofLinCLM 0 := by
  have hp0 : HasFDerivAt (fun q : Euc2 => q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Euc2 => q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hr : HasFDerivAt (fun q : Euc2 => 1 + 8 * archHeight * q 0)
      ((8 * archHeight) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (hp0.const_mul (8 * archHeight)).const_add 1
  have hcos : HasFDerivAt (fun q : Euc2 => Real.cos (q 1)) (0 : Euc2 →L[ℝ] ℝ) 0 := by
    have h := (Real.hasDerivAt_cos (0 : ℝ)).hasFDerivAt.comp (0 : Euc2) hp1
    refine h.congr_fderiv ?_; ext v; simp
  have hsin : HasFDerivAt (fun q : Euc2 => Real.sin (q 1)) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).hasFDerivAt.comp (0 : Euc2) hp1
    refine h.congr_fderiv ?_; ext v; simp
  have hf0 : HasFDerivAt (fun q : Euc2 => (1 + 8 * archHeight * q 0) * Real.cos (q 1) - 1)
      ((8 * archHeight) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    refine ((hr.mul hcos).sub_const 1).congr_fderiv ?_
    ext v; simp
  have hf1 : HasFDerivAt (fun q : Euc2 => (1 + 8 * archHeight * q 0) * Real.sin (q 1))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    refine (hr.mul hsin).congr_fderiv ?_
    ext v; simp
  have hpi : HasFDerivAt (fun q : Euc2 => fun i : Fin 2 =>
      ![(1 + 8 * archHeight * q 0) * Real.cos (q 1) - 1,
        (1 + 8 * archHeight * q 0) * Real.sin (q 1)] i)
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | 0 => (8 * archHeight) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 1 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  have hEq : botRoofMap2D = fun q : Euc2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![(1 + 8 * archHeight * q 0) * Real.cos (q 1) - 1,
          (1 + 8 * archHeight * q 0) * Real.sin (q 1)] := by
    funext q; ext i; fin_cases i <;> simp [botRoofMap2D, rotAngle2D, torusBaseE0]
  rw [hEq]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp (0 : Euc2) hpi).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [botRoofLinCLM]

/-- Exact match of `archMap4D symCs (torusBaseE0 + botRoofMap2D q, v)` with `torusLocalChart4D` on the flat roof! -/
lemma archMap4D_botRoofMap2D {q v : Euc2} (hq0 : |q 0| ≤ 1 / 128) :
    archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofMap2D q, v)) =
      torusLocalChart4D (euc2ProdToEuc4 (q, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * v 0, symCs * v 1])) := by
  have hy_eq : torusBaseE0 + botRoofMap2D q = (1 + 8 * archHeight * q 0) • rotAngle2D (q 1) torusBaseE0 := by
    unfold botRoofMap2D; abel
  have hH := archHeight_bounds
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  have hrad_lo : 15 / 16 ≤ 1 + 8 * archHeight * q 0 := by nlinarith only [(abs_le.mp hq0).1, hH.1, hH.2]
  have hrad_hi : 1 + 8 * archHeight * q 0 ≤ 17 / 16 := by nlinarith only [(abs_le.mp hq0).2, hH.1, hH.2]
  have hnorm_y : ‖torusBaseE0 + botRoofMap2D q‖ = 1 + 8 * archHeight * q 0 := by
    rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hrad_lo]),
      norm_rotAngle2D, norm_torusBaseE0, mul_one]
  rw [archMap4D_flat_roof symCs (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_y]; exact hrad_lo)
    (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_y]; exact hrad_hi)]
  unfold torusLocalChart4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hnorm_y, hy_eq, smul_smul,
    inv_mul_cancel₀ (by linarith only [hrad_lo]), one_smul]
  congr 1
  congr 1; field_simp [hH_pos.ne']; ring

/-- Existence of a positive bottom-collar radius `r_bot ≤ 1 / 1024` such that for every
`0 < R_tube ≤ r_bot`, the blended map `g_bot` from `exists_2d_taylor_collar_diffeo` satisfies BOTH
the collar diffeomorphism properties AND `‖botRoofLinInvCLM (g_bot u) - u‖ ≤ (1 / 8) * ‖u‖` on `closedBall 0 2`! -/
theorem exists_botCollar_radius :
    ∃ r_bot > 0, r_bot ≤ 1 / 1024 ∧ ∀ R_tube : ℝ, 0 < R_tube → R_tube ≤ r_bot →
      let χ : Euc2 → ℝ := fun u => Real.smoothTransition (2 * (‖u‖ - 1))
      let g_bot : Euc2 → Euc2 := fun u => (1 - χ u) • (R_tube⁻¹ • botRoofMap2D (R_tube • u)) + χ u • botRoofLinCLM u
      (∀ u : Euc2, ‖u‖ ≤ 1 → g_bot u = R_tube⁻¹ • botRoofMap2D (R_tube • u)) ∧
      (∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_bot u = botRoofLinCLM u) ∧
      ContDiffOn ℝ ∞ g_bot (Metric.ball (0 : Euc2) 2) ∧
      (∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g_bot u)) ∧
      Set.InjOn g_bot (Metric.closedBall (0 : Euc2) 2) ∧
      (∀ u : Euc2, ‖u‖ ≤ 2 → ‖botRoofLinInvCLM (g_bot u) - u‖ ≤ (1 / 8 : ℝ) * ‖u‖) := by
  have hfd0 : fderiv ℝ botRoofMap2D 0 = botRoofLinCLM := hasFDerivAt_botRoofMap2D_zero.fderiv
  have hbij0 : Function.Bijective (fderiv ℝ botRoofMap2D 0) := by
    rw [hfd0]
    exact ⟨fun a b hab => by rw [← botRoofLinInv_leftInv a, ← botRoofLinInv_leftInv b, hab],
      fun y => ⟨botRoofLinInvCLM y, botRoofLinInv_rightInv y⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ :=
    exists_2d_taylor_collar_diffeo isOpen_univ (mem_univ (0 : Euc2)) contDiff_botRoofMap2D.contDiffOn
      botRoofMap2D_zero hbij0
  -- Continuity of `fderiv ℝ (botRoofLinInvCLM ∘ botRoofMap2D)` at `0` (where it equals `id`)!
  let h_norm : Euc2 → Euc2 := botRoofLinInvCLM ∘ botRoofMap2D
  have hh_cd : ContDiff ℝ ∞ h_norm := botRoofLinInvCLM.contDiff.comp contDiff_botRoofMap2D
  have hh_fd0 : fderiv ℝ h_norm 0 = ContinuousLinearMap.id ℝ Euc2 := by
    have h1 := botRoofLinInvCLM.hasFDerivAt.comp (0 : Euc2) hasFDerivAt_botRoofMap2D_zero
    rw [h1.fderiv]; exact ContinuousLinearMap.ext fun v => botRoofLinInv_leftInv v
  have hh_cont : ContinuousAt (fderiv ℝ h_norm) 0 :=
    (hh_cd.continuous_fderiv (by simp)).continuousAt
  obtain ⟨ρ, hρ_pos, hρ_df⟩ := Metric.continuousAt_iff.mp hh_cont (1 / 8) (by norm_num)
  let r_bot : ℝ := min (1 / 1024) (min r₀ (ρ / 4))
  have hr_bot_pos : 0 < r_bot := lt_min (by norm_num) (lt_min hr₀_pos (by positivity))
  refine ⟨r_bot, hr_bot_pos, min_le_left _ _, fun R_tube hR0 hRle => ?_⟩
  have hRr₀ : R_tube ≤ r₀ := hRle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRρ : R_tube ≤ ρ / 4 := hRle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, hg1, hg2, hg_cd, hg_bij, hg_inj, _, _, _, _, _⟩ := hr₀_spec R_tube hR0 hRr₀
  simp only [hfd0] at hg1 hg2 hg_cd hg_bij hg_inj
  refine ⟨hg1, hg2, hg_cd, hg_bij, hg_inj, fun u hu2 => ?_⟩
  -- MVT on `y ↦ h_norm y - y` on `closedBall 0 (2 * R_tube)`!
  have hmv : ‖h_norm (R_tube • u) - R_tube • u‖ ≤ (1 / 8 : ℝ) * ‖R_tube • u‖ := by
    have hconv : Convex ℝ (Metric.closedBall (0 : Euc2) (2 * R_tube)) := convex_closedBall _ _
    have hdiff : ∀ y ∈ Metric.closedBall (0 : Euc2) (2 * R_tube),
        DifferentiableAt ℝ (fun w => h_norm w - w) y := fun y _ =>
      (hh_cd.differentiable (by simp) y).sub differentiableAt_id
    have hnorm_df : ∀ y ∈ Metric.closedBall (0 : Euc2) (2 * R_tube),
        ‖fderiv ℝ (fun w => h_norm w - w) y‖ ≤ 1 / 8 := fun y hy => by
      have hfd : fderiv ℝ (fun w => h_norm w - w) y = fderiv ℝ h_norm y - ContinuousLinearMap.id ℝ Euc2 :=
        ((hh_cd.differentiable (by simp) y).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
      rw [hfd, ← hh_fd0]
      have hlt : dist y 0 < ρ := by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.mp hy, hRρ]
      exact (by simpa [dist_eq_norm] using hρ_df hlt : ‖fderiv ℝ h_norm y - fderiv ℝ h_norm 0‖ < 1 / 8).le
    have hru : R_tube • u ∈ Metric.closedBall (0 : Euc2) (2 * R_tube) :=
      mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; nlinarith only [hR0, hu2])
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_df (mem_closedBall_self (by positivity)) hru
    have hh0 : h_norm 0 = 0 := by simp [h_norm, botRoofMap2D_zero]
    simpa [hh0] using h
  have hrem : ‖R_tube⁻¹ • h_norm (R_tube • u) - u‖ ≤ (1 / 8 : ℝ) * ‖u‖ := by
    rw [show R_tube⁻¹ • h_norm (R_tube • u) - u = R_tube⁻¹ • (h_norm (R_tube • u) - R_tube • u) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul],
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0] at hmv
    calc R_tube⁻¹ * ‖h_norm (R_tube • u) - R_tube • u‖ ≤ R_tube⁻¹ * ((1 / 8 : ℝ) * (R_tube * ‖u‖)) :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = (1 / 8 : ℝ) * ‖u‖ := by field_simp [hR0.ne']
  set χ := Real.smoothTransition (2 * (‖u‖ - 1))
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  have hEq : botRoofLinInvCLM ((1 - χ) • (R_tube⁻¹ • botRoofMap2D (R_tube • u)) + χ • botRoofLinCLM u) - u =
      (1 - χ) • (R_tube⁻¹ • h_norm (R_tube • u) - u) := by
    rw [map_add, map_smul, map_smul, map_smul, botRoofLinInv_leftInv]
    change (1 - χ) • (R_tube⁻¹ • h_norm (R_tube • u)) + χ • u - u = _
    module
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hχ1])]
  calc (1 - χ) * ‖R_tube⁻¹ • h_norm (R_tube • u) - u‖ ≤ 1 * ((1 / 8 : ℝ) * ‖u‖) :=
        mul_le_mul (by linarith only [hχ0]) hrem (norm_nonneg _) zero_le_one
    _ = (1 / 8 : ℝ) * ‖u‖ := one_mul _

/-- Helper: `ellipToCircle2D` radial lower bound in `botRoofLinInvCLM` coordinates! -/
lemma ellipToCircle2D_botNorm_bounds {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    {w : Euc2} (h1 : 1 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) :
    let a₀ := 16 * archHeight * R_tube
    let b₀ := 2 * R_tube
    let e := ellipToCircle2D a₀ b₀ (1 / 32) w
    ‖e‖ ≤ 1 / 32 ∧
    (‖w‖ < 2 → ‖e‖ < 1 / 32) ∧
    2 * R_tube ≤ ‖botRoofLinInvCLM e‖ ∧
    (1 < ‖w‖ → 2 * R_tube < ‖botRoofLinInvCLM e‖) := by
  have hH := archHeight_bounds
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  have ha0 : 0 < 16 * archHeight * R_tube := by positivity
  have hb0 : 0 < 2 * R_tube := by positivity
  have haR : 16 * archHeight * R_tube < 1 / 32 := by nlinarith only [hH.2, hR0, hR_le]
  have hbR : 2 * R_tube < 1 / 32 := by linarith only [hR0, hR_le]
  have hlt : ‖w‖ < 2 → ‖ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w‖ < 1 / 32 :=
    fun h => ellipToCircle2D_norm_lt ha0 hb0 haR hbR h1 h
  have hle : ‖ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w‖ ≤ 1 / 32 := by
    by_cases h : ‖w‖ < 2
    · exact (hlt h).le
    · have hw2 : ‖w‖ = 2 := le_antisymm h2 (not_lt.mp h)
      rw [ellipToCircle2D_outer _ _ _ hw2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hw2]; norm_num
  -- Compute `‖botRoofLinInvCLM e‖ ^ 2`!
  have hw_pos : 0 < ‖w‖ := by linarith only [h1]
  have hunit : (w 0 / ‖w‖) ^ 2 + (w 1 / ‖w‖) ^ 2 = 1 := by
    have hsq := euc2_norm_sq_expand w; field_simp [hw_pos.ne']; linarith only [hsq]
  set α := (16 * archHeight * R_tube + (1 / 32 - 16 * archHeight * R_tube) * (‖w‖ - 1)) / (8 * archHeight)
  set β := 2 * R_tube + (1 / 32 - 2 * R_tube) * (‖w‖ - 1)
  have hα_eq : α = 2 * R_tube + (1 / (256 * archHeight) - 2 * R_tube) * (‖w‖ - 1) := by
    dsimp only [α]; field_simp [hH_pos.ne']; ring
  have hα_slope : 0 < 1 / (256 * archHeight) - 2 * R_tube := by
    have h1 : (1 / 256 : ℝ) ≤ 1 / (256 * archHeight) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hH.2]
    linarith only [h1, hR_le]
  have hβ_slope : 0 < 1 / 32 - 2 * R_tube := by linarith only [hR_le]
  have hα_ge : 2 * R_tube ≤ α := by rw [hα_eq]; nlinarith only [hα_slope, h1]
  have hβ_ge : 2 * R_tube ≤ β := by dsimp [β]; nlinarith only [hβ_slope, h1]
  have hbn_sq : ‖botRoofLinInvCLM (ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w)‖ ^ 2 =
      α ^ 2 * (w 0 / ‖w‖) ^ 2 + β ^ 2 * (w 1 / ‖w‖) ^ 2 := by
    rw [euc2_norm_sq_expand]
    change (((16 * archHeight * R_tube + (1 / 32 - 16 * archHeight * R_tube) * (‖w‖ - 1)) * (w 0 / ‖w‖)) / (8 * archHeight)) ^ 2 +
        ((2 * R_tube + (1 / 32 - 2 * R_tube) * (‖w‖ - 1)) * (w 1 / ‖w‖)) ^ 2 = _
    dsimp only [α, β]; ring
  have hge_sq : (2 * R_tube) ^ 2 ≤ ‖botRoofLinInvCLM (ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w)‖ ^ 2 := by
    rw [hbn_sq]
    have ha2 : (2 * R_tube) ^ 2 ≤ α ^ 2 := by nlinarith only [hα_ge, hb0]
    have hb2 : (2 * R_tube) ^ 2 ≤ β ^ 2 := by nlinarith only [hβ_ge, hb0]
    nlinarith only [ha2, hb2, hunit, sq_nonneg (w 0 / ‖w‖), sq_nonneg (w 1 / ‖w‖)]
  have hgt_sq : 1 < ‖w‖ →
      (2 * R_tube) ^ 2 < ‖botRoofLinInvCLM (ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w)‖ ^ 2 := fun hgt => by
    rw [hbn_sq]
    have hα_gt : 2 * R_tube < α := by rw [hα_eq]; nlinarith only [hα_slope, hgt]
    have hβ_gt : 2 * R_tube < β := by dsimp [β]; nlinarith only [hβ_slope, hgt]
    have ha2 : (2 * R_tube) ^ 2 < α ^ 2 := by nlinarith only [hα_gt, hb0]
    have hb2 : (2 * R_tube) ^ 2 < β ^ 2 := by nlinarith only [hβ_gt, hb0]
    by_cases hx : w 0 / ‖w‖ = 0
    · have hy1 : (w 1 / ‖w‖) ^ 2 = 1 := by rw [hx] at hunit; linarith only [hunit]
      rw [hx, zero_pow two_ne_zero, mul_zero, zero_add, hy1, mul_one]; exact hb2
    · have hxp : 0 < (w 0 / ‖w‖) ^ 2 := sq_pos_of_ne_zero hx
      nlinarith only [ha2, hb2, hunit, hxp, sq_nonneg (w 1 / ‖w‖)]
  exact ⟨hle, hlt,
    by nlinarith only [hge_sq, norm_nonneg (botRoofLinInvCLM (ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w)), hb0],
    fun hgt => by nlinarith only [hgt_sq hgt, norm_nonneg (botRoofLinInvCLM (ellipToCircle2D (16 * archHeight * R_tube) (2 * R_tube) (1 / 32) w)), hb0]⟩

set_option maxHeartbeats 400000 in
/-- **Step 3.2 (`archCapEllip4D`)**: Attaches the ellipse-to-circle flat-roof collar onto `D_arch`
via `attachSmoothAnnulus4D`, matching `archMap4D symCs (torusBaseE0 + botRoofLinCLM (2 * R_tube • u), v)`
on its outer boundary and keeping `2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖`
on its entire open interior inside `W_tor`! -/
theorem archCapEllip4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_arch b_ellip : FramedDiskBoundary M K)
    (hb_arch : ∀ p : attachingRegion,
      b_arch.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + (1 / 32 : ℝ) • p.1.1.1, p.1.2.1))))
    (hb_ellip : ∀ p : attachingRegion,
      b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_arch : SmoothCap4D b_arch)
    (hDarch_rng_inv : Set.range D_arch.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing)
    (hDarch_rng_M : Set.range D_arch.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb)
    (hDarch_open : D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        1 / 32 < ‖archRoofY w - torusBaseE0‖})) ∪
      (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) :
    ∃ D : SmoothCap4D b_ellip,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖})) ∪
        (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  have hH := archHeight_bounds
  have hH_pos : 0 < archHeight := by linarith only [hH.1]
  let a₀ : ℝ := 16 * archHeight * R_tube
  let b₀ : ℝ := 2 * R_tube
  have ha0 : 0 < a₀ := by dsimp [a₀]; positivity
  have hb0 : 0 < b₀ := by dsimp [b₀]; positivity
  have haR : a₀ < 1 / 32 := by dsimp [a₀]; nlinarith only [hH.2, hR0, hR_le]
  have hbR : b₀ < 1 / 32 := by dsimp [b₀]; linarith only [hR0, hR_le]
  -- Annulus map: `z ↦ S.torusMap j (archMap4D symCs (torusBaseE0 + ellipToCircle2D a₀ b₀ (1/32) (radAff4D (-2) 4 z).1, z.2))`
  let liftE : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftE (radAff4D (-2) 4 z)
  let F_out : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (F_in4 z))
  -- Open neighborhood where `archMap4D symCs` is smooth & has bijective fderiv
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  -- Open domain `U_out` of `F_out`
  let U_rad : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D (-2) 4) U_rad :=
    (contDiffOn_radAff4D (-2) 4).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hrad_range : ∀ z ∈ U_rad,
      1 / 2 < ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ < 3 := fun z hz => by
    rw [radAff4D_norm (by linarith only [hz.1]) (by linarith only [hz.2])]
    constructor <;> linarith only [hz.1, hz.2]
  have hliftE_cd : ContDiffOn ℝ ∞ liftE {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.add ((contDiffOn_ellipToCircle2D a₀ b₀ (1 / 32)).comp euc4FstCLM.contDiff.contDiffOn
        fun _ hq => hq)).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad :=
    hliftE_cd.comp hrad_cd fun z hz => norm_ne_zero_iff.mp (by linarith only [(hrad_range z hz).1])
  let U_out : Set Euc4 := U_rad ∩ {z : Euc4 | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1) ∧
    0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)} ∩ F_in4 ⁻¹' U_arch_imm
  have hUout_open : IsOpen U_out := by
    have hnorm_rad : ContinuousOn (fun z => ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖) U_rad :=
      (continuous_norm.comp euc4FstCLM.continuous).comp_continuousOn hrad_cd.continuousOn
    have h1 : IsOpen (U_rad ∩ {z | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) :=
      (continuousOn_const.add (continuousOn_const.mul (hnorm_rad.sub continuousOn_const))).isOpen_inter_preimage
        hUrad_open isOpen_Ioi
    have h2 : IsOpen (U_rad ∩ {z | 0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) :=
      (continuousOn_const.add (continuousOn_const.mul (hnorm_rad.sub continuousOn_const))).isOpen_inter_preimage
        hUrad_open isOpen_Ioi
    have h3 : IsOpen (U_rad ∩ F_in4 ⁻¹' U_arch_imm) := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUarch_open
    have hEq : U_out = (U_rad ∩ {z | 0 < a₀ + (1 / 32 - a₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) ∩
        (U_rad ∩ {z | 0 < b₀ + (1 / 32 - b₀) * (‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ - 1)}) ∩
        (U_rad ∩ F_in4 ⁻¹' U_arch_imm) := by
      ext z; simp only [U_out, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hEq]; exact (h1.inter h2).inter h3
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 ∧
      31 / 32 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 33 / 32 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0‖ ≤ 1 / 32 ∧
      2 * R_tube ≤ ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → 2 * R_tube < ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖) := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ := by linarith only [hrn, h2]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 := by linarith only [hrn, h1]
    have heb := ellipToCircle2D_botNorm_bounds hR0 hR_le hw1 hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      dsimp only [F_in4, liftE]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftE]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hsub : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      rw [hfst, add_sub_cancel_left]
    have hy_lo : 31 / 32 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1))
      rw [sub_neg_eq_add, ← hfst, norm_torusBaseE0, norm_neg] at htri
      linarith only [htri, heb.1]
    have hy_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 33 / 32 := by
      rw [hfst]; calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 32 := by rw [norm_torusBaseE0]; linarith only [heb.1]
        _ = 33 / 32 := by norm_num
    refine ⟨hw1, hw2, hy_lo, hy_hi, by rw [hsnd]; exact hv, by rw [hsub]; exact heb.1,
      by rw [hsub]; exact heb.2.2.1, fun hlt => by rw [hsub]; exact heb.2.2.2 (by linarith only [hrn, hlt])⟩
  -- Key `SymTorusInvariant R_tube` bound on any `archMap4D symCs (F_in4 z)` (disjoint from shaft `‖q‖ ≤ R_tube / 3`)!
  have hFin4_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → SymTorusInvariant R_tube (archMap4D symCs (F_in4 z)) := fun {z} h1 h2 hv => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨htb.2.1, fun _ => htb.2.2.1, ?_, fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
      fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube / 3 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hβ_abs : |(euc4ToEuc2Prod q).1 1| ≤ R_tube / 3 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_z : archRoofY (archMap4D symCs (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).1 :=
      htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])
    have hroof_q : archRoofY (torusLocalChart4D q) = torusBaseE0 + botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
      abel
    have hbot_eq : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      have h := congrArg (fun w => archRoofY w - torusBaseE0) hEq
      rw [hroof_z, hroof_q, add_sub_cancel_left] at h; exact h.symm
    -- Upper bound `‖botRoofLinInvCLM (botRoofMap2D q.1)‖ < 2 * R_tube`!
    set α := (euc4ToEuc2Prod q).1 0; set β := (euc4ToEuc2Prod q).1 1
    have h0_lt : |botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)| ≤ R_tube := by
      have h0_eq : botRoofMap2D (euc4ToEuc2Prod q).1 0 = (1 + 8 * archHeight * α) * Real.cos β - 1 := by
        simp [botRoofMap2D, rotAngle2D, torusBaseE0, α, β]
      rw [h0_eq]
      have h1 : (1 + 8 * archHeight * α) * Real.cos β - 1 =
          8 * archHeight * α * Real.cos β - (1 - Real.cos β) := by ring
      rw [h1, abs_div, abs_of_pos (by positivity : 0 < 8 * archHeight), div_le_iff₀ (by positivity)]
      have hcos_le : |Real.cos β| ≤ 1 := Real.abs_cos_le_one β
      have ht1 : |8 * archHeight * α * Real.cos β| ≤ 8 * archHeight * (R_tube / 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hH_pos]
        have hm : 8 * archHeight * |α| ≤ 8 * archHeight * (R_tube / 3) := mul_le_mul_of_nonneg_left hα_abs (by positivity)
        exact (mul_le_of_le_one_right (by positivity) hcos_le).trans hm
      have ht2 : |1 - Real.cos β| ≤ (R_tube / 3) ^ 2 / 2 := by
        have hnn : 0 ≤ 1 - Real.cos β := by linarith only [Real.cos_le_one β]
        rw [abs_of_nonneg hnn]
        have hcos := Real.one_sub_sq_div_two_le_cos (x := β)
        have hβ2 : β ^ 2 ≤ (R_tube / 3) ^ 2 := by rw [← sq_abs]; nlinarith only [hβ_abs, abs_nonneg β]
        linarith only [hcos, hβ2]
      have htri := abs_sub (8 * archHeight * α * Real.cos β) (1 - Real.cos β)
      nlinarith only [htri, ht1, ht2, hH.1, hR0, hR_le]
    have h1_lt : |botRoofMap2D (euc4ToEuc2Prod q).1 1| ≤ R_tube := by
      have h1_eq : botRoofMap2D (euc4ToEuc2Prod q).1 1 = (1 + 8 * archHeight * α) * Real.sin β := by
        simp [botRoofMap2D, rotAngle2D, torusBaseE0, α, β]
      rw [h1_eq, abs_mul]
      have hpos1 : 0 ≤ 1 + 8 * archHeight * α := by
        nlinarith only [(abs_le.mp hα_abs).1, (abs_le.mp hα_abs).2, hH.1, hH.2, hR0, hR_le]
      have hle2 : 1 + 8 * archHeight * α ≤ 2 := by
        nlinarith only [(abs_le.mp hα_abs).1, (abs_le.mp hα_abs).2, hH.1, hH.2, hR0, hR_le]
      rw [abs_of_nonneg hpos1]
      have hsin : |Real.sin β| ≤ R_tube / 3 := Real.abs_sin_le_abs.trans hβ_abs
      nlinarith only [hpos1, hle2, hsin, abs_nonneg (Real.sin β), hR0]
    have hsq_lt : ‖botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)‖ ^ 2 < (2 * R_tube) ^ 2 := by
      have hc0 : (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)) 0 = botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight) := rfl
      have hc1 : (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)) 1 = botRoofMap2D (euc4ToEuc2Prod q).1 1 := rfl
      rw [euc2_norm_sq_expand, hc0, hc1,
        ← sq_abs (botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)),
        ← sq_abs (botRoofMap2D (euc4ToEuc2Prod q).1 1)]
      nlinarith only [h0_lt, h1_lt, hR0, abs_nonneg (botRoofMap2D (euc4ToEuc2Prod q).1 0 / (8 * archHeight)),
        abs_nonneg (botRoofMap2D (euc4ToEuc2Prod q).1 1)]
    have hnorm_lt : ‖botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)‖ < 2 * R_tube := by
      nlinarith only [hsq_lt, norm_nonneg (botRoofLinInvCLM (botRoofMap2D (euc4ToEuc2Prod q).1)), hR0]
    rw [← hbot_eq] at hnorm_lt
    linarith only [hnorm_lt, ha.2.2.2.2.2.2.1]
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨by nlinarith only [ha0, haR, ha.1], by nlinarith only [hb0, hbR, ha.1]⟩⟩,
      ⟨⟨by linarith only [ha.2.2.1], by linarith only [ha.2.2.2.1], by linarith only [ha.2.2.2.2.1]⟩,
        archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width
          (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ F_in4) U_out :=
      (contDiffOn_archMap4D symCs).comp (hFin4_cd.mono (inter_subset_left.trans inter_subset_left))
        fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hz_rad := hz.1.1
    have hr_rng := hrad_range z hz_rad
    have hd1 : DifferentiableAt ℝ (radAff4D (-2) 4) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz_rad)).differentiableAt (by simp)
    have hlift_bij : Function.Bijective (fderiv ℝ liftE (radAff4D (-2) 4 z)) := by
      have hu_ne : (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hr_rng.1])
      have hcd2 := (contDiffOn_ellipToCircle2D a₀ b₀ (1 / 32)).contDiffAt (isOpen_ne.mem_nhds hu_ne)
      have hfst : HasFDerivAt (fun x : Euc4 => torusBaseE0 + ellipToCircle2D a₀ b₀ (1 / 32) (euc4FstCLM x))
          ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM)
          (radAff4D (-2) 4 z) :=
        (HasFDerivAt.comp (g := ellipToCircle2D a₀ b₀ (1 / 32)) (f := euc4FstCLM) (radAff4D (-2) 4 z)
          ((hcd2.differentiableAt (by simp)).hasFDerivAt) euc4FstCLM.hasFDerivAt).const_add torusBaseE0
      have hfd : HasFDerivAt liftE
          (euc2ProdToEuc4CLM.comp (((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32))
            (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) (radAff4D (-2) 4 z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk euc4SndCLM.hasFDerivAt)
      rw [hfd.fderiv]
      have heb_bij := ellipToCircle2D_bijective_fderiv haR hbR hu_ne hz.1.2.1 hz.1.2.2
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) _) (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ (ellipToCircle2D a₀ b₀ (1 / 32)) _) (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := heb_bij.1 (Prod.mk.inj h1).1
      have hs := (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftE (radAff4D (-2) 4 z) :=
      (hliftE_cd.contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
        (norm_ne_zero_iff.mp (show ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≠ 0 by linarith only [hr_rng.1])))).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (archMap4D symCs) (F_in4 z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (archMap4D symCs (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ liftE) ∘ radAff4D (-2) 4) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D (-2) 4 z) hd2) hd1,
      fderiv_comp (radAff4D (-2) 4 z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz_rad.1]) (by linarith only [hz_rad.2]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    dsimp only [F_out] at hEq
    have htor := htor_injW
      (htor_sub_W (archMap4D_sym_bounds (z := F_in4 z₁) (by linarith only [a1.2.2.1]) (by linarith only [a1.2.2.2.1]) a1.2.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds (z := F_in4 z₂) (by linarith only [a2.2.2.1]) (by linarith only [a2.2.2.2.1]) a2.2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨by linarith only [a1.2.2.1], by linarith only [a1.2.2.2.1], a1.2.2.2.2.1⟩
      ⟨by linarith only [a2.2.2.1], by linarith only [a2.2.2.2.1], a2.2.2.2.2.1⟩ htor
    have he_eq : ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 =
        ellipToCircle2D a₀ b₀ (1 / 32) (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1) harch
      simp only [F_in4, liftE, euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact add_left_cancel h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 :=
      ellipToCircle2D_injOn ha0 hb0 haR hbR ⟨a1.1, a1.2.1⟩ ⟨a2.1, a2.2.1⟩ he_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).2 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [F_in4, liftE, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hrad_eq : radAff4D (-2) 4 z₁ = radAff4D (-2) 4 z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (-2 : ℝ)⁻¹ (-(4 : ℝ) / (-2))) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.2.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.2.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_arch.map p := fun p => by
    rw [hb_arch p]; dsimp only [F_out, F_in4, liftE]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (handleToEuc4 p.1) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹ = 2 by norm_num]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4,
      ellipToCircle2D_outer a₀ b₀ (1 / 32) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]),
      smul_smul, show ((1 / 32 : ℝ) / 2) * 2 = 1 / 32 by norm_num]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_ellip.map p := fun p => by
    rw [hb_ellip p]; dsimp only [F_out, F_in4, liftE]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = p.1.1.1
        rw [show (-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, ellipToCircle2D_inner a₀ b₀ (1 / 32) hp1]
    congr 1; apply Prod.ext
    · dsimp only; congr 1; ext i; fin_cases i
      · change a₀ * p.1.1.1 0 = 8 * archHeight * (2 * R_tube * p.1.1.1 0); dsimp [a₀]; ring
      · change b₀ * p.1.1.1 1 = 2 * R_tube * p.1.1.1 1; rfl
    · rfl
  -- Open seam zone `W_seam` preserving `SymTorusInvariant R_tube ∧ v₀ < -1/6 ∧ θ₀ < -1/2 ∧ 2 * R_tube < ‖botRoofLinInvCLM (archRoofY - e₀)‖`!
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
      2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hbn : ContinuousOn (fun w => ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖) torusThickOpenDom :=
      (botRoofLinInvCLM.continuous.comp_continuousOn (continuousOn_archRoofY.sub continuousOn_const)).norm
    have hEq : W_seam = W_tor ∩ {w | SymTorusInvariant R_tube w} ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | 2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖}) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, hS.1, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, _, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hbn.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi)
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hbel_norm : ∀ p : attachingRegion,
      archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1)) ∈ modelPuncturedTorus4D ∧
      ‖botRoofLinInvCLM (archRoofY (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))) - torusBaseE0)‖ =
        2 * R_tube := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hnorm_l : ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 1 / 64 := by
      calc ‖botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 8 * ‖(2 * R_tube) • p.1.1.1‖ := norm_botRoofLinCLM_le _
        _ = 16 * R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1, mul_one]; ring
        _ ≤ 1 / 64 := by linarith only [hR_le]
    have hy_lo : 63 / 64 ≤ ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-botRoofLinCLM ((2 * R_tube) • p.1.1.1))
      rw [sub_neg_eq_add, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hnorm_l]
    have hy_hi : ‖torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1)‖ ≤ 65 / 64 := by
      calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 64 := by rw [norm_torusBaseE0]; linarith only [hnorm_l]
        _ = 65 / 64 := by norm_num
    have htb := archMap4D_sym_bounds (z := euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_hi])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp2)
    refine ⟨htb.1, ?_⟩
    rw [htb.2.2.2.2.2.1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hy_hi]),
      euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, botRoofLinInv_leftInv,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp1, mul_one]
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    refine ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2.le hv, by linarith only [htb.2.2.2.1],
      archMap4D_theta0_lt (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1, ?_⟩, rfl⟩
    rw [htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])]
    exact ha.2.2.2.2.2.2.2 h2
  have hDarch_open_Wseam : D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    refine hDarch_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, h32⟩, rfl⟩
    have hbn : 2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖ := by
      have h := norm_botRoofLinInvCLM_ge (archRoofY w - torusBaseE0)
      linarith only [h, h32, hR_le]
    exact ⟨w, ⟨hW, hS, hv0, hθ0, hbn⟩, rfl⟩
  have hWseam_disj_bellip : Disjoint (S.torusMap j '' W_seam) (Set.range b_ellip.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_ellip p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbel_norm p).1) hpb.symm
    linarith only [hw.2.2.2.2, hwEq ▸ (hbel_norm p).2]
  have hVseam_barch : Set.range b_arch.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨hVamb_tor ⟨_, htb.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rcases hDarch_open hy with ⟨w, ⟨hW, _, _, _, h32⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W htb.1) hwEq
      rw [hw_eq, htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])] at h32
      linarith only [h32, ha.2.2.2.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_arch.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_ellip.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDarch_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bellip hyW ⟨p, hpb⟩
    · rw [hb_ellip p] at hpb
      exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbel_norm p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open⟩ := attachSmoothAnnulus4D D_arch hUout_open hOut_sub hFout_cd hFout_bij
    hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
    (hWseam_disj_bellip.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_barch
    (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bellip.mono_left inter_subset_right)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · exact hDarch_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2 hv⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨hV, _⟩)
    · exact hDarch_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl (Or.inl ⟨_, htb.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨_, hyW⟩)
    · exact hDarch_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW

set_option maxHeartbeats 600000 in
/-- **Step 3.3 (`archCapBotCollar4D`)**: Attaches the bottom Taylor linearization collar
`R_tube • g_bot` onto `D_ellip` via `attachSmoothAnnulus4D`, matching
`S.torusMap j (torusLocalChart4D (R_tube • u, (-1/2 - symCs * v₀, symCs * v₁)))` on its outer
boundary and keeping its entire open interior inside `W_tor` disjoint from
`torusLocalChart4D '' {‖q.1‖ ≤ R_tube ∧ ‖q.2‖ ≤ 1}`! -/
theorem archCapBotCollar4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    {g_bot : Euc2 → Euc2}
    (hg1 : ∀ u : Euc2, ‖u‖ ≤ 1 → g_bot u = R_tube⁻¹ • botRoofMap2D (R_tube • u))
    (hg2 : ∀ u : Euc2, 3 / 2 ≤ ‖u‖ → g_bot u = botRoofLinCLM u)
    (hg_cd : ContDiffOn ℝ ∞ g_bot (Metric.ball (0 : Euc2) 2))
    (hg_bij : ∀ u ∈ Metric.ball (0 : Euc2) 2, Function.Bijective (fderiv ℝ g_bot u))
    (hg_inj : Set.InjOn g_bot (Metric.closedBall (0 : Euc2) 2))
    (hg_mv : ∀ u : Euc2, ‖u‖ ≤ 2 → ‖botRoofLinInvCLM (g_bot u) - u‖ ≤ (1 / 8 : ℝ) * ‖u‖)
    (b_ellip b_bot : FramedDiskBoundary M K)
    (hb_ellip : ∀ p : attachingRegion,
      b_ellip.map p = S.torusMap j (archMap4D symCs (euc2ProdToEuc4 (torusBaseE0 + botRoofLinCLM ((2 * R_tube) • p.1.1.1), p.1.2.1))))
    (hb_bot : ∀ p : attachingRegion,
      b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_ellip : SmoothCap4D b_ellip)
    (hDel_rng_inv : Set.range D_ellip.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing)
    (hDel_rng_M : Set.range D_ellip.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb)
    (hDel_open : D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        2 * R_tube < ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖})) ∪
      (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) :
    ∃ D : SmoothCap4D b_bot,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
          w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪
        (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  -- NOTE: `g_bot` is `C^∞` on `ball 0 2`, AND on `{3/2 ≤ ‖u‖}` equals `botRoofLinCLM u` (which is globally `C^∞`!).
  -- So define `g_ext u := if ‖u‖ < 7/4 then g_bot u else botRoofLinCLM u`, which is `C^∞` on ALL of `Euc2`!
  let g_ext : Euc2 → Euc2 := fun u => if ‖u‖ < 7 / 4 then g_bot u else botRoofLinCLM u
  have hgext_eq_bot : ∀ u : Euc2, ‖u‖ ≤ 2 → g_ext u = g_bot u := fun u hu2 => by
    dsimp only [g_ext]
    split_ifs with hlt
    · rfl
    · exact (hg2 u (by linarith only [not_lt.mp hlt])).symm
  have hgext_cd : ContDiff ℝ ∞ g_ext := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases h1 : ‖u‖ < 7 / 4
    · exact (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith only [h1])))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact if_pos (mem_ball_zero_iff.mp hx))
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      exact botRoofLinCLM.contDiff.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hg2 x (le_of_lt hx)
          · rfl)
  have hgext_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ g_ext u) := fun u => by
    by_cases h1 : ‖u‖ < 7 / 4
    · have hev : g_ext =ᶠ[𝓝 u] g_bot :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1)) fun x hx => by
          dsimp only [g_ext]; exact if_pos (mem_ball_zero_iff.mp hx)
      rw [hev.fderiv_eq]; exact hg_bij u (mem_ball_zero_iff.mpr (by linarith only [h1]))
    · have hgt : 3 / 2 < ‖u‖ := by linarith only [not_lt.mp h1]
      have hev : g_ext =ᶠ[𝓝 u] botRoofLinCLM :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun x hx => by
          dsimp only [g_ext]
          split_ifs with hlt
          · exact hg2 x (le_of_lt hx)
          · rfl
      rw [hev.fderiv_eq, botRoofLinCLM.hasFDerivAt.fderiv]
      exact ⟨fun a b hab => by rw [← botRoofLinInv_leftInv a, ← botRoofLinInv_leftInv b, hab],
        fun y => ⟨botRoofLinInvCLM y, botRoofLinInv_rightInv y⟩⟩
  -- Build annulus map `F_out z = S.torusMap j (archMap4D symCs (torusBaseE0 + R_tube • g_ext (radAff4D (-2) 4 z).1, z.2))`!
  let liftG : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (torusBaseE0 + R_tube • g_ext (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).2)
  let F_in4 : Euc4 → Euc4 := fun z => liftG (radAff4D (-2) 4 z)
  let F_out : Euc4 → M := fun z => S.torusMap j (archMap4D symCs (F_in4 z))
  -- Open neighborhood where `archMap4D symCs` is smooth & has bijective fderiv
  let U_arch_imm : Set Euc4 :=
    archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)} ∩
      archMap4D symCs ⁻¹' (S.torusOpenDom j)
  have hUarch_open : IsOpen U_arch_imm := by
    have hbij_open : IsOpen (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) := by
      rw [isOpen_iff_mem_nhds]; rintro q ⟨hqU, hqbij⟩
      let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (archMap4D symCs) q
      let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
      let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
      have hrL_pos : 0 < rL := by positivity
      have hcont : ContinuousAt (fderiv ℝ (archMap4D symCs)) q :=
        ((contDiffOn_archMap4D symCs).continuousOn_fderiv_of_isOpen isOpen_archOpenDom (by simp)).continuousAt
          (isOpen_archOpenDom.mem_nhds hqU)
      filter_upwards [isOpen_archOpenDom.mem_nhds hqU, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxU hxB
      refine ⟨hxU, ?_⟩
      suffices hinj : Function.Injective (fderiv ℝ (archMap4D symCs) x) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdist : ‖fderiv ℝ (archMap4D symCs) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
      have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
        have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
        have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
        have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
        dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
      have hsub : ‖L v‖ = ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ := by
        simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
      have hup : ‖(fderiv ℝ (archMap4D symCs) x - L) v‖ ≤ ‖fderiv ℝ (archMap4D symCs) x - L‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
      have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have h2 := ((contDiffOn_archMap4D symCs).continuousOn).isOpen_inter_preimage isOpen_archOpenDom (S.isOpen_torusOpenDom j)
    have hEq : U_arch_imm = (archOpenDom ∩ {q : Euc4 | Function.Bijective (fderiv ℝ (archMap4D symCs) q)}) ∩
        (archOpenDom ∩ archMap4D symCs ⁻¹' (S.torusOpenDom j)) := by
      ext q; simp only [U_arch_imm, mem_inter_iff, mem_setOf_eq, mem_preimage]; tauto
    rw [hEq]; exact hbij_open.inter h2
  let U_rad : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4}
  have hUrad_open : IsOpen U_rad :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hrad_cd : ContDiffOn ℝ ∞ (radAff4D (-2) 4) U_rad :=
    (contDiffOn_radAff4D (-2) 4).mono fun z hz => norm_ne_zero_iff.mp (by linarith only [hz.1])
  have hliftG_cd : ContDiff ℝ ∞ liftG :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add ((hgext_cd.comp euc4FstCLM.contDiff).const_smul R_tube)).prodMk euc4SndCLM.contDiff)
  have hFin4_cd : ContDiffOn ℝ ∞ F_in4 U_rad := hliftG_cd.comp_contDiffOn hrad_cd
  let U_out : Set Euc4 := U_rad ∩ F_in4 ⁻¹' U_arch_imm
  have hUout_open : IsOpen U_out := hFin4_cd.continuousOn.isOpen_inter_preimage hUrad_open hUarch_open
  -- Key norm & disjointness bounds on `{1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}`!
  have hBot_norm_le : ∀ {w : Euc2}, ‖w‖ ≤ 2 →
      ‖botRoofLinInvCLM (g_bot w)‖ ≤ 2 ∧
      ‖R_tube • g_bot w‖ ≤ 1 / 64 ∧
      (1 ≤ ‖w‖ → ‖w‖ < 2 → ‖botRoofLinInvCLM (g_bot w)‖ < 2) := fun {w} hw2 => by
    have hmv := hg_mv w hw2
    have hinv_le : ‖botRoofLinInvCLM (g_bot w)‖ ≤ 2 := by
      by_cases h32 : 3 / 2 ≤ ‖w‖
      · rw [hg2 w h32, botRoofLinInv_leftInv]; exact hw2
      · have htri : ‖botRoofLinInvCLM (g_bot w)‖ ≤ ‖botRoofLinInvCLM (g_bot w) - w‖ + ‖w‖ := by
          simpa using norm_add_le (botRoofLinInvCLM (g_bot w) - w) w
        linarith only [htri, hmv, not_le.mp h32]
    have hnorm_g : ‖R_tube • g_bot w‖ ≤ 1 / 64 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
      have h1 : ‖g_bot w‖ ≤ 8 * ‖botRoofLinInvCLM (g_bot w)‖ := by
        have := norm_botRoofLinCLM_le (botRoofLinInvCLM (g_bot w))
        rwa [botRoofLinInv_rightInv] at this
      nlinarith only [h1, hinv_le, hR0, hR_le]
    refine ⟨hinv_le, hnorm_g, fun h1 hlt => ?_⟩
    by_cases h32 : 3 / 2 ≤ ‖w‖
    · rw [hg2 w h32, botRoofLinInv_leftInv]; exact hlt
    · have htri : ‖botRoofLinInvCLM (g_bot w)‖ ≤ ‖botRoofLinInvCLM (g_bot w) - w‖ + ‖w‖ := by
        simpa using norm_add_le (botRoofLinInvCLM (g_bot w) - w) w
      linarith only [htri, hmv, not_le.mp h32]
  have hAnn_props : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 ∧
      63 / 64 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 65 / 64 ∧
      ‖(euc4ToEuc2Prod (F_in4 z)).2‖ ≤ 1 ∧
      ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ≤ 2 * R_tube ∧
      (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
    intro z h1 h2 hv
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    have hw1 : 1 ≤ ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ := by linarith only [hrn, h2]
    have hw2 : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ ≤ 2 := by linarith only [hrn, h1]
    have hbn := hBot_norm_le hw2
    have hfst : (euc4ToEuc2Prod (F_in4 z)).1 = torusBaseE0 + R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      dsimp only [F_in4, liftG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ hw2]
    have hsnd : (euc4ToEuc2Prod (F_in4 z)).2 = (euc4ToEuc2Prod z).2 := by
      dsimp only [F_in4, liftG]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, radAff4D_snd]
    have hsub : (euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0 = R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 := by
      rw [hfst, add_sub_cancel_left]
    have hy_lo : 63 / 64 ≤ ‖(euc4ToEuc2Prod (F_in4 z)).1‖ := by
      have htri := norm_sub_norm_le torusBaseE0 (-(R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1))
      rw [sub_neg_eq_add, ← hfst, norm_torusBaseE0, norm_neg] at htri; linarith only [htri, hbn.2.1]
    have hy_hi : ‖(euc4ToEuc2Prod (F_in4 z)).1‖ ≤ 65 / 64 := by
      rw [hfst]; calc ‖torusBaseE0 + _‖ ≤ ‖torusBaseE0‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 64 := by rw [norm_torusBaseE0]; linarith only [hbn.2.1]
        _ = 65 / 64 := by norm_num
    have hinv_b : ‖botRoofLinInvCLM ((euc4ToEuc2Prod (F_in4 z)).1 - torusBaseE0)‖ ≤ 2 * R_tube := by
      rw [hsub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; nlinarith only [hR0, hbn.1]
    exact ⟨hw1, hw2, hy_lo, hy_hi, by rw [hsnd]; exact hv, hinv_b, hsub⟩
  -- Key disjointness from `torusLocalChart4D '' {‖q.1‖ ≤ R_tube ∧ ‖q.2‖ ≤ 1}` via `hg_inj`!
  have hAvoid_ball : ∀ {z : Euc4} {ρ : ℝ}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ρ ≤ R_tube →
      (ρ < R_tube ∨ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2) →
      archMap4D symCs (F_in4 z) ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ ρ ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
    intro z ρ h1 h2 hv hρle hstrict
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact (h.trans hq1).trans hρle
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_z : archRoofY (archMap4D symCs (F_in4 z)) = (euc4ToEuc2Prod (F_in4 z)).1 :=
      htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])
    have hroof_q : archRoofY (torusLocalChart4D q) = torusBaseE0 + botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
      abel
    have hbot_eq : R_tube • g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      have h := congrArg (fun w => archRoofY w - torusBaseE0) hEq
      rw [hroof_z, hroof_q, add_sub_cancel_left, ha.2.2.2.2.2.2] at h; exact h.symm
    let uq : Euc2 := R_tube⁻¹ • (euc4ToEuc2Prod q).1
    have huq_norm : ‖uq‖ ≤ ρ / R_tube := by
      dsimp only [uq]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hq1 (by positivity)
    have huq_le1 : ‖uq‖ ≤ 1 := huq_norm.trans ((div_le_one hR0).mpr hρle)
    have hg_uq : g_bot uq = R_tube⁻¹ • botRoofMap2D (euc4ToEuc2Prod q).1 := by
      rw [hg1 uq huq_le1]; dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    have hg_eq : g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = g_bot uq := by
      rw [hg_uq]
      exact smul_right_injective Euc2 hR0.ne' (by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]; exact hbot_eq)
    have hu_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1 = uq :=
      hg_inj (mem_closedBall_zero_iff.mpr ha.2.1) (mem_closedBall_zero_iff.mpr (huq_le1.trans (by norm_num))) hg_eq
    have hrn : ‖(euc4ToEuc2Prod (radAff4D (-2) 4 z)).1‖ = -2 * ‖(euc4ToEuc2Prod z).1‖ + 4 :=
      radAff4D_norm (by linarith only [h1]) (by linarith only [h2])
    rw [hu_eq] at hrn
    rcases hstrict with hρlt | hult
    · have huq_lt1 : ‖uq‖ < 1 := huq_norm.trans_lt ((div_lt_one hR0).mpr hρlt)
      linarith only [huq_lt1, hrn, h2]
    · linarith only [huq_le1, hrn, hult]
  have hFin4_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → SymTorusInvariant R_tube (archMap4D symCs (F_in4 z)) := fun {z} h1 h2 hv => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨htb.2.1, fun _ => htb.2.2.1,
      hAvoid_ball h1 h2 hv (by linarith only [hR0]) (Or.inl (by linarith only [hR0])),
      fun h => htb.2.2.2.2.1 ⟨h.2.1, h.2.2⟩,
      fun _ => by linarith only [htb.2.2.2.1], fun h => by linarith only [htb.2.2.2.1, h.2.2]⟩
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨⟨by linarith only [h1], by linarith only [h2]⟩,
      ⟨⟨by linarith only [ha.2.2.1], by linarith only [ha.2.2.2.1], by linarith only [ha.2.2.2.2.1]⟩,
        archMap4D_bijective_fderiv symCs_pos symCs_le symCs_arch_width
          (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1⟩,
      S.torus_subset_dom j htb.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (archMap4D symCs ∘ F_in4) U_out :=
      (contDiffOn_archMap4D symCs).comp (hFin4_cd.mono inter_subset_left) fun _ hz => hz.2.1.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (radAff4D (-2) 4) z :=
      (hrad_cd.contDiffAt (hUrad_open.mem_nhds hz.1)).differentiableAt (by simp)
    have hlift_bij : Function.Bijective (fderiv ℝ liftG (radAff4D (-2) 4 z)) := by
      have hfst : HasFDerivAt (fun x : Euc4 => torusBaseE0 + R_tube • g_ext (euc4FstCLM x))
          ((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM) (radAff4D (-2) 4 z) := by
        have h := (((hgext_cd.differentiable (by simp) _).hasFDerivAt.comp (radAff4D (-2) 4 z) euc4FstCLM.hasFDerivAt).const_smul R_tube).const_add torusBaseE0
        refine h.congr_fderiv ?_; ext v i
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]; rfl
      have hfd : HasFDerivAt liftG
          (euc2ProdToEuc4CLM.comp (((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM))
          (radAff4D (-2) 4 z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ (hfst.prodMk euc4SndCLM.hasFDerivAt)
      rw [hfd.fderiv]
      suffices hinj : Function.Injective (euc2ProdToEuc4CLM.comp
          (((R_tube • fderiv ℝ g_ext (euc4ToEuc2Prod (radAff4D (-2) 4 z)).1).comp euc4FstCLM).prod euc4SndCLM)) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      intro x y hxy
      have h1 := congrArg euc4ToEuc2Prod hxy
      change euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • (fderiv ℝ g_ext _) (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • (fderiv ℝ g_ext _) (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hf := (hgext_bij _).1 (smul_right_injective Euc2 hR0.ne' (Prod.mk.inj h1).1)
      have hs := (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
    have hd2 : DifferentiableAt ℝ liftG (radAff4D (-2) 4 z) := (hliftG_cd.differentiable (by simp)) _
    have hd3 : DifferentiableAt ℝ (archMap4D symCs) (F_in4 z) :=
      ((contDiffOn_archMap4D symCs).contDiffAt (isOpen_archOpenDom.mem_nhds hz.2.1.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (archMap4D symCs (F_in4 z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (archMap4D symCs (F_in4 z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ archMap4D symCs) ∘ liftG) ∘ radAff4D (-2) 4) z)
    rw [fderiv_comp z ((hd4.comp (F_in4 z) hd3).comp (radAff4D (-2) 4 z) hd2) hd1,
      fderiv_comp (radAff4D (-2) 4 z) (hd4.comp (F_in4 z) hd3) hd2,
      fderiv_comp (F_in4 z) hd4 hd3]
    exact (((S.bij_fderiv_torusMap j _ hz.2.2).comp hz.2.1.2).comp hlift_bij).comp
      (radAff4D_bijective_fderiv (by norm_num) (by linarith only [hz.1.1]) (by linarith only [hz.1.2]))
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have a1 := hAnn_props hz₁.1 hz₁.2.1 hz₁.2.2; have a2 := hAnn_props hz₂.1 hz₂.2.1 hz₂.2.2
    dsimp only [F_out] at hEq
    have htor := htor_injW
      (htor_sub_W (archMap4D_sym_bounds (by linarith only [a1.2.2.1]) (by linarith only [a1.2.2.2.1]) a1.2.2.2.2.1).1)
      (htor_sub_W (archMap4D_sym_bounds (by linarith only [a2.2.2.1]) (by linarith only [a2.2.2.2.1]) a2.2.2.2.2.1).1) hEq
    have harch := archMap4D_injOn symCs_pos symCs_le symCs_arch_width
      ⟨by linarith only [a1.2.2.1], by linarith only [a1.2.2.2.1], a1.2.2.2.2.1⟩
      ⟨by linarith only [a2.2.2.1], by linarith only [a2.2.2.2.1], a2.2.2.2.2.1⟩ htor
    have hg_eq : g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = g_bot (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).1 - torusBaseE0) harch
      rw [a1.2.2.2.2.2.2, a2.2.2.2.2.2.2] at h
      exact smul_right_injective Euc2 hR0.ne' h
    have hr1_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).1 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).1 :=
      hg_inj (mem_closedBall_zero_iff.mpr a1.2.1) (mem_closedBall_zero_iff.mpr a2.2.1) hg_eq
    have hr2_eq : (euc4ToEuc2Prod (radAff4D (-2) 4 z₁)).2 = (euc4ToEuc2Prod (radAff4D (-2) 4 z₂)).2 := by
      have h := congrArg (fun q => (euc4ToEuc2Prod q).2) harch
      simpa only [F_in4, liftG, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hrad_eq : radAff4D (-2) 4 z₁ = radAff4D (-2) 4 z₂ := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₁), ← euc2ProdToEuc4_euc4ToEuc2Prod (radAff4D (-2) 4 z₂)]
      exact congrArg euc2ProdToEuc4 (Prod.ext hr1_eq hr2_eq)
    have h := congrArg (radAff4D (-2 : ℝ)⁻¹ (-(4 : ℝ) / (-2))) hrad_eq
    rwa [radAff4D_leftInv (by norm_num) (by linarith only [hz₁.1]) (by linarith only [hz₁.2.1]),
      radAff4D_leftInv (by norm_num) (by linarith only [hz₂.1]) (by linarith only [hz₂.2.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_ellip.map p := fun p => by
    rw [hb_ellip p]; dsimp only [F_out, F_in4, liftG]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (handleToEuc4 p.1) = euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1) := by
      unfold radAff4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hp1]
      congr 1; apply Prod.ext
      · change ((-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹) • p.1.1.1 = (2 : ℝ) • p.1.1.1
        rw [show (-2 * (1 : ℝ) + 4) * (1 : ℝ)⁻¹ = 2 by norm_num]
      · rfl
    have hn2 : ‖(2 : ℝ) • p.1.1.1‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ hn2.le, hg2 _ (by linarith only [hn2]),
      ← map_smul, smul_smul, mul_comm R_tube 2]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_bot.map p := fun p => by
    rw [hb_bot p]; dsimp only [F_out, F_in4, liftG]; congr 1
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radAff4D (-2) 4 (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) = euc2ProdToEuc4 (p.1.1.1, p.1.2.1) := by
      unfold radAff4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one, smul_smul]
      congr 1; apply Prod.ext
      · change ((-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2)) • p.1.1.1 = p.1.1.1
        rw [show (-2 * (3 / 2 : ℝ) + 4) * (3 / 2)⁻¹ * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hgext_eq_bot _ (by linarith only [hp1]), hg1 _ hp1.le,
      smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    exact archMap4D_botRoofMap2D (by
      have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hp1, mul_one] at h; linarith only [h, hR_le])
  -- Compact ball `K_ball := torusLocalChart4D '' {‖q.1‖ ≤ R_tube ∧ ‖q.2‖ ≤ 1}` and open seam zone `W_seam`!
  let K_ball : Set Euc4 := torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
  have hKball_closed : IsClosed K_ball := by
    have hcpt : IsCompact {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} := by
      have hEq : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} =
          euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) R_tube ×ˢ Metric.closedBall (0 : Euc2) 1) := by
        ext q; simp only [mem_setOf_eq, mem_image, mem_prod, mem_closedBall_zero_iff]
        exact ⟨fun hq => ⟨euc4ToEuc2Prod q, hq, euc2ProdToEuc4_euc4ToEuc2Prod q⟩,
          fun ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ => by rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hu, hv⟩⟩
      rw [hEq]
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    exact (hcpt.image contDiff_torusLocalChart4D.continuous).isClosed
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧ (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧
      (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧ w ∉ K_ball}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
        (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)}) ∩ K_ballᶜ := by
      ext w; simp only [W_seam, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, h1, hθ, h2⟩ => ⟨⟨⟨⟨hW, hS⟩, hS.1, h1⟩, hS.1, hθ⟩, h2⟩,
        fun ⟨⟨⟨⟨hW, hS⟩, _, h1⟩, _, hθ⟩, h2⟩ => ⟨hW, hS, h1, hθ, h2⟩⟩
    rw [hEq]
    exact (((hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter
      (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).inter hKball_closed.isOpen_compl
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hKball_botNorm : ∀ w ∈ K_ball, ‖botRoofLinInvCLM (archRoofY w - torusBaseE0)‖ ≤ 2 * R_tube := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hα_abs : |(euc4ToEuc2Prod q).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hq1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod q).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv_q := torusThickInv_leftInverse hθ1 hφ1 hq2
    have hroof_q : archRoofY (torusLocalChart4D q) - torusBaseE0 = botRoofMap2D (euc4ToEuc2Prod q).1 := by
      unfold archRoofY torusLocalChart4D botRoofMap2D; rw [hinv_q.1, hinv_q.2.1]
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero, mul_neg, mul_one, mul_zero,
        add_zero, neg_neg]
      have hpi := Real.two_le_pi
      rw [Real.arcsin_sin (by linarith only [(abs_le.mp hα_abs).1, hR_le, hpi])
        (by linarith only [(abs_le.mp hα_abs).2, hR_le, hpi])]
    rw [hroof_q]
    let uq : Euc2 := R_tube⁻¹ • (euc4ToEuc2Prod q).1
    have huq1 : ‖uq‖ ≤ 1 := by
      dsimp only [uq]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0]
      exact (inv_mul_le_iff₀ hR0).mpr (by linarith only [hq1])
    have heq : botRoofMap2D (euc4ToEuc2Prod q).1 = R_tube • g_bot uq := by
      rw [hg1 uq huq1, smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
      dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul]
    rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    nlinarith only [hR0, (hBot_norm_le (huq1.trans (by norm_num))).1]
  have hDel_open_Wseam : D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    refine hDel_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, h2R⟩, rfl⟩
    exact ⟨w, ⟨hW, hS, hv0, hθ0, fun hwK => by linarith only [h2R, hKball_botNorm w hwK]⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2.le hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2.le hv, by linarith only [htb.2.2.2.1],
      archMap4D_theta0_lt (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1,
      hAvoid_ball h1 h2.le hv le_rfl (Or.inr h2)⟩, rfl⟩
  have hbbot_mem : ∀ p : attachingRegion,
      torusLocalChart4D (euc2ProdToEuc4 (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1])) ∈
        modelPuncturedTorus4D ∧
      torusLocalChart4D (euc2ProdToEuc4 (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1])) ∈
        K_ball := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq1 : ‖R_tube • p.1.1.1‖ ≤ R_tube := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hp1, mul_one]
    have hv_le : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)‖ ≤ 1 := by
      have hv0 : |p.1.2.1 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (0 : Fin 2) : |p.1.2.1 0| ≤ ‖p.1.2.1‖).trans hp2
      have hv1 : |p.1.2.1 1| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1.2.1 (1 : Fin 2) : |p.1.2.1 1| ≤ ‖p.1.2.1‖).trans hp2
      have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand]
        change (-(1 / 2 : ℝ) - symCs * p.1.2.1 0) ^ 2 + (symCs * p.1.2.1 1) ^ 2 ≤ 1
        have ha : |symCs * p.1.2.1 0| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv0, abs_nonneg (p.1.2.1 0)]
        have hb : |symCs * p.1.2.1 1| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos symCs_pos]; nlinarith only [symCs_pos, symCs_le, hv1, abs_nonneg (p.1.2.1 1)]
        nlinarith only [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1] : Euc2)]
    refine ⟨torusLocalChart4D_mem_torus (by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := PiLp.norm_apply_le (R_tube • p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le),
      ⟨_, ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1, by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le⟩, rfl⟩⟩
  have hWseam_disj_bbot : Disjoint (S.torusMap j '' W_seam) (Set.range b_bot.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_bot p] at hpb
    have hwEq := htor_injW hw.1 (htor_sub_W (hbbot_mem p).1) hpb.symm
    exact hw.2.2.2.2 (hwEq ▸ (hbbot_mem p).2)
  have hVseam_bellip : Set.range b_ellip.map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have ha := hAnn_props hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact ⟨hVamb_tor ⟨_, htb.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    rcases hDel_open hy with ⟨w, ⟨hW, _, _, _, h2R⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W htb.1) hwEq
      rw [hw_eq, htb.2.2.2.2.2.1 (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1])] at h2R
      linarith only [h2R, ha.2.2.2.2.2.1]
    · exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have ha := hAnn_props h1 h2 hv
    have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, htb.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_ellip.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_bot.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDel_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_bbot hyW ⟨p, hpb⟩
    · rw [hb_bot p] at hpb
      exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbbot_mem p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open⟩ := attachSmoothAnnulus4D D_ellip hUout_open hOut_sub hFout_cd hFout_bij
    hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
    (hWseam_disj_bbot.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_bellip
    (hVamb_K.mono_left inter_subset_left) (hWseam_disj_bbot.mono_left inter_subset_right)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · exact hDel_rng_inv hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl ⟨_, ⟨htor_sub_W htb.1, hFin4_inv h1 h2 hv⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨hV, _⟩)
    · exact hDel_rng_M hyIn
    · have ha := hAnn_props h1 h2 hv
      have htb := archMap4D_sym_bounds (by linarith only [ha.2.2.1]) (by linarith only [ha.2.2.2.1]) ha.2.2.2.2.1
      exact Or.inl (Or.inl ⟨_, htb.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨_, hyW⟩)
    · exact hDel_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW

end BottomCollarAndEllip

/-! ## Part 2 — Vertical C-Curve Revolution Tube (`archCapVertTube4D`) -/

section VerticalTube

/-- Upper radial bound for `tubeNeck4D`: on `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` the radial factor satisfies
`R_end / 2 ≤ rad ≤ R_end`, and STRICTLY `rad < R_end` on the open annulus `{1/2 < ‖u‖ < 1}`! -/
lemma tubeNeck4D_rad_bounds {R_end L wScale : ℝ} (hR : 0 < R_end)
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (1 / 2 : ℝ) * R_end ≤ ‖(euc4ToEuc2Prod (tubeNeck4D R_end L wScale z)).1‖ ∧
    ‖(euc4ToEuc2Prod (tubeNeck4D R_end L wScale z)).1‖ ≤ R_end ∧
    (1 / 2 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
      ‖(euc4ToEuc2Prod (tubeNeck4D R_end L wScale z)).1‖ < R_end) := by
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set t := 2 * (1 - ‖u‖)
  set rad := R_end + (R_end / 2) * (tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t))
  have hrad_ge : (1 / 2 : ℝ) * R_end ≤ rad := tubeNeck4D_rad_pos hR hw0 hw hr1 hr2 hv
  have hrad_pos : 0 < rad := by linarith only [hrad_ge, hR]
  have hu_pos : 0 < ‖u‖ := by linarith only [hr1]
  have hnorm_eq : ‖(euc4ToEuc2Prod (tubeNeck4D R_end L wScale z)).1‖ = rad := by
    unfold tubeNeck4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖(rad * ‖u‖⁻¹) • u‖ = rad
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hrad_pos, abs_inv, abs_of_pos hu_pos,
      mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hnorm_eq]
  have hv0_abs : |v 0| ≤ 1 := by
    have h := PiLp.norm_apply_le v (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
  have hw8 : wScale ≤ 1 / 8 := hw.trans tubeMaxWidth_le
  have hterm_abs : |wScale * v 0 * Real.sin (tubeAngle t)| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_pos hw0]
    have h1 : wScale * |v 0| ≤ 1 / 8 := by nlinarith only [hw0, hw8, hv0_abs, abs_nonneg (v 0)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans h1
  have hR0_anti : AntitoneOn tubeR0 (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) contDiff_tubeR0.continuous.continuousOn
      (fun s _ => (hasDerivAt_tubeR0 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_tubeR0 s).deriv]
    have hmid : tubeAngle (1 / 2) = Real.pi / 2 := by
      have := tubeAngle_symm (1 / 2); norm_num at this; linarith only [this]
    have hle : tubeAngle s ≤ Real.pi / 2 := by linarith only [tubeAngle_mono hs.2.le, hmid]
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(tubeAngle_bounds s).1, Real.pi_pos], hle⟩
    linarith only [hcos]
  have hmid_le : ∀ s : ℝ, 1 / 4 ≤ s → s ≤ 3 / 4 → tubeR0 s ≤ -(1 / 4 : ℝ) := fun s hs1 hs2 => by
    by_cases h12 : s ≤ 1 / 2
    · have h := hR0_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hs1], h12⟩ hs1
      rwa [tubeR0_eq_neg_of_le_quarter le_rfl] at h
    · rw [← tubeR0_symm s]
      have h := hR0_anti (a := (1 / 4 : ℝ)) (b := 1 - s) ⟨by norm_num, by norm_num⟩
        ⟨by linarith only [hs2], by linarith only [h12]⟩ (by linarith only [hs2])
      rwa [tubeR0_eq_neg_of_le_quarter le_rfl] at h
  have hbr_le : tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t) ≤ 0 := by
    by_cases h1 : t ≤ 1 / 4
    · rw [tubeAngle_eq_zero h1, Real.sin_zero, mul_zero, add_zero, tubeR0_eq_neg_of_le_quarter h1]
      dsimp only [t]; linarith only [hr2]
    · by_cases h2 : 3 / 4 ≤ t
      · rw [tubeAngle_eq_pi h2, Real.sin_pi, mul_zero, add_zero, tubeR0_eq_sub_one_of_ge_three_quarters h2]
        dsimp only [t]; linarith only [hr1]
      · have hm := hmid_le t (le_of_not_ge h1) (le_of_not_ge h2)
        linarith only [hm, (abs_le.mp hterm_abs).2]
  have hbr_lt : 1 / 2 < ‖u‖ → ‖u‖ < 1 → tubeR0 t + wScale * v 0 * Real.sin (tubeAngle t) < 0 := fun hlt1 hlt2 => by
    by_cases h1 : t ≤ 1 / 4
    · rw [tubeAngle_eq_zero h1, Real.sin_zero, mul_zero, add_zero, tubeR0_eq_neg_of_le_quarter h1]
      dsimp only [t]; linarith only [hlt2]
    · by_cases h2 : 3 / 4 ≤ t
      · rw [tubeAngle_eq_pi h2, Real.sin_pi, mul_zero, add_zero, tubeR0_eq_sub_one_of_ge_three_quarters h2]
        dsimp only [t]; linarith only [hlt1]
      · have hm := hmid_le t (le_of_not_ge h1) (le_of_not_ge h2)
        linarith only [hm, (abs_le.mp hterm_abs).2]
  refine ⟨hrad_ge, ?_, fun hlt1 hlt2 => ?_⟩
  · dsimp only [rad]; nlinarith only [hR, hbr_le]
  · dsimp only [rad]; nlinarith only [hR, hbr_lt hlt1 hlt2]

set_option maxHeartbeats 600000 in
/-- **Step 3.4 (`archCapVertTube4D`)**: Reparametrizes `D_bot` by `DiscAuto2D.orthEps hε` and
attaches the vertical C-curve revolution tube `tubeNeck4D R_tube (1/2) (2 * tubeHeight * symCs)`
via `attachSmoothAnnulus4D`, raising the cap boundary from `v₀ = -1/2` up to `v₀ = 0` (`b_tube`)
strictly inside `R_tube / 2 ≤ ‖(α, β)‖ ≤ R_tube`! -/
theorem archCapVertTube4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_B : SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : Disjoint (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {R_tube : ℝ} (hR0 : 0 < R_tube) (hR_le : R_tube ≤ 1 / 1024)
    (b_bot b_tube : FramedDiskBoundary M K)
    (hb_bot : ∀ p : attachingRegion,
      b_bot.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • p.1.1.1, WithLp.toLp 2 ![-(1 / 2 : ℝ) - symCs * p.1.2.1 0, symCs * p.1.2.1 1]))))
    (hb_tube : ∀ p : attachingRegion,
      b_tube.map p = S.torusMap j (torusLocalChart4D (euc2ProdToEuc4
        (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (D_bot : SmoothCap4D b_bot)
    (hDbot_rng_inv : Set.range D_bot.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing)
    (hDbot_rng_M : Set.range D_bot.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb)
    (hDbot_open : D_bot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪
      (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) :
    ∃ D : SmoothCap4D b_tube,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing ∧
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
          (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨
            w ∈ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧
              ‖(euc4ToEuc2Prod q).2‖ < 1})})) ∪
        (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  let D_in := D_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)
  have hDin_rng_inv : Set.range D_in.disc.framing ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w})) ∪ Set.range C_B.disc.framing := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_range_eq]; exact hDbot_rng_inv
  have hDin_rng_M : Set.range D_in.disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_B.disc.framing ∪ V_amb := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_range_eq]; exact hDbot_rng_M
  have hDin_open : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' (W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
        (torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ) ∧
        w ∉ torusLocalChart4D '' {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ ≤ R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}})) ∪
      (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    dsimp only [D_in]; rw [SmoothCap4D.reparamDiscAuto_open_eq]; exact hDbot_open
  let wS : ℝ := 2 * tubeHeight * symCs
  have hwS_pos : 0 < wS := mul_pos (mul_pos (by norm_num) tubeHeight_pos) symCs_pos
  have hwS_le : wS ≤ tubeMaxWidth := symCs_tube_width
  have hcoeff_eq : ((1 / 2 : ℝ) / tubeHeight) * wS = symCs := by
    dsimp only [wS]; field_simp [tubeHeight_pos.ne']
  -- Inner orthogonal 4D map `orthFlip4D z = (orthEps2D ε z.1, flipV0_2D z.2)`!
  let orthFlip4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (orthEps2D ε (euc4ToEuc2Prod z).1, flipV0_2D (euc4ToEuc2Prod z).2)
  let orthFlipInv4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (orthEps2DInv ε (euc4ToEuc2Prod z).1, flipV0_2D (euc4ToEuc2Prod z).2)
  have horth_cd : ContDiff ℝ ∞ orthFlip4D :=
    euc2ProdToEuc4CLM.contDiff.comp (((contDiff_orthEps2D ε).comp euc4FstCLM.contDiff).prodMk (contDiff_flipV0_2D.comp euc4SndCLM.contDiff))
  have horthInv_cd : ContDiff ℝ ∞ orthFlipInv4D :=
    euc2ProdToEuc4CLM.contDiff.comp (((contDiff_orthEps2DInv ε).comp euc4FstCLM.contDiff).prodMk (contDiff_flipV0_2D.comp euc4SndCLM.contDiff))
  have horth_leftInv : ∀ z : Euc4, orthFlipInv4D (orthFlip4D z) = z := fun z => by
    unfold orthFlipInv4D orthFlip4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, orthEps2D_leftInv hε, flipV0_2D_invol, euc2ProdToEuc4_euc4ToEuc2Prod]
  have horth_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ orthFlip4D z) := fun z => by
    have hfd : (fderiv ℝ orthFlipInv4D (orthFlip4D z)).comp (fderiv ℝ orthFlip4D z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (horthInv_cd.differentiable (by simp) _) (horth_cd.differentiable (by simp) _),
        show orthFlipInv4D ∘ orthFlip4D = id from funext horth_leftInv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ orthFlip4D z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Tube composition `F_tube z := flipV0_4D (tubeNeck4D R_tube (1/2) wS (orthFlip4D (radShiftHalf4D z)))`
  let F_tube : Euc4 → Euc4 := fun z => flipV0_4D (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z)))
  let F_out : Euc4 → M := fun z => S.torusMap j (torusLocalChart4D (F_tube z))
  -- Bounds on `F_tube z` for `1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1`!
  have hTube_bounds : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 / 2 ≤ ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ∧
      ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2‖ ≤ 1 ∧
      R_tube / 2 ≤ ‖(euc4ToEuc2Prod (F_tube z)).1‖ ∧
      ‖(euc4ToEuc2Prod (F_tube z)).1‖ ≤ R_tube ∧
      (1 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖(euc4ToEuc2Prod (F_tube z)).1‖ < R_tube) ∧
      -(1 / 2 : ℝ) - symCs ≤ (euc4ToEuc2Prod (F_tube z)).2 0 ∧
      (euc4ToEuc2Prod (F_tube z)).2 0 ≤ symCs ∧
      |(euc4ToEuc2Prod (F_tube z)).2 1| ≤ symCs ∧
      ‖(euc4ToEuc2Prod (F_tube z)).2‖ ≤ 1 ∧
      (‖(euc4ToEuc2Prod z).1‖ = 1 → (euc4ToEuc2Prod (F_tube z)).2 0 ≤ -(1 / 2 : ℝ) + symCs) := by
    intro z h1 h2 hv
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [h1]
    have hof1 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ = ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by
      dsimp only [orthFlip4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_orthEps2D hε, radShiftHalf4D_norm hgt]
    have hof2 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2‖ ≤ 1 := by
      dsimp only [orthFlip4D, radShiftHalf4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_flipV0_2D]; exact hv
    have hrb := tubeNeck4D_rad_bounds (L := 1 / 2) hR0 hwS_pos hwS_le (by linarith only [hof1, h1])
      (by linarith only [hof1, h2]) hof2
    have hft1 : (euc4ToEuc2Prod (F_tube z)).1 = (euc4ToEuc2Prod (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z)))).1 := by
      dsimp only [F_tube, flipV0_4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv0_abs : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
    have hv1_abs : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2); rw [Real.norm_eq_abs] at h; exact h.trans hv
    set t := 2 * (1 - ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith only [hof1, h2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hof1, h1]
    have hS0 := tubeS0_bounds ht0 ht1
    have hth_pos : 0 < tubeHeight := tubeHeight_pos
    have hS0_sc : 0 ≤ ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ∧ ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ≤ 1 / 2 := by
      constructor
      · exact mul_nonneg (by positivity) hS0.1
      · calc ((1 / 2 : ℝ) / tubeHeight) * tubeS0 t ≤ ((1 / 2 : ℝ) / tubeHeight) * tubeHeight :=
              mul_le_mul_of_nonneg_left hS0.2 (by positivity)
          _ = 1 / 2 := by field_simp [hth_pos.ne']
    have hv0_of : (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 0 = -((euc4ToEuc2Prod z).2 0) := by
      dsimp only [orthFlip4D, radShiftHalf4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [flipV0_2D]
    have hv1_of : (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 1 = (euc4ToEuc2Prod z).2 1 := by
      dsimp only [orthFlip4D, radShiftHalf4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [flipV0_2D]
    have hft_v0 : (euc4ToEuc2Prod (F_tube z)).2 0 =
        -(((1 / 2 : ℝ) / tubeHeight) * tubeS0 t + symCs * (-((euc4ToEuc2Prod z).2 0)) * Real.cos (tubeAngle t)) := by
      dsimp only [F_tube, flipV0_4D, tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      change -(((1 / 2 : ℝ) / tubeHeight) * (tubeS0 t + wS * (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 0 * Real.cos (tubeAngle t))) = _
      rw [hv0_of, mul_add, ← mul_assoc, ← mul_assoc, hcoeff_eq]
    have hft_v1 : (euc4ToEuc2Prod (F_tube z)).2 1 = symCs * (euc4ToEuc2Prod z).2 1 := by
      dsimp only [F_tube, flipV0_4D, tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      change ((1 / 2 : ℝ) / tubeHeight) * wS * (euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).2 1 = _
      rw [hv1_of, hcoeff_eq]
    have hcos_abs : |symCs * (-((euc4ToEuc2Prod z).2 0)) * Real.cos (tubeAngle t)| ≤ symCs := by
      have hcs_pos : 0 < symCs := symCs_pos
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hcs_pos]
      have h1' : symCs * |(euc4ToEuc2Prod z).2 0| ≤ symCs := mul_le_of_le_one_right hcs_pos.le hv0_abs
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans h1'
    have hv0_lo : -(1 / 2 : ℝ) - symCs ≤ (euc4ToEuc2Prod (F_tube z)).2 0 := by
      rw [hft_v0]; linarith only [hS0_sc.2, (abs_le.mp hcos_abs).2]
    have hv0_hi : (euc4ToEuc2Prod (F_tube z)).2 0 ≤ symCs := by
      rw [hft_v0]; linarith only [hS0_sc.1, (abs_le.mp hcos_abs).1]
    have hv1_le : |(euc4ToEuc2Prod (F_tube z)).2 1| ≤ symCs := by
      rw [hft_v1, abs_mul, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hv1_abs
    have hv_norm : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ≤ 1 := by
      have hsq : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_expand, ← sq_abs ((euc4ToEuc2Prod (F_tube z)).2 1)]
        nlinarith only [hv0_lo, hv0_hi, hv1_le, symCs_pos, symCs_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).2 1)]
      nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod (F_tube z)).2]
    have hbot_v0 : ‖(euc4ToEuc2Prod z).1‖ = 1 → (euc4ToEuc2Prod (F_tube z)).2 0 ≤ -(1 / 2 : ℝ) + symCs := fun heq1 => by
      have ht_eq1 : t = 1 := by dsimp [t]; rw [hof1, heq1]; norm_num
      rw [hft_v0, ht_eq1, show tubeS0 1 = tubeHeight from rfl,
        show ((1 / 2 : ℝ) / tubeHeight) * tubeHeight = 1 / 2 by field_simp [tubeHeight_pos.ne']]
      rw [← ht_eq1]; linarith only [(abs_le.mp hcos_abs).1]
    refine ⟨by linarith only [hof1, h1], by linarith only [hof1, h2], hof2,
      by rw [hft1]; linarith only [hrb.1], by rw [hft1]; exact hrb.2.1,
      fun ha hb => by rw [hft1]; exact hrb.2.2 (by linarith only [hof1, ha]) (by linarith only [hof1, hb]),
      hv0_lo, hv0_hi, hv1_le, hv_norm, hbot_v0⟩
  have hFtube_inv : ∀ {z : Euc4}, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      torusLocalChart4D (F_tube z) ∈ modelPuncturedTorus4D ∧
      SymTorusInvariant R_tube (torusLocalChart4D (F_tube z)) := fun {z} h1 h2 hv => by
    have hb := hTube_bounds h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_tube z)).1 0| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      exact h.trans hb.2.2.2.2.1
    have hq1 : |(euc4ToEuc2Prod (F_tube z)).1 1| ≤ R_tube := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      exact h.trans hb.2.2.2.2.1
    have htor : torusLocalChart4D (F_tube z) ∈ modelPuncturedTorus4D :=
      torusLocalChart4D_mem_torus (by linarith only [hq0, hR_le]) hb.2.2.2.2.2.2.2.2.2.1
    have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hb.2.2.2.2.2.2.2.2.2.1
    have hinv_v : torusThickInvV (torusLocalChart4D (F_tube z)) = (euc4ToEuc2Prod (F_tube z)).2 := hinv.2.2
    have hinv_φ : torusThickInvPhi (torusLocalChart4D (F_tube z)) = rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0 := hinv.2.1
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor,
      fun _ => by rw [hinv_v]; linarith only [hb.2.2.2.2.2.2.2.2.1, symCs_le],
      ?_,
      fun _ => by rw [hinv_v]; linarith only [hb.2.2.2.2.2.2.1, symCs_le],
      fun h => by
        have hφ0 : (torusThickInvPhi (torusLocalChart4D (F_tube z))) 0 = Real.cos ((euc4ToEuc2Prod (F_tube z)).1 1) := by
          rw [hinv_φ]; simp [rotAngle2D, torusBaseE0]
        have hcos : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod (F_tube z)).1 1) := by
          have hsq : ((euc4ToEuc2Prod (F_tube z)).1 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hq1, hR_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).1 1)]
          linarith only [hsq, Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_tube z)).1 1)]
        linarith only [h.2.1, hφ0, hcos],
      fun h => by have h0 := h.2.2; rw [hinv_v] at h0; linarith only [h0, hb.2.2.2.2.2.2.2.1, symCs_le]⟩
    rintro ⟨q, ⟨hqu, hqv⟩, hEq⟩
    have hqa0 : |(euc4ToEuc2Prod q).1 0| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le]
    have hqa1 : |(euc4ToEuc2Prod q).1 1| ≤ 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hqu, hR_le]
    have hq_eq : q = F_tube z := torusLocalChart4D_injOn ⟨hqa0, hqa1, by linarith only [hqv]⟩
      ⟨by linarith only [hq0, hR_le], by linarith only [hq1, hR_le], by linarith only [hb.2.2.2.2.2.2.2.2.2.1]⟩ hEq
    rw [hq_eq] at hqu; linarith only [hqu, hb.2.2.2.1, hR0]
  -- Open domain `U_out` where `F_out` is `C^∞` with bijective fderiv!
  let U_tube_imm : Set Euc4 :=
    {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} ∩
      {q : Euc4 | Function.Bijective (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) q)}
  have hUtube_open : IsOpen U_tube_imm := by
    rw [isOpen_iff_mem_nhds]; rintro q ⟨hqnz, hqbij⟩
    let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) q
    let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hqbij).toContinuousLinearEquiv
    let rL : ℝ := (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1)⁻¹
    have hrL_pos : 0 < rL := by positivity
    have hopen0 : IsOpen {x : Euc4 | (euc4ToEuc2Prod x).1 ≠ 0} := isOpen_ne.preimage euc4FstCLM.continuous
    have hcont : ContinuousAt (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS)) q :=
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).continuousOn_fderiv_of_isOpen hopen0 (by simp)).continuousAt
        (hopen0.mem_nhds hqnz)
    filter_upwards [hopen0.mem_nhds hqnz, hcont.preimage_mem_nhds (Metric.ball_mem_nhds L hrL_pos)] with x hxnz hxB
    refine ⟨hxnz, ?_⟩
    suffices hinj : Function.Injective (fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro v hv
    have hdist : ‖fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L‖ < rL := by simpa [Metric.mem_ball, dist_eq_norm] using hxB
    have hlv : rL * ‖v‖ ≤ ‖L v‖ := by
      have h1 : ‖v‖ = ‖eL.symm (L v)‖ := by change ‖v‖ = ‖eL.symm (eL v)‖; rw [eL.symm_apply_apply]
      have h2 : ‖eL.symm (L v)‖ ≤ ‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L v‖ := (eL.symm : Euc4 →L[ℝ] Euc4).le_opNorm (L v)
      have h3 : ‖v‖ ≤ (‖(eL.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L v‖ := by nlinarith only [h1, h2, norm_nonneg (L v)]
      dsimp only [rL]; rw [inv_mul_le_iff₀ (by positivity)]; linarith only [h3]
    have hsub : ‖L v‖ = ‖(fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L) v‖ := by
      simp only [ContinuousLinearMap.sub_apply, hv, zero_sub, norm_neg]
    have hup : ‖(fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L) v‖ ≤ ‖fderiv ℝ (tubeNeck4D R_tube (1 / 2) wS) x - L‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ v
    have hv0 : ‖v‖ = 0 := by nlinarith only [hlv, hsub, hup, hdist, norm_nonneg v]
    exact norm_eq_zero.mp hv0
  let U_chart : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2} ∩
      torusLocalChart4D ⁻¹' (S.torusOpenDom j)
  have hUchart_open : IsOpen U_chart :=
    ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))).inter
      ((S.isOpen_torusOpenDom j).preimage contDiff_torusLocalChart4D.continuous)
  let U_half : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖}
  have hUhalf_open : IsOpen U_half := isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hof_rad_cd : ContDiffOn ℝ ∞ (fun z => orthFlip4D (radShiftHalf4D z)) U_half :=
    horth_cd.comp_contDiffOn contDiffOn_radShiftHalf4D
  let U_mid : Set Euc4 := U_half ∩ (fun z => orthFlip4D (radShiftHalf4D z)) ⁻¹' U_tube_imm
  have hUmid_open : IsOpen U_mid := hof_rad_cd.continuousOn.isOpen_inter_preimage hUhalf_open hUtube_open
  have hFtube_cd : ContDiffOn ℝ ∞ F_tube U_mid :=
    contDiff_flipV0_4D.comp_contDiffOn
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).comp (hof_rad_cd.mono inter_subset_left) fun _ hz => hz.2.1)
  let U_out : Set Euc4 := U_mid ∩ F_tube ⁻¹' U_chart
  have hUout_open : IsOpen U_out := hFtube_cd.continuousOn.isOpen_inter_preimage hUmid_open hUchart_open
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z ⟨h1, h2, hv⟩ => by
    have hb := hTube_bounds h1 h2 hv
    have hi := hFtube_inv h1 h2 hv
    have hq0 : |(euc4ToEuc2Prod (F_tube z)).1 0| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hb.2.2.2.2.1, hR_le]
    have hq1 : |(euc4ToEuc2Prod (F_tube z)).1 1| < 1 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [h, hb.2.2.2.2.1, hR_le]
    exact ⟨⟨show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ by linarith only [h1], norm_ne_zero_iff.mp (show ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D z))).1‖ ≠ 0 by linarith only [hb.1]),
        tubeNeck4D_bijective_fderiv hR0 (by norm_num) hwS_pos hwS_le hb.1 hb.2.1 hb.2.2.1⟩,
      ⟨hq0, hq1, by linarith only [hb.2.2.2.2.2.2.2.2.2.1]⟩, S.torus_subset_dom j hi.1⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (S.contMDiffOn_torusMap j).comp (contDiff_torusLocalChart4D.comp_contDiffOn (hFtube_cd.mono inter_subset_left)).contMDiffOn
      fun _ hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt (hUhalf_open.mem_nhds hz.1.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ orthFlip4D (radShiftHalf4D z) := (horth_cd.differentiable (by simp)) _
    have hd3 : DifferentiableAt ℝ (tubeNeck4D R_tube (1 / 2) wS) (orthFlip4D (radShiftHalf4D z)) :=
      ((tubeNeck4D_contDiffOn R_tube (1 / 2) wS).contDiffAt
        ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.2.1)).differentiableAt (by simp)
    have hd4 : DifferentiableAt ℝ flipV0_4D (tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z))) :=
      (contDiff_flipV0_4D.differentiable (by simp)) _
    have hd5 : DifferentiableAt ℝ torusLocalChart4D (F_tube z) := (contDiff_torusLocalChart4D.differentiable (by simp)) _
    have hd6 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusLocalChart4D (F_tube z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusLocalChart4D (F_tube z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘
      flipV0_4D) ∘ tubeNeck4D R_tube (1 / 2) wS) ∘ orthFlip4D) ∘ radShiftHalf4D) z)
    let p1 := radShiftHalf4D z
    let p2 := orthFlip4D p1
    let p3 := tubeNeck4D R_tube (1 / 2) wS p2
    have h456 : DifferentiableAt ℝ (((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) p3 :=
      (hd6.comp (F_tube z) hd5).comp p3 hd4
    have h3456 : DifferentiableAt ℝ ((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) ∘
        tubeNeck4D R_tube (1 / 2) wS) p2 := h456.comp p2 hd3
    have h23456 : DifferentiableAt ℝ (((((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusLocalChart4D) ∘ flipV0_4D) ∘
        tubeNeck4D R_tube (1 / 2) wS) ∘ orthFlip4D) p1 := h3456.comp p1 hd2
    rw [fderiv_comp z h23456 hd1, fderiv_comp p1 h3456 hd2, fderiv_comp p2 h456 hd3,
      fderiv_comp p3 (hd6.comp (F_tube z) hd5) hd4, fderiv_comp (F_tube z) hd6 hd5]
    exact (((((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusLocalChart4D_bijective_fderiv hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (flipV0_4D_bijective_fderiv _)).comp hz.1.2.2).comp (horth_bij _)).comp
      (radShiftHalf4D_bijective_fderiv hz.1.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have b1 := hTube_bounds hz₁.1 hz₁.2.1 hz₁.2.2; have b2 := hTube_bounds hz₂.1 hz₂.2.1 hz₂.2.2
    have i1 := hFtube_inv hz₁.1 hz₁.2.1 hz₁.2.2; have i2 := hFtube_inv hz₂.1 hz₂.2.1 hz₂.2.2
    have htor := htor_injW (htor_sub_W i1.1) (htor_sub_W i2.1) hEq
    have hft_eq : F_tube z₁ = F_tube z₂ := torusLocalChart4D_injOn
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₁)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b1.2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₁)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b1.2.2.2.2.1, hR_le],
       by linarith only [b1.2.2.2.2.2.2.2.2.2.1]⟩
      ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₂)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b2.2.2.2.2.1, hR_le],
       by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z₂)).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, b2.2.2.2.2.1, hR_le],
       by linarith only [b2.2.2.2.2.2.2.2.2.2.1]⟩ htor
    have htn_eq : tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z₁)) =
        tubeNeck4D R_tube (1 / 2) wS (orthFlip4D (radShiftHalf4D z₂)) := by
      have h := congrArg flipV0_4D hft_eq; simpa [F_tube, flipV0_4D_invol] using h
    have hof_eq := tubeNeck4D_injOn hR0 (by norm_num) hwS_pos hwS_le
      ⟨b1.1, b1.2.1, b1.2.2.1⟩ ⟨b2.1, b2.2.1, b2.2.2.1⟩ htn_eq
    have hrad_eq : radShiftHalf4D z₁ = radShiftHalf4D z₂ := by
      have h := congrArg orthFlipInv4D hof_eq; rwa [horth_leftInv, horth_leftInv] at h
    have h := congrArg radShiftHalfInv4D hrad_eq
    rwa [radShiftHalf4D_leftInv (by linarith only [hz₁.1]), radShiftHalf4D_leftInv (by linarith only [hz₂.1])] at h
  have hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = (b_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)).map p := fun p => by
    change S.torusMap j (torusLocalChart4D (F_tube (handleToEuc4 p.1))) = b_bot.map ((DiscAuto2D.orthEps hε).attachingCoord p)
    rw [hb_bot]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : orthFlip4D (radShiftHalf4D (handleToEuc4 p.1)) =
        euc2ProdToEuc4 ((1 / 2 : ℝ) • orthEps2D ε p.1.1.1, flipV0_2D p.1.2.1) := by
      unfold orthFlip4D radShiftHalf4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [hp1, show 1 - (2 * (1 : ℝ))⁻¹ = 1 / 2 by norm_num]
      congr 1; apply Prod.ext
      · change orthEps2DCLM ε ((1 / 2 : ℝ) • p.1.1.1) = _; rw [map_smul]; rfl
      · rfl
    have hn12 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D (handleToEuc4 p.1)))).1‖ = 1 / 2 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        norm_orthEps2D hε, hp1, mul_one]
    dsimp only [F_tube]; rw [tubeNeck4D_inner_seam R_tube (1 / 2) wS hn12, hrad, euc4ToEuc2Prod_euc2ProdToEuc4]
    unfold flipV0_4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    congr 1; apply Prod.ext
    · dsimp only
      change R_tube • (2 : ℝ) • (1 / 2 : ℝ) • orthEps2D ε p.1.1.1 = R_tube • orthEps2D ε p.1.1.1
      rw [smul_smul, smul_smul]; congr 1; ring
    · dsimp only; ext i; fin_cases i
      · change -(1 / 2 - (1 / 2 / tubeHeight) * wS * (-(p.1.2.1 0))) = -(1 / 2 : ℝ) - symCs * p.1.2.1 0
        rw [hcoeff_eq]; ring
      · change (1 / 2 / tubeHeight) * wS * p.1.2.1 1 = symCs * p.1.2.1 1
        rw [hcoeff_eq]
  have hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc2), (p.1.2 : Euc2))) = b_tube.map p := fun p => by
    rw [hb_tube p]; dsimp only [F_out]; congr 2
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : orthFlip4D (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))) =
        euc2ProdToEuc4 (orthEps2D ε p.1.1.1, flipV0_2D p.1.2.1) := by
      unfold orthFlip4D radShiftHalf4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one,
        smul_smul, show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
    have hn1 : ‖(euc4ToEuc2Prod (orthFlip4D (radShiftHalf4D (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1))))).1‖ = 1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_orthEps2D hε, hp1]
    dsimp only [F_tube]; rw [tubeNeck4D_outer_seam R_tube (1 / 2) wS hn1, hrad, euc4ToEuc2Prod_euc2ProdToEuc4, hcoeff_eq]
    unfold flipV0_4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1; apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> simp [flipV0_2D]
  -- Open interior invariant `W_seam`: `SymTorusInvariant R_tube ∧ ((v₀ < -1/6 ∧ θ₀ < -1/2) ∨ w ∈ U_tube_open)`!
  let U_box : Set Euc4 :=
    {q : Euc4 | |(euc4ToEuc2Prod q).1 0| < 1 ∧ |(euc4ToEuc2Prod q).1 1| < 1 ∧ ‖(euc4ToEuc2Prod q).2‖ < 2}
  have hUbox_open : IsOpen U_box :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).abs continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  let B_tube : Set Euc4 :=
    {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R_tube ∧ ‖(euc4ToEuc2Prod q).2‖ < 1}
  have hBtube_open : IsOpen B_tube :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hBtube_sub : B_tube ⊆ U_box := fun q hq =>
    ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq.1, hR_le],
     by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq.1, hR_le],
     by linarith only [hq.2]⟩
  let U_tube_open : Set Euc4 := torusLocalChart4D '' B_tube
  have hUtube_open' : IsOpen U_tube_open :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUbox_open contDiff_torusLocalChart4D.contMDiff.contMDiffOn
      (fun q hq => torusLocalChart4D_bijective_fderiv hq.1 hq.2.1 hq.2.2) hBtube_open hBtube_sub
  let W_seam : Set Euc4 :=
    W_tor ∩ {w : Euc4 | SymTorusInvariant R_tube w ∧
      (((torusThickInvV w) 0 < -(1 / 6 : ℝ) ∧ (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)) ∨ w ∈ U_tube_open)}
  have hWseam_open : IsOpen W_seam := by
    have hv0 : ContinuousOn (fun w => (torusThickInvV w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have hEq : W_seam = (W_tor ∩ {w | SymTorusInvariant R_tube w}) ∩
        (((torusThickOpenDom ∩ {w | (torusThickInvV w) 0 < -(1 / 6 : ℝ)}) ∩
          (torusThickOpenDom ∩ {w | (torusThickInvTheta w) 0 < -(1 / 2 : ℝ)})) ∪ U_tube_open) := by
      ext w; simp only [W_seam, mem_inter_iff, mem_union, mem_setOf_eq]
      exact ⟨fun ⟨hW, hS, hor⟩ => ⟨⟨hW, hS⟩, hor.imp (fun ⟨h1, h2⟩ => ⟨⟨hS.1, h1⟩, ⟨hS.1, h2⟩⟩) id⟩,
        fun ⟨⟨hW, hS⟩, hor⟩ => ⟨hW, hS, hor.imp (fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩) id⟩⟩
    rw [hEq]
    exact (hWtor_open.inter (isOpen_symTorusInvariant R_tube)).inter
      (((hv0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio).inter
        (hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)).union hUtube_open')
  let V_seam : Set M := V_amb ∩ (S.torusMap j '' W_seam)
  have hVseam_open : IsOpen V_seam :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWseam_open (inter_subset_left.trans hW_sub_dom))
  have hDin_open_Wseam : D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.torusMap j '' W_seam) ∪ (C_B.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    refine hDin_open.trans (Set.union_subset_union_left _ ?_)
    rintro _ ⟨w, ⟨hW, hS, hv0, hθ0, _⟩, rfl⟩
    exact ⟨w, ⟨hW, hS, Or.inl ⟨hv0, hθ0⟩⟩, rfl⟩
  have hOut_open_Wseam : F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ S.torusMap j '' W_seam := by
    rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hb := hTube_bounds h1 h2.le hv
    have hi := hFtube_inv h1 h2.le hv
    refine ⟨_, ⟨htor_sub_W hi.1, hi.2, ?_⟩, rfl⟩
    by_cases hgt1 : 1 < ‖(euc4ToEuc2Prod z).1‖
    · have hv_lt1 : ‖(euc4ToEuc2Prod (F_tube z)).2‖ < 1 := by
        have hsq : ‖(euc4ToEuc2Prod (F_tube z)).2‖ ^ 2 < 1 := by
          rw [euc2_norm_sq_expand, ← sq_abs ((euc4ToEuc2Prod (F_tube z)).2 1)]
          nlinarith only [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
            symCs_pos, symCs_le, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).2 1)]
        nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod (F_tube z)).2]
      exact Or.inr ⟨F_tube z, ⟨hb.2.2.2.2.2.1 hgt1 h2, hv_lt1⟩, rfl⟩
    · have heq1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm (not_lt.mp hgt1) h1
      have hθ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
        nlinarith only [hsq, norm_nonneg torusAntiE0]
      have hφ1 : ‖rotAngle2D ((euc4ToEuc2Prod (F_tube z)).1 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hinv := torusThickInv_leftInverse hθ1 hφ1 hb.2.2.2.2.2.2.2.2.2.1
      have hv0_lt : (torusThickInvV (torusLocalChart4D (F_tube z))) 0 < -(1 / 6 : ℝ) := by
        change (torusThickInvV (torusThickMap _ _ _)) 0 < _
        rw [hinv.2.2]; linarith only [hb.2.2.2.2.2.2.2.2.2.2 heq1, symCs_le]
      have hθ0_lt : (torusThickInvTheta (torusLocalChart4D (F_tube z))) 0 < -(1 / 2 : ℝ) := by
        change (torusThickInvTheta (torusThickMap _ _ _)) 0 < _
        rw [hinv.1]
        simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
        have hα0 : |(euc4ToEuc2Prod (F_tube z)).1 0| ≤ R_tube := by
          have h := PiLp.norm_apply_le (euc4ToEuc2Prod (F_tube z)).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h
          exact h.trans hb.2.2.2.2.1
        have hcos := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod (F_tube z)).1 0)
        have hα2 : ((euc4ToEuc2Prod (F_tube z)).1 0) ^ 2 ≤ R_tube ^ 2 := by
          rw [← sq_abs]; nlinarith only [hα0, abs_nonneg ((euc4ToEuc2Prod (F_tube z)).1 0)]
        nlinarith only [hcos, hα2, hR0, hR_le]
      exact Or.inl ⟨hv0_lt, hθ0_lt⟩
  have hbtube_mem : ∀ p : attachingRegion,
      let q_p : Euc4 := euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1)
      torusLocalChart4D q_p ∈ modelPuncturedTorus4D ∧
      ‖(euc4ToEuc2Prod q_p).1‖ = R_tube ∧
      ‖(euc4ToEuc2Prod q_p).2‖ ≤ symCs ∧
      -(1 / 6 : ℝ) ≤ (torusThickInvV (torusLocalChart4D q_p)) 0 := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq1 : ‖R_tube • orthEps2D ε p.1.1.1‖ = R_tube := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, norm_orthEps2D hε, hp1, mul_one]
    have hv_le : ‖symCs • p.1.2.1‖ ≤ symCs := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos symCs_pos]; exact mul_le_of_le_one_right symCs_pos.le hp2
    have hv0_ge : -(1 / 6 : ℝ) ≤ (symCs • p.1.2.1) 0 := by
      have h := PiLp.norm_apply_le (symCs • p.1.2.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h
      linarith only [(abs_le.mp (h.trans hv_le)).1, symCs_le]
    have hθ1 : ‖rotAngle2D ((R_tube • orthEps2D ε p.1.1.1) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0]
    have hφ1 : ‖rotAngle2D ((R_tube • orthEps2D ε p.1.1.1) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := torusThickInv_leftInverse hθ1 hφ1 (by linarith only [hv_le, symCs_le])
    refine ⟨torusLocalChart4D_mem_torus (by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := PiLp.norm_apply_le (R_tube • orthEps2D ε p.1.1.1) (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le, symCs_le]),
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_le,
      by unfold torusLocalChart4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hinv.2.2]; exact hv0_ge⟩
  have hWseam_disj_btube : Disjoint (S.torusMap j '' W_seam) (Set.range b_tube.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hpb⟩
    rw [hb_tube p] at hpb
    have hbp := hbtube_mem p
    have hwEq := htor_injW hw.1 (htor_sub_W hbp.1) hpb.symm
    rcases hw.2.2 with ⟨hv0, _⟩ | ⟨q, ⟨hq1, hq2⟩, hEq⟩
    · rw [hwEq] at hv0; linarith only [hv0, hbp.2.2.2]
    · have hq_eq : q = euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1) :=
        torusLocalChart4D_injOn
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod q).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hq1, hR_le],
           by linarith only [hq2]⟩
          ⟨by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))).1 (0 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hbp.2.1, hR_le],
           by have h := PiLp.norm_apply_le (euc4ToEuc2Prod (euc2ProdToEuc4 (R_tube • orthEps2D ε p.1.1.1, symCs • p.1.2.1))).1 (1 : Fin 2); rw [Real.norm_eq_abs] at h; linarith only [h, hbp.2.1, hR_le],
           by linarith only [hbp.2.2.1, symCs_le]⟩ (hEq.trans hwEq)
      rw [hq_eq] at hq1; linarith only [hq1, hbp.2.1]
  have hVseam_bin : Set.range (b_bot.reparamDiscAuto (DiscAuto2D.orthEps hε)).map ⊆ V_seam := by
    rintro _ ⟨p, rfl⟩
    rw [← hAgree_in p]
    have hhp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    have hhp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
      unfold handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
    have hi := hFtube_inv hhp1.ge (hhp1.le.trans (by norm_num)) hhp2
    exact ⟨hVamb_tor ⟨_, hi.1, rfl⟩, hOut_open_Wseam ⟨handleToEuc4 p.1, ⟨hhp1.ge, by linarith only [hhp1], hhp2⟩, rfl⟩⟩
  have hDisj_in_out : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]; rintro y hy ⟨z, ⟨h1, h2, hv⟩, rfl⟩
    have hb := hTube_bounds h1 h2 hv
    have hi := hFtube_inv h1 h2 hv
    rcases hDin_open hy with ⟨w, ⟨hW, _, _, _, hnotB⟩, hwEq⟩ | hCB
    · have hw_eq := htor_injW hW (htor_sub_W hi.1) hwEq
      rw [hw_eq] at hnotB
      exact hnotB ⟨F_tube z, ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩, rfl⟩
    · exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hi.1, rfl⟩))
  have hOut_disj_K : Disjoint (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨h1, h2, hv⟩, rfl⟩ hyK
    have hi := hFtube_inv h1 h2 hv
    exact Set.disjoint_left.mp S.toThickened.disjoint_K (by
      rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hi.1, rfl⟩)) hyK
  have hIn_disj_bout : Disjoint (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_tube.map) := by
    rw [Set.disjoint_left]; rintro y hy ⟨p, hpb⟩
    rcases hDin_open_Wseam hy with hyW | hCB
    · exact Set.disjoint_left.mp hWseam_disj_btube hyW ⟨p, hpb⟩
    · rw [hb_tube p] at hpb
      exact Set.disjoint_left.mp hCB_disj hCB (by
        rw [← hpb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, (hbtube_mem p).1, rfl⟩))
  obtain ⟨D, hD_rng, hD_open⟩ := attachSmoothAnnulus4D D_in hUout_open hOut_sub hFout_cd hFout_bij
    hFout_inj hAgree_in hAgree_out hDisj_in_out hOut_disj_K hIn_disj_bout
    (hWseam_disj_btube.mono_left hOut_open_Wseam) V_seam hVseam_open hVseam_bin
    (hVamb_K.mono_left inter_subset_left) (hWseam_disj_btube.mono_left inter_subset_right)
  refine ⟨D, ?_, ?_, ?_⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩⟩)
    · exact hDin_rng_inv hyIn
    · have hi := hFtube_inv h1 h2 hv
      exact Or.inl ⟨_, ⟨htor_sub_W hi.1, hi.2⟩, rfl⟩
    · exact Or.inl ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · refine hD_rng.trans ?_
    rintro y ((hyIn | ⟨z, ⟨h1, h2, hv⟩, rfl⟩) | ⟨hV, _⟩)
    · exact hDin_rng_M hyIn
    · have hi := hFtube_inv h1 h2 hv
      exact Or.inl (Or.inl ⟨_, hi.1, rfl⟩)
    · exact Or.inr hV
  · refine hD_open.trans ?_
    rintro y ((hyIn | hyOut) | ⟨_, hyW⟩)
    · exact hDin_open_Wseam hyIn
    · exact Or.inl (hOut_open_Wseam hyOut)
    · exact Or.inl hyW

end VerticalTube

end Poincare4DModern.Core
