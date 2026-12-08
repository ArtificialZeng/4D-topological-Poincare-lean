import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02A_PolarBoxAndPush4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 02B: Constant-`(r₁, r₂)` Polar Pushout & Narrow-Shell Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02B_PolarPushAndBridge4D`)

Zero-edit model & manifold polar pushout plus self-contained narrow-shell Step-C reduction directly
on frozen `Cdx24_35` / `Cdx24_37` / `Cdx24_40` (zero dependency on `Sub24_*` or `Sub24Prot_*`):
1. `sub24Neck_exists_polar_pushout`: closed-form continuous constant-`(r₁, r₂)` polar-angle dilation
   supported in `sub24NeckPolarBox ρ_big θ_big`, fixing `(‖fst‖, ‖snd‖)` and `cliffRhoSq`, clearing
   `sub24NeckPolarBox ρ_mid θ_mid` for all inputs with `η_θ ≤ sub24NeckThetaNorm`.
2. `sub24Neck_chart_polarPush_clear_mid`: chart-lifted polar pushout on `parabLens2D` clearing
   `C_l '' sub24NeckPolarBox ρ_mid θ_mid` while preserving `K_cur`, `W_l.coreᶜ`, boundary, and `U_shell`.
3. `sub24NeckNarrowShellUnion`, `sub24Neck_stepC_narrowShell_of_residual_repair`, and
   `sub24Neck_exact_sep_of_narrowShell_stepC`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ClosedFormPolarPush

private def sub24NeckClamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_sub24NeckClamp01 : Continuous sub24NeckClamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma sub24NeckClamp01_bounds (x : ℝ) : 0 ≤ sub24NeckClamp01 x ∧ sub24NeckClamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma sub24NeckClamp01_of_le_zero {x : ℝ} (hx : x ≤ 0) : sub24NeckClamp01 x = 0 := by
  unfold sub24NeckClamp01; rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]

private lemma sub24NeckClamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : sub24NeckClamp01 x = 1 := by
  unfold sub24NeckClamp01; rw [min_eq_left hx, max_eq_right zero_le_one]

/-- **Closed-Form Constant-`(r₁, r₂)` Polar Pushout Map (`sub24Neck_exists_polar_pushout`)**:
Continuous self-map of `Euc4` supported inside `sub24NeckPolarBox ρ_big θ_big`, preserving
`(‖euc4FstCLM z‖, ‖euc4SndCLM z‖)`, `cliffRhoSq`, `sub24NeckNarrowModelShell`, and `{θNorm > 0}`,
equal to `id` outside `sub24NeckPolarBox ρ_big θ_big`, and clearing `sub24NeckPolarBox ρ_mid θ_mid`
for every input with `η_θ ≤ sub24NeckThetaNorm z`! -/
theorem sub24Neck_exists_polar_pushout
    {ρ_mid ρ_big η_θ θ_mid θ_big : ℝ}
    (hρ0 : 0 < ρ_mid) (hρmb : ρ_mid < ρ_big) (hρ_le : ρ_big ≤ (1 / 4 : ℝ) ^ 2)
    (hη0 : 0 < η_θ) (hηm : η_θ < θ_mid) (hmb : θ_mid < θ_big) (hb_lt : θ_big < Real.pi / 4) :
    ∃ Φ : Euc4 → Euc4,
      Continuous Φ ∧
      (∀ z, z ∉ sub24NeckPolarBox ρ_big θ_big → Φ z = z) ∧
      (∀ z ∈ sub24NeckPolarBox ρ_big θ_big, Φ z ∈ sub24NeckPolarBox ρ_big θ_big) ∧
      (∀ z, ‖euc4FstCLM (Φ z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (Φ z)‖ = ‖euc4SndCLM z‖) ∧
      (∀ z, cliffRhoSq (Φ z) = cliffRhoSq z) ∧
      (∀ z ∈ sub24NeckPolarBox ρ_big θ_big, 0 < sub24NeckThetaNorm z → 0 < sub24NeckThetaNorm (Φ z)) ∧
      (∀ z ∈ sub24NeckPolarBox ρ_big θ_big, η_θ ≤ sub24NeckThetaNorm z →
        Φ z ∉ sub24NeckPolarBox ρ_mid θ_mid) := by
  set θ_tgt := (θ_mid + θ_big) / 2
  have hθtgt_gt : θ_mid < θ_tgt := by dsimp only [θ_tgt]; linarith
  have hθtgt_lt : θ_tgt < θ_big := by dsimp only [θ_tgt]; linarith
  let g_dil : ℝ → ℝ := fun t =>
    let u := max η_θ (min θ_big t)
    (θ_tgt + (θ_big - θ_tgt) * ((u - η_θ) / (θ_big - η_θ))) / u
  have hg_cont : Continuous g_dil := by
    have hu : Continuous (fun t : ℝ => max η_θ (min θ_big t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (continuous_const.add (continuous_const.mul ((hu.sub continuous_const).div_const _))).div
      hu (fun t => (lt_of_lt_of_le hη0 (le_max_left _ _)).ne')
  have hg_ge1 : ∀ t, 1 ≤ g_dil t := fun t => by
    set u := max η_θ (min θ_big t)
    have hu_ge : η_θ ≤ u := le_max_left _ _
    have hu_le : u ≤ θ_big := max_le (hηm.trans hmb).le (min_le_left _ _)
    have hu_pos : 0 < u := hη0.trans_le hu_ge
    change 1 ≤ (θ_tgt + (θ_big - θ_tgt) * ((u - η_θ) / (θ_big - η_θ))) / u
    rw [one_le_div hu_pos]
    have hden : 0 < θ_big - η_θ := by linarith
    have hdiff : θ_tgt + (θ_big - θ_tgt) * ((u - η_θ) / (θ_big - η_θ)) - u =
        (θ_tgt - η_θ) * ((θ_big - u) / (θ_big - η_θ)) := by field_simp [hden.ne']; ring
    have hnn : 0 ≤ (θ_tgt - η_θ) * ((θ_big - u) / (θ_big - η_θ)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) hden.le)
    linarith
  have hg_eq1_of_ge : ∀ {t}, θ_big ≤ t → g_dil t = 1 := fun {t} ht => by
    have hu : max η_θ (min θ_big t) = θ_big := by
      rw [min_eq_left ht, max_eq_right (hηm.trans hmb).le]
    dsimp only [g_dil]; rw [hu]
    have hden : θ_big - η_θ ≠ 0 := by linarith
    have hb0 : θ_big ≠ 0 := by linarith
    rw [div_self hden, mul_one, add_sub_cancel, div_self hb0]
  have hg_mul_le : ∀ {t}, 0 ≤ t → t ≤ θ_big → g_dil t * t ≤ θ_big := fun {t} ht0 htb => by
    by_cases htη : t ≤ η_θ
    · have hu : max η_θ (min θ_big t) = η_θ := by
        rw [min_eq_right (htη.trans (hηm.trans hmb).le), max_eq_left htη]
      dsimp only [g_dil]; rw [hu, sub_self, zero_div, mul_zero, add_zero]
      have : θ_tgt / η_θ * t ≤ θ_tgt := by rw [div_mul_eq_mul_div, div_le_iff₀ hη0]; nlinarith
      linarith
    · push Not at htη
      have hu : max η_θ (min θ_big t) = t := by rw [min_eq_right htb, max_eq_right htη.le]
      dsimp only [g_dil]; rw [hu, div_mul_cancel₀ _ (hη0.trans htη).ne']
      have hfrac : (t - η_θ) / (θ_big - η_θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
  have hg_mul_ge_tgt : ∀ {t}, η_θ ≤ t → t ≤ θ_big → θ_tgt ≤ g_dil t * t := fun {t} htη htb => by
    have hu : max η_θ (min θ_big t) = t := by rw [min_eq_right htb, max_eq_right htη]
    dsimp only [g_dil]; rw [hu, div_mul_cancel₀ _ (hη0.trans_le htη).ne']
    have hfrac : 0 ≤ (t - η_θ) / (θ_big - η_θ) := div_nonneg (by linarith) (by linarith)
    nlinarith
  let χ_r : Euc4 → ℝ := fun z => sub24NeckClamp01 ((ρ_big - cliffRhoSq z) / (ρ_big - ρ_mid))
  let μ : Euc4 → ℝ := fun z => 1 + χ_r z * (g_dil (sub24NeckThetaNorm z) - 1)
  have hμ_ge1 : ∀ z, 1 ≤ μ z := fun z => by
    have hχ0 : 0 ≤ χ_r z := (sub24NeckClamp01_bounds ((ρ_big - cliffRhoSq z) / (ρ_big - ρ_mid))).1
    have hg0 : 0 ≤ g_dil (sub24NeckThetaNorm z) - 1 := sub_nonneg.mpr (hg_ge1 (sub24NeckThetaNorm z))
    dsimp only [μ]; linarith [mul_nonneg hχ0 hg0]
  have hμ_eq1_rho : ∀ {z}, ρ_big ≤ cliffRhoSq z → μ z = 1 := fun {z} h => by
    have : χ_r z = 0 := sub24NeckClamp01_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [μ, this]
  have hμ_eq1_th : ∀ {z}, θ_big ≤ sub24NeckThetaNorm z → μ z = 1 := fun {z} h => by
    simp [μ, hg_eq1_of_ge h]
  have hμ_mul_le : ∀ {z}, sub24NeckThetaNorm z ≤ θ_big → μ z * sub24NeckThetaNorm z ≤ θ_big := fun {z} h => by
    have hχ := sub24NeckClamp01_bounds ((ρ_big - cliffRhoSq z) / (ρ_big - ρ_mid))
    have ht0 := sub24NeckThetaNorm_nonneg z
    have hgm := hg_mul_le ht0 h
    have h1 : μ z * sub24NeckThetaNorm z =
        (1 - χ_r z) * sub24NeckThetaNorm z + χ_r z * (g_dil (sub24NeckThetaNorm z) * sub24NeckThetaNorm z) := by
      dsimp only [μ]; ring
    rw [h1]; nlinarith
  let Φ_in : Euc4 → Euc4 := fun z =>
    let r1 := ‖euc4FstCLM z‖
    let r2 := ‖euc4SndCLM z‖
    let m := μ z
    WithLp.toLp 2 ![r1 * Real.cos (m * sub24NeckTheta1 z), r1 * Real.sin (m * sub24NeckTheta1 z),
      r2 * Real.cos (m * sub24NeckTheta2 z), r2 * Real.sin (m * sub24NeckTheta2 z)]
  have hΦin_eq_self : ∀ {z}, z ∈ sub24NeckPosQuad → μ z = 1 → Φ_in z = z := fun {z} hzQ hμ1 => by
    have hsq1 : ‖euc4FstCLM z‖ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hsq2 : ‖euc4SndCLM z‖ = Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hfac1 : Real.sqrt (1 + (z 1 / z 0) ^ 2) = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) / z 0 := by
      calc Real.sqrt (1 + (z 1 / z 0) ^ 2)
          = Real.sqrt ((z 0 ^ 2 + z 1 ^ 2) / z 0 ^ 2) := by congr 1; field_simp [hzQ.1.ne']
        _ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) / Real.sqrt (z 0 ^ 2) := Real.sqrt_div (by positivity) _
        _ = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) / z 0 := by rw [Real.sqrt_sq hzQ.1.le]
    have hfac2 : Real.sqrt (1 + (z 3 / z 2) ^ 2) = Real.sqrt (z 2 ^ 2 + z 3 ^ 2) / z 2 := by
      calc Real.sqrt (1 + (z 3 / z 2) ^ 2)
          = Real.sqrt ((z 2 ^ 2 + z 3 ^ 2) / z 2 ^ 2) := by congr 1; field_simp [hzQ.2.ne']
        _ = Real.sqrt (z 2 ^ 2 + z 3 ^ 2) / Real.sqrt (z 2 ^ 2) := Real.sqrt_div (by positivity) _
        _ = Real.sqrt (z 2 ^ 2 + z 3 ^ 2) / z 2 := by rw [Real.sqrt_sq hzQ.2.le]
    have hr1_pos : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := Real.sqrt_pos.mpr (by positivity [hzQ.1])
    have hr2_pos : 0 < Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := Real.sqrt_pos.mpr (by positivity [hzQ.2])
    ext i; fin_cases i
    · change ‖euc4FstCLM z‖ * Real.cos (μ z * sub24NeckTheta1 z) = z 0
      rw [hμ1, one_mul, sub24NeckTheta1, Real.cos_arctan, hsq1, hfac1]
      field_simp [hzQ.1.ne', hr1_pos.ne']
    · change ‖euc4FstCLM z‖ * Real.sin (μ z * sub24NeckTheta1 z) = z 1
      rw [hμ1, one_mul, sub24NeckTheta1, Real.sin_arctan, hsq1, hfac1]
      field_simp [hzQ.1.ne', hr1_pos.ne']
    · change ‖euc4SndCLM z‖ * Real.cos (μ z * sub24NeckTheta2 z) = z 2
      rw [hμ1, one_mul, sub24NeckTheta2, Real.cos_arctan, hsq2, hfac2]
      field_simp [hzQ.2.ne', hr2_pos.ne']
    · change ‖euc4SndCLM z‖ * Real.sin (μ z * sub24NeckTheta2 z) = z 3
      rw [hμ1, one_mul, sub24NeckTheta2, Real.sin_arctan, hsq2, hfac2]
      field_simp [hzQ.2.ne', hr2_pos.ne']
  let B := sub24NeckPolarBox ρ_big θ_big
  have hB_cpt : IsCompact B := isCompact_sub24NeckPolarBox (hρ0.trans hρmb).le hρ_le hb_lt
  let Φ : Euc4 → Euc4 := fun z => if z ∈ B then Φ_in z else z
  have hΦin_cont : ContinuousOn Φ_in sub24NeckPosQuad := by
    have hμ_cont : ContinuousOn μ sub24NeckPosQuad :=
      continuousOn_const.add
        ((continuous_sub24NeckClamp01.comp ((continuous_const.sub continuous_cliffRhoSq).div_const _)).continuousOn.mul
          ((hg_cont.continuousOn.comp continuousOn_sub24NeckThetaNorm (Set.mapsTo_univ _ _)).sub continuousOn_const))
    have ht1 := hμ_cont.mul continuousOn_sub24NeckTheta1
    have ht2 := hμ_cont.mul continuousOn_sub24NeckTheta2
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact euc4FstCLM.continuous.norm.continuousOn.mul (Real.continuous_cos.comp_continuousOn ht1)
    · exact euc4FstCLM.continuous.norm.continuousOn.mul (Real.continuous_sin.comp_continuousOn ht1)
    · exact euc4SndCLM.continuous.norm.continuousOn.mul (Real.continuous_cos.comp_continuousOn ht2)
    · exact euc4SndCLM.continuous.norm.continuousOn.mul (Real.continuous_sin.comp_continuousOn ht2)
  have hΦ_cont : Continuous Φ := by
    have hopen_sub : sub24NeckPolarBoxOpen ρ_big θ_big ⊆ B :=
      fun w hw => ⟨hw.1, hw.2.1.le, hw.2.2.le⟩
    have hfront : ∀ z ∈ frontier B, Φ_in z = z := fun z hz => by
      have hzB : z ∈ B := hB_cpt.isClosed.closure_subset hz.1
      have hnotOpen : z ∉ sub24NeckPolarBoxOpen ρ_big θ_big := fun hO =>
        hz.2 (interior_maximal hopen_sub (isOpen_sub24NeckPolarBoxOpen ρ_big θ_big) hO)
      by_cases hρeq : cliffRhoSq z = ρ_big
      · exact hΦin_eq_self hzB.1 (hμ_eq1_rho hρeq.ge)
      · have hθeq : sub24NeckThetaNorm z = θ_big := le_antisymm hzB.2.2 (by
          by_contra hlt; push Not at hlt
          exact hnotOpen ⟨hzB.1, lt_of_le_of_ne hzB.2.1 hρeq, hlt⟩)
        exact hΦin_eq_self hzB.1 (hμ_eq1_th hθeq.ge)
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzB : z ∈ B
    · by_cases hzInt : z ∈ interior B
      · have hev : Φ =ᶠ[𝓝 z] Φ_in := Filter.eventually_of_mem (isOpen_interior.mem_nhds hzInt)
          fun w hw => by simp [Φ, interior_subset hw]
        exact (hΦin_cont.continuousAt (isOpen_sub24NeckPosQuad.mem_nhds hzB.1)).congr hev.symm
      · have hzFr : z ∈ frontier B := ⟨subset_closure hzB, hzInt⟩
        have hΦz : Φ z = z := by simp [Φ, hzB, hfront z hzFr]
        rw [ContinuousAt, hΦz, Metric.tendsto_nhds_nhds]
        intro ε hε
        have hc1 := Metric.continuousAt_iff.mp
          (hΦin_cont.continuousAt (isOpen_sub24NeckPosQuad.mem_nhds hzB.1)) ε hε
        rw [hfront z hzFr] at hc1
        obtain ⟨δ, hδ0, hδ⟩ := hc1
        refine ⟨min δ ε, lt_min hδ0 hε, fun w hw => ?_⟩
        by_cases hwB : w ∈ B
        · simp only [Φ, hwB, ite_true]; exact hδ (hw.trans_le (min_le_left _ _))
        · simp only [Φ, hwB, ite_false]; exact hw.trans_le (min_le_right _ _)
    · have hev : Φ =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hB_cpt.isClosed.isOpen_compl.mem_nhds hzB)
        fun w hw => by change w ∉ B at hw; simp only [Φ, hw, ite_false]; rfl
      exact continuousAt_id.congr hev.symm
  have hΦ_norms : ∀ z, ‖euc4FstCLM (Φ z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (Φ z)‖ = ‖euc4SndCLM z‖ := by
    intro z; dsimp only [Φ]; split_ifs
    · constructor
      · have hsq : ‖euc4FstCLM (Φ_in z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Φ_in, euc4FstCLM, euc4ToEuc2Prod, mkEuc2, ContinuousLinearMap.coe_mk',
            LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have := Real.cos_sq_add_sin_sq (μ z * sub24NeckTheta1 z)
          nlinarith
        nlinarith [norm_nonneg (euc4FstCLM (Φ_in z)), norm_nonneg (euc4FstCLM z)]
      · have hsq : ‖euc4SndCLM (Φ_in z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Φ_in, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, ContinuousLinearMap.coe_mk',
            LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
            Matrix.head_cons, Matrix.cons_val_fin_one]
          have := Real.cos_sq_add_sin_sq (μ z * sub24NeckTheta2 z)
          nlinarith
        nlinarith [norm_nonneg (euc4SndCLM (Φ_in z)), norm_nonneg (euc4SndCLM z)]
    · exact ⟨rfl, rfl⟩
  have hΦ_rho : ∀ z, cliffRhoSq (Φ z) = cliffRhoSq z := fun z => by
    unfold cliffRhoSq; rw [(hΦ_norms z).1, (hΦ_norms z).2]
  have hΦ_in_polar : ∀ z ∈ B, Φ z ∈ sub24NeckPosQuad ∧
      sub24NeckThetaNorm (Φ z) = μ z * sub24NeckThetaNorm z := by
    intro z hzB
    have hΦeq : Φ z = Φ_in z := by simp [Φ, hzB]
    have hμ0 : 0 < μ z := by linarith [hμ_ge1 z]
    have hbd := cliffRhoSq_lt_bounds (Real.sqrt_nonneg ρ_big)
      ((Real.sqrt_le_sqrt hρ_le).trans_eq (Real.sqrt_sq (by norm_num)))
      (by rw [Real.sq_sqrt (hρ0.trans hρmb).le]; exact hzB.2.1)
    have hsq_le : Real.sqrt ρ_big ≤ 1 / 4 := (Real.sqrt_le_sqrt hρ_le).trans_eq (Real.sqrt_sq (by norm_num))
    have hr1 : 0 < ‖euc4FstCLM z‖ := by linarith [hbd.1]
    have hr2 : 0 < ‖euc4SndCLM z‖ := by linarith [hbd.2.2.1]
    have hmt1 : |μ z * sub24NeckTheta1 z| < Real.pi / 4 := by
      rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left (abs_sub24NeckTheta1_le_norm z) hμ0.le).trans_lt
        ((hμ_mul_le hzB.2.2).trans_lt hb_lt)
    have hmt2 : |μ z * sub24NeckTheta2 z| < Real.pi / 4 := by
      rw [abs_mul, abs_of_pos hμ0]
      exact (mul_le_mul_of_nonneg_left (abs_sub24NeckTheta2_le_norm z) hμ0.le).trans_lt
        ((hμ_mul_le hzB.2.2).trans_lt hb_lt)
    have hc1 : 0 < Real.cos (μ z * sub24NeckTheta1 z) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hmt1).1, Real.pi_pos],
        by linarith [(abs_lt.mp hmt1).2, Real.pi_pos]⟩
    have hc2 : 0 < Real.cos (μ z * sub24NeckTheta2 z) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hmt2).1, Real.pi_pos],
        by linarith [(abs_lt.mp hmt2).2, Real.pi_pos]⟩
    have ht1_eq : sub24NeckTheta1 (Φ_in z) = μ z * sub24NeckTheta1 z := by
      unfold sub24NeckTheta1
      change Real.arctan ((‖euc4FstCLM z‖ * Real.sin (μ z * sub24NeckTheta1 z)) /
        (‖euc4FstCLM z‖ * Real.cos (μ z * sub24NeckTheta1 z))) = _
      rw [mul_div_mul_left _ _ hr1.ne', ← Real.tan_eq_sin_div_cos]
      exact Real.arctan_tan (by linarith [(abs_lt.mp hmt1).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hmt1).2, Real.pi_pos])
    have ht2_eq : sub24NeckTheta2 (Φ_in z) = μ z * sub24NeckTheta2 z := by
      unfold sub24NeckTheta2
      change Real.arctan ((‖euc4SndCLM z‖ * Real.sin (μ z * sub24NeckTheta2 z)) /
        (‖euc4SndCLM z‖ * Real.cos (μ z * sub24NeckTheta2 z))) = _
      rw [mul_div_mul_left _ _ hr2.ne', ← Real.tan_eq_sin_div_cos]
      exact Real.arctan_tan (by linarith [(abs_lt.mp hmt2).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hmt2).2, Real.pi_pos])
    rw [hΦeq]
    refine ⟨⟨mul_pos hr1 hc1, mul_pos hr2 hc2⟩, ?_⟩
    unfold sub24NeckThetaNorm; rw [ht1_eq, ht2_eq]
    have hsq : (μ z * sub24NeckTheta1 z) ^ 2 + (μ z * sub24NeckTheta2 z) ^ 2 =
        μ z ^ 2 * (sub24NeckTheta1 z ^ 2 + sub24NeckTheta2 z ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ0.le]
  refine ⟨Φ, hΦ_cont, fun z hz => by change z ∉ B at hz; simp only [Φ, hz, ite_false], ?_, hΦ_norms, hΦ_rho, ?_, ?_⟩
  · intro z hzB
    obtain ⟨hQ, htn⟩ := hΦ_in_polar z hzB
    exact ⟨hQ, (hΦ_rho z).symm ▸ hzB.2.1, htn ▸ hμ_mul_le hzB.2.2⟩
  · intro z hzB htpos
    rw [(hΦ_in_polar z hzB).2]
    exact mul_pos (by linarith [hμ_ge1 z]) htpos
  · intro z hzB hηz hmem
    have hρ_le_mid : cliffRhoSq z ≤ ρ_mid := by rw [← hΦ_rho z]; exact hmem.2.1
    have hχ1 : χ_r z = 1 :=
      sub24NeckClamp01_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
    have hμ_eq : μ z = g_dil (sub24NeckThetaNorm z) := by simp [μ, hχ1]
    have htn := (hΦ_in_polar z hzB).2
    rw [hμ_eq] at htn
    have hge := hg_mul_ge_tgt hηz hzB.2.2
    linarith [hmem.2.2]

end ClosedFormPolarPush

section ChartPolarPushAndNarrowShell

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global locally finite union of the narrow closed parallel-torus shells across all corners. -/
def sub24NeckNarrowShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell

lemma sub24Neck_narrowShellUnion_sub_shell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    sub24NeckNarrowShellUnion Qv ⊆ s24cParTorusShellUnion Qv := by
  rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨l, z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, hz.1, rfl⟩

lemma sub24Neck_narrowShellUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLF : LocallyFinite fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall) :
    IsClosed (sub24NeckNarrowShellUnion Qv) := by
  have hball (m : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ sub24NeckNarrowModelShell) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24NeckNarrowModelShell_sub_ball2 hz))
  refine (hLF.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨z, hball m hz, rfl⟩
  · exact (isCompact_sub24NeckNarrowModelShell.image_of_continuousOn
      ((Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
        |>.mono fun _ hz => hball m hz)).isClosed

lemma sub24Neck_lifted_parTorus_subset_narrowShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) ⊆ sub24NeckNarrowShellUnion Qv := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq]
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
    sub24Neck_parTorus_subset_narrowModelShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩

/-- Unconditional `Cdx24FullTorProtected` for `sub24NeckNarrowShellUnion Qv`. -/
theorem sub24Neck_fullTorProtected_narrowShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    Cdx24FullTorProtected S1 (sub24NeckNarrowShellUnion Qv) := by
  intro l sgn α ρ hα0 hα hρ0 hρ y hy
  exact Or.inl (Or.inl (Or.inr
    (sub24Neck_lifted_parTorus_subset_narrowShellUnion Qv hLift l sgn hα0 hα hρ0 hρ hy)))

/-- Narrow-shell residual equivalence directly on frozen `Cdx24_35` / `Cdx24_40`. -/
theorem sub24Neck_narrowShell_bodyClear_iff_residual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_extra X : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hX : Disjoint X (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv))) :
    Disjoint X (s24cStage1Obs Qv hLift S1 (sub24NeckNarrowShellUnion Qv)) ↔
      Disjoint X (cdx24BodyClearResidual S1) := by
  refine ⟨fun h => h.mono_right (cdx24_bodyClearResidual_sub_stage1Obs S1 _), ?_⟩
  intro hR
  rw [Set.disjoint_left]
  rintro y hy ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp hX hy hBase
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hT
    rw [S1.stage1_thickening_eq k] at hk
    rcases hk with hRet | hTor
    · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hRet⟩)))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hTor
      by_cases hp : S1.isParTorus k j
      · obtain ⟨z, hz, rfl⟩ := hj
        have hSp := hSplit k j
        have hKd := hKind k j
        cases hk' : S1.kind k j with
        | localFill =>
            simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
        | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
            rw [hk'] at hSp hKd
            obtain ⟨_, _, _, hc⟩ := hSp
            by_cases hNeck : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
            · exact Set.disjoint_left.mp hR hy
                (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, ⟨j, hp⟩⟩, z, ⟨hz, hNeck⟩, rfl⟩))
            · have hFullTor := (hc z hz).2 hNeck
              have hNarrow := sub24Neck_lifted_parTorus_subset_narrowShellUnion
                Qv hLift l sgn hKd.1 hKd.2.1 hρ0 hKd.2.2.1 hFullTor
              exact Set.disjoint_left.mp hX hy (Or.inr hNarrow)
      · have hb := cdx24_localFill_torus_sub_closedBall S1 k j hp hj
        have hLoc' : y ∈ s24cLocalFillUnion S1 := by
          refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          cases hk' : S1.kind k j with
          | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hp
          | localFill => exact hb
        exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc'))
  · exact Set.disjoint_left.mp hR hy (Or.inl (Or.inl hLoc))

/-- Residual narrow-shell repair directly yields `S24CStepCClearedFills ... (sub24NeckNarrowShellUnion Qv)`. -/
theorem sub24Neck_stepC_narrowShell_of_residual_repair
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {Z_extra : Set M}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hRepair : ∀ i : B.Idx,
      ¬ Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1) →
      ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D) (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) ∧
        Disjoint (f '' parabLens2D) (cdx24BodyClearResidual S1) ∧
        (∀ p ∈ parabLens2D,
          dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
            (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
              (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NeckNarrowShellUnion Qv)) := by
  have H : ∀ i : B.Idx, ∃ f : Euc 2 → M, ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 (sub24NeckNarrowShellUnion Qv)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
    intro i
    by_cases h : Disjoint (B.f_raw i '' parabLens2D) (cdx24BodyClearResidual S1)
    · have hBaseRaw : Disjoint (B.f_raw i '' parabLens2D)
          (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) :=
        (B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift (sub24Neck_narrowShellUnion_sub_shell Qv))
      refine ⟨B.f_raw i, B.hf_raw_cont i, B.hf_raw_bdry i,
        (sub24Neck_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hBaseRaw).2 h, ?_⟩
      intro p hp
      have hR := (extra05_r1SlabClearRadius η_fill).pos
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
      exact (B.hf_raw_shell i p hp).trans (by linarith)
    · obtain ⟨f, hc, hb, hbase, hr, hs⟩ := hRepair i h
      exact ⟨f, hc, hb,
        (sub24Neck_narrowShell_bodyClear_iff_residual Qv hLift S1 hKind hSplit hbase).2 hr, hs⟩
  choose f hc hb hd hs using H
  exact ⟨{ f_core := f, hf_cont := hc, hf_bdry := hb, hf_disj := hd, hf_shell := hs }⟩

/-- Narrow-shell Step-C directly yields `Extra05Round1SeparatedCapsV2` via frozen `Cdx24_37`. -/
theorem sub24Neck_exact_sep_of_narrowShell_stepC
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (SC : S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NeckNarrowShellUnion Qv)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) :=
  cdx24_exact_sep_of_protected_stepC hFull hClear hZsl_cl hZsl_disj B
    (sub24Neck_narrowShellUnion_isClosed Qv hFull.cornerChart_lf)
    (sub24Neck_narrowShellUnion_sub_shell Qv)
    (sub24Neck_fullTorProtected_narrowShell Qv hLift S1) SC

end ChartPolarPushAndNarrowShell

#print axioms sub24Neck_exists_polar_pushout
#print axioms sub24Neck_fullTorProtected_narrowShell
#print axioms sub24Neck_narrowShell_bodyClear_iff_residual
#print axioms sub24Neck_stepC_narrowShell_of_residual_repair
#print axioms sub24Neck_exact_sep_of_narrowShell_stepC

end Poincare4DModern.Core

