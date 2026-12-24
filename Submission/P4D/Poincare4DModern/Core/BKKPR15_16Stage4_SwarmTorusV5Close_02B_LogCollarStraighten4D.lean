import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02A_CollarStraighten4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02B: `log(1 - r)` Smooth Collar Straightening
(`BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D`)

Implements the `log(1 - r)` smooth collar-straightening theorem for the inward case (`0 < a(z)` on
`v5cAttachingEuc4 = S¹ × D²`) of `v5c_collar_pullback_dichotomy`:
- **`v5cLogPsi`**: Smooth transition equal to `0` on `r ≤ 1 - δ₁` and `1` on `r ≥ 1 - δ₂`, with
  uniform bound `|deriv (v5cLogPsi δ₁ δ₂) r| * (1 - r) ≤ C_st / log(δ₁ / δ₂)`.
- **`v5c_exists_collar_straighten_4d`**: Produces `0 < δ₂ < δ₁ < 1/4` and a `C^∞` map `H_str`
  equal to `H` on `{‖u‖ ≤ 1 - δ₁}`, equal to `id` on `{1 - δ₂ ≤ ‖u‖ ≤ 1}`, within `ε` of both
  `H` and `id`, and with uniformly bijective `fderiv` throughout `{1 - δ₁ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section LogCollarStraighten

private lemma v5c_hasFDerivAt_norm_euc2 {u : Euc 2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  have hnsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => @inner ℝ (Euc 2) _ x x := funext fun x =>
      (real_inner_self_eq_norm_sq x).symm
    rw [hEq]
    refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [real_inner_comm u v]; ring
  have hcomp := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hnsq_fd
  have hEq_n : ((fun x : ℝ => Real.sqrt x) ∘ fun x : Euc 2 => ‖x‖ ^ 2) = fun x => ‖x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg x)
  rw [hEq_n] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hu_pos.le]
  field_simp [hu_pos.ne']

/-- Smooth `log(1 - r)` collar transition: `0` for `r ≤ 1 - δ₁`, `1` for `r ≥ 1 - δ₂`, with
`0 ≤ ψ ≤ 1` and `|deriv ψ r| * (1 - r) ≤ C_st / log(δ₁ / δ₂)`! -/
def v5cLogPsi (δ₁ δ₂ r : ℝ) : ℝ :=
  if 1 - δ₂ ≤ r then 1
  else if r ≤ 1 - δ₁ then 0
  else Real.smoothTransition (1 - Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂))

lemma v5cLogPsi_bounds {δ₁ δ₂ : ℝ} (r : ℝ) : 0 ≤ v5cLogPsi δ₁ δ₂ r ∧ v5cLogPsi δ₁ δ₂ r ≤ 1 := by
  unfold v5cLogPsi; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma v5cLogPsi_eq_zero {δ₁ δ₂ r : ℝ} (hδ : δ₂ < δ₁) (hr : r ≤ 1 - δ₁) : v5cLogPsi δ₁ δ₂ r = 0 := by
  unfold v5cLogPsi
  have hnot : ¬ (1 - δ₂ ≤ r) := by linarith
  simp [hnot, hr]

lemma v5cLogPsi_eq_one {δ₁ δ₂ r : ℝ} (hr : 1 - δ₂ ≤ r) : v5cLogPsi δ₁ δ₂ r = 1 := by
  unfold v5cLogPsi
  simp [hr]

lemma v5cLogPsi_eq_formula {δ₁ δ₂ r : ℝ} (hδ₂0 : 0 < δ₂) (hδ : δ₂ < δ₁) (hr1 : r < 1) :
    v5cLogPsi δ₁ δ₂ r = Real.smoothTransition (1 - Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂)) := by
  have hL : 0 < Real.log (δ₁ / δ₂) := Real.log_pos ((one_lt_div hδ₂0).mpr hδ)
  unfold v5cLogPsi; split_ifs with h1 h2
  · symm; apply Real.smoothTransition.one_of_one_le
    have hle1 : (1 - r) / δ₂ ≤ 1 := (div_le_one hδ₂0).mpr (by linarith)
    have hlog : Real.log ((1 - r) / δ₂) ≤ 0 := Real.log_nonpos (div_pos (by linarith) hδ₂0).le hle1
    have hdiv : Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog hL.le
    linarith
  · symm; apply Real.smoothTransition.zero_of_nonpos
    have hge : δ₁ / δ₂ ≤ (1 - r) / δ₂ := div_le_div_of_nonneg_right (by linarith) hδ₂0.le
    have hlog : Real.log (δ₁ / δ₂) ≤ Real.log ((1 - r) / δ₂) :=
      Real.log_le_log (div_pos (by linarith) hδ₂0) hge
    have hdiv : 1 ≤ Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂) := (one_le_div hL).mpr hlog
    linarith
  · rfl

lemma contDiff_v5cLogPsi {δ₁ δ₂ : ℝ} (hδ₂0 : 0 < δ₂) (hδ : δ₂ < δ₁) :
    ContDiff ℝ ∞ (v5cLogPsi δ₁ δ₂) := by
  rw [contDiff_iff_contDiffAt]; intro r
  by_cases hr : 1 - δ₂ / 2 < r
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun x hx => v5cLogPsi_eq_one (by linarith [mem_Ioi.mp hx]))
  · push Not at hr
    have hr1 : r < 1 := by linarith
    have hev : v5cLogPsi δ₁ δ₂ =ᶠ[𝓝 r]
        fun x => Real.smoothTransition (1 - Real.log ((1 - x) / δ₂) / Real.log (δ₁ / δ₂)) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hr1) fun x hx => v5cLogPsi_eq_formula hδ₂0 hδ (mem_Iio.mp hx)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have harg : ContDiffAt ℝ ∞ (fun x : ℝ => (1 - x) / δ₂) r :=
      (contDiffAt_const.sub contDiffAt_id).div_const δ₂
    have hpos : (1 - r) / δ₂ ≠ 0 := (div_pos (by linarith) hδ₂0).ne'
    have hlog : ContDiffAt ℝ ∞ (fun x : ℝ => Real.log ((1 - x) / δ₂)) r := harg.log hpos
    exact Real.smoothTransition.contDiff.contDiffAt.comp r
      (contDiffAt_const.sub (hlog.div_const (Real.log (δ₁ / δ₂))))

lemma v5c_deriv_smoothTransition_bound :
    ∃ C_st : ℝ, 0 < C_st ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_right _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx =>
            Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hx).le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun x hx =>
            Real.smoothTransition.one_of_one_le (mem_Ioi.mp hx).le
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le

lemma v5cLogPsi_deriv_mul_bound {δ₁ δ₂ C_st : ℝ} (hδ₂0 : 0 < δ₂) (hδ : δ₂ < δ₁)
    (hCst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st) (hCst0 : 0 ≤ C_st)
    {r : ℝ} (_hr1 : r ≤ 1) :
    |deriv (v5cLogPsi δ₁ δ₂) r| * (1 - r) ≤ C_st / Real.log (δ₁ / δ₂) := by
  have hL : 0 < Real.log (δ₁ / δ₂) := Real.log_pos ((one_lt_div hδ₂0).mpr hδ)
  by_cases hhi : 1 - δ₂ < r
  · have hev : v5cLogPsi δ₁ δ₂ =ᶠ[𝓝 r] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hhi) fun x hx => v5cLogPsi_eq_one (mem_Ioi.mp hx).le
    rw [hev.deriv_eq, deriv_const, abs_zero, zero_mul]; exact div_nonneg hCst0 hL.le
  · push Not at hhi
    have hr_lt1 : r < 1 := by linarith
    have hev : v5cLogPsi δ₁ δ₂ =ᶠ[𝓝 r]
        fun x => Real.smoothTransition (1 - Real.log ((1 - x) / δ₂) / Real.log (δ₁ / δ₂)) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hr_lt1) fun x hx => v5cLogPsi_eq_formula hδ₂0 hδ (mem_Iio.mp hx)
    rw [hev.deriv_eq]
    have harg : HasDerivAt (fun x : ℝ => (1 - x) / δ₂) (-1 / δ₂) r :=
      (((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)).div_const δ₂).congr_deriv (by ring)
    have hpos : (1 - r) / δ₂ ≠ 0 := (div_pos (by linarith) hδ₂0).ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / δ₂)) ((-1 / δ₂) / ((1 - r) / δ₂)) r :=
      harg.log hpos
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.log ((1 - x) / δ₂) / Real.log (δ₁ / δ₂))
        (-((-1 / δ₂) / ((1 - r) / δ₂) / Real.log (δ₁ / δ₂))) r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_sub (hlog.div_const (Real.log (δ₁ / δ₂)))).congr_deriv (by ring)
    have hst : HasDerivAt (fun x : ℝ => Real.smoothTransition (1 - Real.log ((1 - x) / δ₂) / Real.log (δ₁ / δ₂)))
        (deriv Real.smoothTransition (1 - Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂)) *
          (-((-1 / δ₂) / ((1 - r) / δ₂) / Real.log (δ₁ / δ₂)))) r :=
      (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt).comp r hsub
    rw [hst.deriv]
    have hsimp : -((-1 / δ₂) / ((1 - r) / δ₂) / Real.log (δ₁ / δ₂)) = 1 / ((1 - r) * Real.log (δ₁ / δ₂)) := by
      field_simp [hδ₂0.ne', (show 1 - r ≠ 0 by linarith), hL.ne']
    rw [hsimp, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((1 - r) * Real.log (δ₁ / δ₂)))]
    have hmul : |deriv Real.smoothTransition (1 - Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂))| *
        (1 / ((1 - r) * Real.log (δ₁ / δ₂))) * (1 - r) =
        |deriv Real.smoothTransition (1 - Real.log ((1 - r) / δ₂) / Real.log (δ₁ / δ₂))| / Real.log (δ₁ / δ₂) := by
      field_simp [(show 1 - r ≠ 0 by linarith), hL.ne']
    rw [hmul]
    exact div_le_div_of_nonneg_right (hCst _) hL.le

set_option maxHeartbeats 800000 in
/-- **`log(1 - r)` Smooth Collar Straightening (`v5c_exists_collar_straighten_4d`)**:
In the inward case (`0 < a(z)` on `v5cAttachingEuc4`), given ANY `ε > 0`, constructs `δ₁, δ₂`
(`0 < δ₂ < δ₁ < 1/4`) and a `C^∞` collar straightener `H_str : Euc4 → Euc4` such that:
1. `H_str z = H z` whenever `‖euc4FstCLM z‖ ≤ 1 - δ₁`,
2. `H_str z = z` whenever `1 - δ₂ ≤ ‖euc4FstCLM z‖`,
3. `‖H_str z - H z‖ ≤ ε` and `‖H_str z - z‖ ≤ ε` on `{1 - δ₁ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`,
4. `fderiv ℝ H_str z` is bijective at EVERY point of `{1 - δ₁ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`! -/
theorem v5c_exists_collar_straighten_4d {W : Set Euc4} {H : Euc4 → Euc4}
    (hW_open : IsOpen W) (hAtt_sub : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W) (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    (hH_pos : ∀ z ∈ v5cAttachingEuc4,
      0 < inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0)))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ₁ δ₂ : ℝ) (H_str : Euc4 → Euc4),
      0 < δ₂ ∧ δ₂ < δ₁ ∧ δ₁ < 1 / 4 ∧
      {z : Euc4 | 1 - δ₁ ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ W ∧
      ContDiffOn ℝ ∞ H_str (W ∩ {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖}) ∧
      (∀ z : Euc4, ‖euc4FstCLM z‖ ≤ 1 - δ₁ → H_str z = H z) ∧
      (∀ z : Euc4, 1 - δ₂ ≤ ‖euc4FstCLM z‖ → H_str z = z) ∧
      (∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
        ‖H_str z - H z‖ ≤ ε ∧ ‖H_str z - z‖ ≤ ε ∧
        (∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ H_str z = (1 - t) • H z + t • z) ∧
        Function.Bijective (fderiv ℝ H_str z)) := by
  classical
  -- Step 1: Uniform lower bound `c_inv > 0` for `‖((1 - t) • DH(z) + t • I) v‖` on `K_att × [0, 1] × S³`.
  let K_prod : Set ((Euc4 × ℝ) × Euc4) :=
    (v5cAttachingEuc4 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : Euc4) 1
  have hKprod_cpt : IsCompact K_prod :=
    (v5cAttachingEuc4_isCompact.prod isCompact_Icc).prod (isCompact_sphere 0 1)
  have hKprod_ne : K_prod.Nonempty := by
    let z₀ : Euc4 := euc2ProdToEuc4 (torusBaseE0, 0)
    have hz₀ : z₀ ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_torusBaseE0],
       by rw [euc4SndCLM_euc2ProdToEuc4, norm_zero]; exact zero_le_one⟩
    have hv₀ : z₀ ∈ Metric.sphere (0 : Euc4) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq := euc4_norm_sq_eq_fst_snd z₀
      have h2 : ‖euc4SndCLM z₀‖ = 0 := by rw [euc4SndCLM_euc2ProdToEuc4, norm_zero]
      nlinarith [hz₀.1, norm_nonneg z₀]
    exact ⟨((z₀, 0), z₀), ⟨⟨hz₀, left_mem_Icc.mpr zero_le_one⟩, hv₀⟩⟩
  let φ_lin : (Euc4 × ℝ) × Euc4 → ℝ := fun p =>
    ‖(1 - p.1.2) • fderiv ℝ H p.1.1 p.2 + p.1.2 • p.2‖
  have hφ_cont : ContinuousOn φ_lin K_prod := by
    intro p hp
    have hfd_c : ContinuousAt (fderiv ℝ H) p.1.1 :=
      (hH_cd.contDiffAt (hW_open.mem_nhds (hAtt_sub hp.1.1))).continuousAt_fderiv (by simp)
    have hproj : ContinuousAt (fun q : (Euc4 × ℝ) × Euc4 => q.1.1) p :=
      (continuous_fst.comp continuous_fst).continuousAt
    have h1 : ContinuousAt (fun q : (Euc4 × ℝ) × Euc4 => fderiv ℝ H q.1.1 q.2) p :=
      (ContinuousAt.comp (g := fderiv ℝ H) (f := fun q : (Euc4 × ℝ) × Euc4 => q.1.1) hfd_c hproj).clm_apply
        continuous_snd.continuousAt
    have ht : ContinuousAt (fun q : (Euc4 × ℝ) × Euc4 => q.1.2) p :=
      (continuous_snd.comp continuous_fst).continuousAt
    exact (((continuousAt_const.sub ht).smul h1).add (ht.smul continuous_snd.continuousAt)).norm.continuousWithinAt
  obtain ⟨p_m, hp_m, hmin_lin⟩ := hKprod_cpt.exists_isMinOn hKprod_ne hφ_cont
  have hc_pos : 0 < φ_lin p_m := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have hv0 : (1 - p_m.1.2) • fderiv ℝ H p_m.1.1 p_m.2 + p_m.1.2 • p_m.2 = 0 :=
      norm_eq_zero.mp h0.symm
    let u := euc4FstCLM p_m.1.1
    let c := inner ℝ u (euc4FstCLM p_m.2)
    let τ := euc4FstCLM p_m.2 - c • u
    let η := euc4SndCLM p_m.2
    have hτ : inner ℝ u τ = 0 := by
      dsimp only [τ, c]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp_m.1.1.1]; ring
    have hv_dec : p_m.2 = euc2ProdToEuc4 (τ, η) + c • euc2ProdToEuc4 (u, 0) := by
      ext i; fin_cases i <;> simp [τ, η, u, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
    have hfd_tan := v5c_fderiv_eq_id_on_tangent hW_open hAtt_sub hH_cd hH_id hp_m.1.1 hτ (η := η)
    have hfd_v : fderiv ℝ H p_m.1.1 p_m.2 =
        euc2ProdToEuc4 (τ, η) + c • fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0)) := by
      conv_lhs => rw [hv_dec]
      rw [map_add, map_smul, hfd_tan]
    have hcomb : euc2ProdToEuc4 (τ, η) +
        c • ((1 - p_m.1.2) • fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0)) + p_m.1.2 • euc2ProdToEuc4 (u, 0)) = 0 := by
      rw [hfd_v] at hv0
      conv_lhs at hv0 => rw [hv_dec]
      have hrew : (1 - p_m.1.2) • (euc2ProdToEuc4 (τ, η) + c • fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0))) +
          p_m.1.2 • (euc2ProdToEuc4 (τ, η) + c • euc2ProdToEuc4 (u, 0)) =
          euc2ProdToEuc4 (τ, η) + c • ((1 - p_m.1.2) • fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0)) +
            p_m.1.2 • euc2ProdToEuc4 (u, 0)) := by module
      rwa [← hrew]
    have hinn := congrArg (fun x => inner ℝ u (euc4FstCLM x)) hcomb
    rw [map_zero, inner_zero_right, map_add, map_smul, map_add, map_smul, map_smul,
      euc4FstCLM_euc2ProdToEuc4, euc4FstCLM_euc2ProdToEuc4,
      inner_add_right, hτ, zero_add, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hp_m.1.1.1,
      one_pow, mul_one] at hinn
    have hfac_pos : 0 < (1 - p_m.1.2) * inner ℝ u (euc4FstCLM (fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0)))) +
        p_m.1.2 := by
      have ha := hH_pos p_m.1.1 hp_m.1.1
      rcases eq_or_lt_of_le hp_m.1.2.2 with ht1 | ht1
      · rw [ht1]; linarith
      · have : 0 < (1 - p_m.1.2) * inner ℝ u (euc4FstCLM (fderiv ℝ H p_m.1.1 (euc2ProdToEuc4 (u, 0)))) :=
          mul_pos (by linarith) ha
        linarith [hp_m.1.2.1]
    have hc0 : c = 0 := (mul_eq_zero.mp hinn).resolve_right hfac_pos.ne'
    rw [hc0, zero_smul, add_zero] at hcomb
    have hp20 : p_m.2 = 0 := by rw [hv_dec, hc0, zero_smul, add_zero, hcomb]
    have hn1 : ‖p_m.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_m.2
    rw [hp20, norm_zero] at hn1; norm_num at hn1
  let c_inv : ℝ := φ_lin p_m
  -- Step 2: Uniform neighborhood `δ₀ ∈ (0, 1/4)` around `v5cAttachingEuc4` inside `W`.
  have hδ0_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      (∀ z : Euc4, 1 - δ₀ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
        z ∈ W ∧
        ‖fderiv ℝ H z - fderiv ℝ H (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z))‖ ≤ c_inv / 2) := by
    have hloc : ∀ z ∈ v5cAttachingEuc4, ∃ r : ℝ, 0 < r ∧ Metric.ball z (2 * r) ⊆ W ∧
        ∀ y ∈ Metric.ball z (2 * r), ‖fderiv ℝ H y - fderiv ℝ H z‖ ≤ c_inv / 4 := fun z hz => by
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp hW_open z (hAtt_sub hz)
      have hfc := (hH_cd.contDiffAt (hW_open.mem_nhds (hAtt_sub hz))).continuousAt_fderiv (by simp)
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.continuousAt_iff.mp hfc (c_inv / 4) (by positivity)
      let r := min (r₁ / 2) (r₂ / 2)
      refine ⟨r, lt_min (half_pos hr₁) (half_pos hr₂),
        (Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_left (r₁ / 2) (r₂ / 2)])).trans hB₁,
        fun y hy => ?_⟩
      rw [← dist_eq_norm]
      exact (hB₂ (Metric.ball_subset_ball (by dsimp [r]; linarith [min_le_right (r₁ / 2) (r₂ / 2)]) hy)).le
    choose r hr0 hrW hrfd using fun z : v5cAttachingEuc4 => hloc z.1 z.2
    obtain ⟨s, hs⟩ := v5cAttachingEuc4_isCompact.elim_finite_subcover
      (fun z : v5cAttachingEuc4 => Metric.ball z.1 (r z)) (fun _ => Metric.isOpen_ball)
      fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr0 ⟨z, hz⟩)⟩
    let δ₀ : ℝ := s.fold min (1 / 8 : ℝ) fun z => r z / 2
    have hδ0_pos : 0 < δ₀ := by
      have hgen : ∀ t : Finset v5cAttachingEuc4, 0 < t.fold min (1 / 8 : ℝ) (fun z => r z / 2) := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t _ ih => rw [Finset.fold_insert_idem]; exact lt_min (half_pos (hr0 a)) ih
      exact hgen s
    have hδ0_le8 : δ₀ ≤ 1 / 8 := by
      have hgen : ∀ t : Finset v5cAttachingEuc4, t.fold min (1 / 8 : ℝ) (fun z => r z / 2) ≤ 1 / 8 := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
      exact hgen s
    have hδ0_le : ∀ a ∈ s, δ₀ ≤ r a / 2 := fun a ha => by
      have hgen : ∀ t : Finset v5cAttachingEuc4, a ∈ t → t.fold min (1 / 8 : ℝ) (fun z => r z / 2) ≤ r a / 2 := by
        intro t ht; induction t using Finset.induction_on with
        | empty => exact (Finset.notMem_empty _ ht).elim
        | @insert b t _ ih =>
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih ht')
      exact hgen s ha
    refine ⟨δ₀, hδ0_pos, by linarith, fun z hlo hhi hw => ?_⟩
    have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith
    let zp : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z)
    have hzp_att : zp ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne'],
       by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw⟩
    have hdist_zp : ‖z - zp‖ = 1 - ‖euc4FstCLM z‖ := by
      have hsub : z - zp = euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, 0) := by
        ext i; fin_cases i <;> simp [zp, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sub_smul]
      rw [hsub]
      have hsq := euc4_norm_sq_eq_fst_snd (euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, (0 : Euc 2)))
      rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      have hn : ‖(1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z‖ = 1 - ‖euc4FstCLM z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
          have : 1 ≤ ‖euc4FstCLM z‖⁻¹ := one_le_inv₀ hu_pos |>.mpr hhi; linarith)]
        field_simp [hu_pos.ne']; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, (0 : Euc 2)))]
    rcases mem_iUnion₂.mp (hs hzp_att) with ⟨a, has, hzp_a⟩
    have hzp_2 : zp ∈ Metric.ball a.1 (2 * r a) :=
      Metric.ball_subset_ball (by linarith [hr0 a]) hzp_a
    have hz_2 : z ∈ Metric.ball a.1 (2 * r a) := by
      rw [Metric.mem_ball] at hzp_a ⊢
      have hd : dist z zp ≤ r a / 2 := by rw [dist_eq_norm, hdist_zp]; linarith [hδ0_le a has]
      calc dist z a.1 ≤ dist z zp + dist zp a.1 := dist_triangle z zp a.1
        _ < r a / 2 + r a := by linarith
        _ < 2 * r a := by linarith [hr0 a]
    refine ⟨hrW a hz_2, ?_⟩
    calc ‖fderiv ℝ H z - fderiv ℝ H zp‖
        = ‖(fderiv ℝ H z - fderiv ℝ H a.1) - (fderiv ℝ H zp - fderiv ℝ H a.1)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ H z - fderiv ℝ H a.1‖ + ‖fderiv ℝ H zp - fderiv ℝ H a.1‖ := norm_sub_le _ _
      _ ≤ c_inv / 4 + c_inv / 4 := add_le_add (hrfd a z hz_2) (hrfd a zp hzp_2)
      _ = c_inv / 2 := by ring
  obtain ⟨δ₀, hδ0_pos, hδ0_lt, hδ0_prop⟩ := hδ0_ex
  -- Step 3: Uniform Lipschitz bound `M_H` for `fderiv ℝ (H - id)` on the compact collar `K_δ0`.
  let K_δ0 : Set Euc4 := {z : Euc4 | 1 - δ₀ ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKδ0_cpt : IsCompact K_δ0 := by
    have hcl : IsClosed K_δ0 :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := euc4_norm_sq_eq_fst_snd z
    nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), hz.2.1, hz.2.2]
  have hKδ0_subW : K_δ0 ⊆ W := fun z hz => (hδ0_prop z hz.1 hz.2.1 hz.2.2).1
  have hfd_sub_cont : ContinuousOn (fun z : Euc4 => ‖fderiv ℝ (fun x => H x - x) z‖) K_δ0 := fun z hz => by
    have hcd := (hH_cd.contDiffAt (hW_open.mem_nhds (hKδ0_subW hz))).sub contDiffAt_id
    exact (hcd.continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hKδ0_cpt.exists_bound_of_continuousOn hfd_sub_cont
  let M_H : ℝ := max 1 M₀
  have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hHz_dist : ∀ z ∈ K_δ0, ‖H z - z‖ ≤ M_H * (1 - ‖euc4FstCLM z‖) := by
    intro z hz
    have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
    let zp : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z)
    have hzp_att : zp ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne'],
       by rw [euc4SndCLM_euc2ProdToEuc4]; exact hz.2.2⟩
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 ((t * ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, euc4SndCLM z)
    have hγ_mem : ∀ t ∈ Set.Icc ‖euc4FstCLM z‖ 1, γ t ∈ K_δ0 := fun t ht => by
      have ht0 : 0 ≤ t := le_trans hu_pos.le ht.1
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [γ]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (mul_nonneg ht0 (inv_nonneg.mpr hu_pos.le)),
          mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; linarith [ht.1, hz.1]
      · dsimp only [γ]; rw [euc4FstCLM_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (mul_nonneg ht0 (inv_nonneg.mpr hu_pos.le)),
          mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]; exact ht.2
      · dsimp only [γ]; rw [euc4SndCLM_euc2ProdToEuc4]; exact hz.2.2
    let f : ℝ → Euc4 := fun t => H (γ t) - γ t
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, 0)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (s * ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z) (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) t :=
        (((hasDerivAt_id t).mul_const ‖euc4FstCLM z‖⁻¹).smul_const (euc4FstCLM z)).congr_deriv (by rw [one_mul])
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (hasDerivAt_const t (euc4SndCLM z)))
    have hunit : ‖euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, (0 : Euc 2))‖ = 1 := by
      have hsq := euc4_norm_sq_eq_fst_snd (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, (0 : Euc 2)))
      rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, add_zero,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne', one_pow] at hsq
      nlinarith [norm_nonneg (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, (0 : Euc 2)))]
    have hf_bound : ∀ t ∈ Set.Icc ‖euc4FstCLM z‖ 1, ‖deriv f t‖ ≤ M_H := fun t ht => by
      have hgt := hγ_mem t ht
      have hsub_fd : HasFDerivAt (fun x : Euc4 => H x - x) (fderiv ℝ (fun x => H x - x) (γ t)) (γ t) :=
        (((hH_cd.contDiffAt (hW_open.mem_nhds (hKδ0_subW hgt))).sub contDiffAt_id).differentiableAt (by simp)).hasFDerivAt
      have hd : HasDerivAt f (fderiv ℝ (fun x => H x - x) (γ t)
          (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, 0))) t :=
        hsub_fd.comp_hasDerivAt t (hγ_deriv t)
      rw [hd.deriv]
      calc ‖fderiv ℝ (fun x => H x - x) (γ t) (euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, 0))‖
          ≤ ‖fderiv ℝ (fun x => H x - x) (γ t)‖ * ‖euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, 0)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_H * 1 := by
            rw [hunit]; refine mul_le_mul_of_nonneg_right ?_ zero_le_one
            have hb := hM₀ (γ t) hgt
            rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
            exact hb.trans (le_max_right _ _)
        _ = M_H := mul_one _
    have hf_diff : ∀ t ∈ Set.Icc ‖euc4FstCLM z‖ 1, DifferentiableAt ℝ f t := fun t ht =>
      ((((hH_cd.contDiffAt (hW_open.mem_nhds (hKδ0_subW (hγ_mem t ht)))).sub contDiffAt_id).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).differentiableAt
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => hf_diff t ht) hf_bound
      (convex_Icc _ _) (right_mem_Icc.mpr hz.2.1) (left_mem_Icc.mpr hz.2.1)
    have hf1 : f 1 = 0 := by
      have hγ1 : γ 1 = zp := by simp [γ, zp]
      dsimp only [f]; rw [hγ1, hH_id zp hzp_att, sub_self]
    have hfz : f ‖euc4FstCLM z‖ = H z - z := by
      have hγz : γ ‖euc4FstCLM z‖ = z := by
        dsimp only [γ]; rw [mul_inv_cancel₀ hu_pos.ne', one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      dsimp only [f]; rw [hγz]
    rw [hfz, hf1, sub_zero, Real.norm_of_nonpos (by linarith [hz.2.1])] at hmv
    simpa [neg_sub] using hmv
  -- Step 4: Choose `δ₁ ≤ min δ₀ (ε / M_H)` and `δ₂ = δ₁ * exp(-L)` with `L = max 1 (4 * C_st * M_H / c_inv)`!
  obtain ⟨C_st, hCst_pos, hCst⟩ := v5c_deriv_smoothTransition_bound
  let δ₁ : ℝ := min δ₀ (ε / M_H)
  have hδ1_pos : 0 < δ₁ := lt_min hδ0_pos (div_pos hε hMH_pos)
  have hδ1_le0 : δ₁ ≤ δ₀ := min_le_left _ _
  have hδ1_lt : δ₁ < 1 / 4 := lt_of_le_of_lt hδ1_le0 hδ0_lt
  let L : ℝ := max 1 (4 * C_st * M_H / c_inv)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ₂ : ℝ := δ₁ * Real.exp (-L)
  have hδ2_pos : 0 < δ₂ := mul_pos hδ1_pos (Real.exp_pos _)
  have hδ2_lt : δ₂ < δ₁ := by
    have : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hlog_eq : Real.log (δ₁ / δ₂) = L := by
    dsimp only [δ₂]
    rw [div_mul_eq_div_div, div_self hδ1_pos.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  let H_str : Euc4 → Euc4 := fun z =>
    (1 - v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖) • H z + v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖ • z
  refine ⟨δ₁, δ₂, H_str, hδ2_pos, hδ2_lt, hδ1_lt,
    fun z hz => hKδ0_subW ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of `H_str` on `W ∩ {1/2 < ‖u‖}`
    have hψ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖)
        (W ∩ {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖}) := by
      intro z hz
      have hz2 : 1 / 2 < ‖euc4FstCLM z‖ := hz.2
      have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith)
      exact ((contDiff_v5cLogPsi hδ2_pos hδ2_lt).contDiffAt.comp z
        (euc4FstCLM.contDiff.contDiffAt.norm ℝ hne)).contDiffWithinAt
    exact ((contDiffOn_const.sub hψ_cd).smul (hH_cd.mono inter_subset_left)).add (hψ_cd.smul contDiffOn_id)
  · intro z hz; dsimp only [H_str]; rw [v5cLogPsi_eq_zero hδ2_lt hz]; simp
  · intro z hz; dsimp only [H_str]; rw [v5cLogPsi_eq_one hz]; simp
  · intro z hlo hhi hw
    have hzK : z ∈ K_δ0 := ⟨by linarith, hhi, hw⟩
    have hbd := v5cLogPsi_bounds (δ₁ := δ₁) (δ₂ := δ₂) ‖euc4FstCLM z‖
    have hHz : ‖H z - z‖ ≤ M_H * (1 - ‖euc4FstCLM z‖) := hHz_dist z hzK
    have hHz_ε : ‖H z - z‖ ≤ ε := by
      have h1 : 1 - ‖euc4FstCLM z‖ ≤ ε / M_H := by linarith [min_le_right δ₀ (ε / M_H)]
      calc ‖H z - z‖ ≤ M_H * (1 - ‖euc4FstCLM z‖) := hHz
        _ ≤ M_H * (ε / M_H) := mul_le_mul_of_nonneg_left h1 hMH_pos.le
        _ = ε := mul_div_cancel₀ ε hMH_pos.ne'
    have hd1 : ‖H_str z - H z‖ ≤ ε := by
      have hEq : H_str z - H z = -(v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖ • (H z - z)) := by
        dsimp only [H_str]; module
      rw [hEq, norm_neg, norm_smul, Real.norm_of_nonneg hbd.1]
      nlinarith [norm_nonneg (H z - z)]
    have hd2 : ‖H_str z - z‖ ≤ ε := by
      have hEq : H_str z - z = (1 - v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖) • (H z - z) := by
        dsimp only [H_str]; module
      rw [hEq, norm_smul, Real.norm_of_nonneg (by linarith [hbd.2])]
      nlinarith [norm_nonneg (H z - z)]
    refine ⟨hd1, hd2, ⟨v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖, hbd, rfl⟩, ?_⟩
    -- Bijectivity of `fderiv ℝ H_str z` via `‖DH_str(z) v‖ ≥ (c_inv / 4) * ‖v‖`!
    have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith
    have hu_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp hu_pos
    let dψ : Euc4 →L[ℝ] ℝ :=
      deriv (v5cLogPsi δ₁ δ₂) ‖euc4FstCLM z‖ • ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM)
    have hnorm_fd : HasFDerivAt (fun x : Euc4 => ‖euc4FstCLM x‖)
        ((‖euc4FstCLM z‖⁻¹ • innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM) z :=
      (v5c_hasFDerivAt_norm_euc2 hu_ne).comp z euc4FstCLM.hasFDerivAt
    have hψ_deriv : HasDerivAt (v5cLogPsi δ₁ δ₂) (deriv (v5cLogPsi δ₁ δ₂) ‖euc4FstCLM z‖) ‖euc4FstCLM z‖ :=
      ((contDiff_v5cLogPsi hδ2_pos hδ2_lt).differentiable (by simp) _).hasDerivAt
    have hψ_fd : HasFDerivAt (fun x : Euc4 => v5cLogPsi δ₁ δ₂ ‖euc4FstCLM x‖) dψ z := by
      have h := HasDerivAt.comp_hasFDerivAt z hψ_deriv hnorm_fd
      exact h
    have hH_fd : HasFDerivAt H (fderiv ℝ H z) z :=
      ((hH_cd.contDiffAt (hW_open.mem_nhds (hKδ0_subW hzK))).differentiableAt (by simp)).hasFDerivAt
    let t := v5cLogPsi δ₁ δ₂ ‖euc4FstCLM z‖
    let dHstr : Euc4 →L[ℝ] Euc4 :=
      ((1 - t) • fderiv ℝ H z + t • ContinuousLinearMap.id ℝ Euc4) + dψ.smulRight (z - H z)
    have hHstr_fd : HasFDerivAt H_str dHstr z := by
      have h1 := ((hasFDerivAt_const (1 : ℝ) z).fun_sub hψ_fd).smul hH_fd
      have h2 := hψ_fd.smul (hasFDerivAt_id z)
      refine (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [dHstr, t, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, zero_apply, id_eq]
      module
    let zp : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z)
    have hzp_att : zp ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne'],
       by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw⟩
    have hfd_close := (hδ0_prop z hzK.1 hzK.2.1 hzK.2.2).2
    have hinj : Function.Injective (fderiv ℝ H_str z) := by
      rw [hHstr_fd.fderiv, injective_iff_map_eq_zero]
      intro v hv
      by_contra hv_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let v_u : Euc4 := ‖v‖⁻¹ • v
      have hvu_mem : v_u ∈ Metric.sphere (0 : Euc4) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hlin_zp : c_inv * ‖v‖ ≤ ‖(1 - t) • fderiv ℝ H zp v + t • v‖ := by
        have hmin := hmin_lin (show ((zp, t), v_u) ∈ K_prod from ⟨⟨hzp_att, ⟨hbd.1, hbd.2⟩⟩, hvu_mem⟩)
        have hsc : (1 - t) • fderiv ℝ H zp v_u + t • v_u = ‖v‖⁻¹ • ((1 - t) • fderiv ℝ H zp v + t • v) := by
          dsimp only [v_u]; rw [map_smul]; module
        change c_inv ≤ ‖(1 - t) • fderiv ℝ H zp v_u + t • v_u‖ at hmin
        rw [hsc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), le_inv_mul_iff₀ hv_pos] at hmin
        linarith
      have hlin_z : (c_inv / 2) * ‖v‖ ≤ ‖(1 - t) • fderiv ℝ H z v + t • v‖ := by
        have hdiff : ‖((1 - t) • fderiv ℝ H zp v + t • v) - ((1 - t) • fderiv ℝ H z v + t • v)‖ ≤
            (c_inv / 2) * ‖v‖ := by
          have hEq : ((1 - t) • fderiv ℝ H zp v + t • v) - ((1 - t) • fderiv ℝ H z v + t • v) =
              -((1 - t) • ((fderiv ℝ H z - fderiv ℝ H zp) v)) := by simp; module
          rw [hEq, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [hbd.2])]
          have h1 : ‖(fderiv ℝ H z - fderiv ℝ H zp) v‖ ≤ (c_inv / 2) * ‖v‖ :=
            (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hfd_close hv_pos.le)
          nlinarith [hbd.1, hbd.2, norm_nonneg ((fderiv ℝ H z - fderiv ℝ H zp) v)]
        have hrev : ‖(1 - t) • fderiv ℝ H zp v + t • v‖ ≤
            ‖(1 - t) • fderiv ℝ H z v + t • v‖ +
            ‖((1 - t) • fderiv ℝ H zp v + t • v) - ((1 - t) • fderiv ℝ H z v + t • v)‖ := by
          have h := norm_add_le ((1 - t) • fderiv ℝ H z v + t • v)
            (((1 - t) • fderiv ℝ H zp v + t • v) - ((1 - t) • fderiv ℝ H z v + t • v))
          rwa [add_sub_cancel] at h
        linarith
      have hψ_val : |dψ v| ≤ |deriv (v5cLogPsi δ₁ δ₂) ‖euc4FstCLM z‖| * ‖v‖ := by
        dsimp only [dψ]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, abs_mul]
        have hf_le : ‖euc4FstCLM v‖ ≤ ‖v‖ := by
          have hsq := euc4_norm_sq_eq_fst_snd v
          nlinarith [norm_nonneg v, norm_nonneg (euc4FstCLM v), norm_nonneg (euc4SndCLM v)]
        have hcs : |‖euc4FstCLM z‖⁻¹| * |inner ℝ (euc4FstCLM z) (euc4FstCLM v)| ≤ ‖v‖ := by
          rw [abs_of_pos (inv_pos.mpr hu_pos)]
          have h1 := abs_real_inner_le_norm (euc4FstCLM z) (euc4FstCLM v)
          calc ‖euc4FstCLM z‖⁻¹ * |inner ℝ (euc4FstCLM z) (euc4FstCLM v)|
              ≤ ‖euc4FstCLM z‖⁻¹ * (‖euc4FstCLM z‖ * ‖euc4FstCLM v‖) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hu_pos.le)
            _ = ‖euc4FstCLM v‖ := by rw [← mul_assoc, inv_mul_cancel₀ hu_pos.ne', one_mul]
            _ ≤ ‖v‖ := hf_le
        exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      have herr_le : ‖(dψ v) • (z - H z)‖ ≤ (c_inv / 4) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
        have hd_bd := v5cLogPsi_deriv_mul_bound hδ2_pos hδ2_lt hCst hCst_pos.le hhi
        rw [hlog_eq] at hd_bd
        have hL_ge : 4 * C_st * M_H / c_inv ≤ L := le_max_right _ _
        have hC_div : C_st / L * M_H ≤ c_inv / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
          have h1 : 4 * C_st * M_H ≤ L * c_inv := by
            have := (div_le_iff₀ hc_pos).mp hL_ge; linarith
          linarith
        calc |dψ v| * ‖H z - z‖
            ≤ (|deriv (v5cLogPsi δ₁ δ₂) ‖euc4FstCLM z‖| * ‖v‖) * (M_H * (1 - ‖euc4FstCLM z‖)) :=
              mul_le_mul hψ_val hHz (norm_nonneg _) (mul_nonneg (abs_nonneg _) hv_pos.le)
          _ = (|deriv (v5cLogPsi δ₁ δ₂) ‖euc4FstCLM z‖| * (1 - ‖euc4FstCLM z‖)) * M_H * ‖v‖ := by ring
          _ ≤ (C_st / L) * M_H * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_bd hMH_pos.le) hv_pos.le
          _ ≤ (c_inv / 4) * ‖v‖ := by exact mul_le_mul_of_nonneg_right hC_div hv_pos.le
      have hv_split : ((1 - t) • fderiv ℝ H z v + t • v) + (dψ v) • (z - H z) = 0 := by
        simpa [dHstr, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply] using hv
      have hnorm_eq : ‖(1 - t) • fderiv ℝ H z v + t • v‖ = ‖(dψ v) • (z - H z)‖ := by
        have : (1 - t) • fderiv ℝ H z v + t • v = -((dψ v) • (z - H z)) := eq_neg_of_add_eq_zero_left hv_split
        rw [this, norm_neg]
      nlinarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end LogCollarStraighten

#print axioms v5c_exists_collar_straighten_4d

end SwarmV5Close

end Poincare4DModern.Core
