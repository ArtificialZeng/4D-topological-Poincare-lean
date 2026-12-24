import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymContractPush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_BendBalance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5A1: Flat-Fiber Transverse Straightening & Symmetric Push-Off Helpers

Provides clean, reusable building blocks on top of the hot compiled
`OAI_SwarmSep_V2Assembly_SymContractPush4D`:
1. **`p1bStep3_euc4_flatFiber_straighten`** & **`p1bStep3_transverse_flatFiber_straighten`**:
   given an open embedding `(W_tube, F, inv_tube)` around `(u₀, 0)` and a smooth core map
   `α : Euc2 → M` hitting `F (u₀, 0)` transversely at `x₀`, constructs a compactly supported global
   `SmoothDiffeo4D M` `Ψ_str` (fixing `F (·, 0)` identically and supported inside an arbitrarily
   small `F '' (closedBall u₀ δ_u ×ˢ closedBall 0 δ_w)`) that straightens `α` near `x₀` onto the
   exact flat normal fiber `{F (u₀, w) | ‖w‖ < δ_w / 2}`!
2. **`p1bStep3_torusBasis_pw_disjoint`**: pairwise disjointness of all `2g` basis boundaries
   `(basisA j, basisB j)` of any `SmoothModelSurfaceStage4D b`.
3. **`p1bStep3_standardize_stage_caps`**: simultaneously standardizes the exterior collars of
   `2g` handle caps `(C_A, C_B)` via `exists_cap_standardized_extCollar_ST` inside pairwise-disjoint
   collar rooms avoiding all external cores and boundaries, preserving every double point, mutual
   intersection, transverse sign, and triple-freeness identically.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 1 — Smooth Global Diffeomorphism Inversion & Flat-Fiber Straightening -/

section FlatFiberStraightening

/-- Any globally bijective `C^∞` map `H : Euc4 → Euc4` with everywhere bijective `fderiv`
has a `C^∞` two-sided inverse `H_inv : Euc4 → Euc4`. -/
lemma p1bStep3_contDiff_inv_of_bijective {H : Euc4 → Euc4}
    (hH_cd : ContDiff ℝ ∞ H) (hH_bij : Function.Bijective H)
    (hH_fderiv : ∀ z : Euc4, Function.Bijective (fderiv ℝ H z)) :
    ∃ H_inv : Euc4 → Euc4,
      ContDiff ℝ ∞ H_inv ∧ Function.LeftInverse H_inv H ∧ Function.RightInverse H_inv H := by
  classical
  let eBij : Euc4 ≃ Euc4 := Equiv.ofBijective H hH_bij
  let H_inv : Euc4 → Euc4 := eBij.symm
  have hleft : Function.LeftInverse H_inv H := eBij.left_inv
  have hright : Function.RightInverse H_inv H := eBij.right_inv
  have hcd_inv : ContDiff ℝ ∞ H_inv := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x : Euc4 := H_inv y
    have hxy : H x = y := hright y
    let f' : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ H x)
      (LinearMap.ker_eq_bot.mpr (hH_fderiv x).1) (LinearMap.range_eq_top.mpr (hH_fderiv x).2)
    have hstrict : HasStrictFDerivAt H (f' : Euc4 →L[ℝ] Euc4) x :=
      hH_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let loc := hstrict.toOpenPartialHomeomorph H
    have hcd_loc : ContDiffAt ℝ ∞ loc.symm (H x) :=
      hH_cd.contDiffAt.to_localInverse hstrict.hasFDerivAt (by simp)
    have hx_src : x ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hy_tgt : y ∈ loc.target := by
      have hm := loc.map_source hx_src
      change H x ∈ loc.target at hm
      rwa [hxy] at hm
    have hev : H_inv =ᶠ[𝓝 y] loc.symm := by
      filter_upwards [loc.open_target.mem_nhds hy_tgt] with z hz
      have hHz : H (loc.symm z) = z := loc.right_inv hz
      have h1 := congrArg H_inv hHz
      rw [hleft (loc.symm z)] at h1
      exact h1.symm
    exact (hxy ▸ hcd_loc).congr_of_eventuallyEq hev
  exact ⟨H_inv, hcd_inv, hleft, hright⟩

private lemma p1bStep3_norm_sq_euc2_contDiff (c : Euc2) :
    ContDiff ℝ ∞ (fun u : Euc2 => ‖u - c‖ ^ 2) := by
  have heq : (fun u : Euc2 => ‖u - c‖ ^ 2) = fun u => (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 := by
    funext u; rw [euc2_norm_sq_expand]; simp
  rw [heq]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)

private def p1bStep3_bump2D (c : Euc2) (δ : ℝ) (u : Euc2) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖u - c‖ ^ 2 / δ ^ 2)

private lemma p1bStep3_bump2D_contDiff (c : Euc2) (δ : ℝ) :
    ContDiff ℝ ∞ (p1bStep3_bump2D c δ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (p1bStep3_norm_sq_euc2_contDiff c)).div_const _))

private lemma p1bStep3_bump2D_bounds (c : Euc2) (δ : ℝ) (u : Euc2) :
    0 ≤ p1bStep3_bump2D c δ u ∧ p1bStep3_bump2D c δ u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma p1bStep3_bump2D_eq_one {c : Euc2} {δ : ℝ} (hδ : 0 < δ) {u : Euc2}
    (hu : ‖u - c‖ ≤ δ / 2) : p1bStep3_bump2D c δ u = 1 := by
  unfold p1bStep3_bump2D
  apply Real.smoothTransition.one_of_one_le
  have h1 : 4 * ‖u - c‖ ^ 2 ≤ δ ^ 2 := by nlinarith [norm_nonneg (u - c)]
  have h2 : 4 * ‖u - c‖ ^ 2 / δ ^ 2 ≤ 1 := (div_le_one (pow_pos hδ 2)).mpr h1
  linarith

private lemma p1bStep3_bump2D_eq_zero {c : Euc2} {δ : ℝ} (hδ : 0 < δ) {u : Euc2}
    (hu : (3 / 4 : ℝ) * δ ≤ ‖u - c‖) : p1bStep3_bump2D c δ u = 0 := by
  unfold p1bStep3_bump2D
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 2 * δ ^ 2 ≤ 4 * ‖u - c‖ ^ 2 := by nlinarith [norm_nonneg (u - c)]
  have h2 : 2 ≤ 4 * ‖u - c‖ ^ 2 / δ ^ 2 := (le_div_iff₀ (pow_pos hδ 2)).mpr h1
  linarith

private lemma p1bStep3_bump2D_lip (c : Euc2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : Euc2, ‖fderiv ℝ (p1bStep3_bump2D c δ) u‖ ≤ L := by
  have hcont : Continuous (fun u : Euc2 => ‖fderiv ℝ (p1bStep3_bump2D c δ) u‖) :=
    ((p1bStep3_bump2D_contDiff c δ).continuous_fderiv (by simp)).norm
  obtain ⟨u_m, _, hmax⟩ := (isCompact_closedBall c δ).exists_isMaxOn
    ⟨c, mem_closedBall_self hδ.le⟩ hcont.continuousOn
  refine ⟨max 1 ‖fderiv ℝ (p1bStep3_bump2D c δ) u_m‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun u => ?_⟩
  by_cases hu : ‖u - c‖ ≤ δ
  · exact (hmax (mem_closedBall_iff_norm.mpr hu)).trans (le_max_right _ _)
  · push Not at hu
    have hev : p1bStep3_bump2D c δ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
        (show (3 / 4 : ℝ) * δ < ‖u - c‖ by linarith)] with v hv
      exact p1bStep3_bump2D_eq_zero hδ (le_of_lt hv)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le

set_option maxHeartbeats 800000 in
/-- Euclidean shear straightening: given a smooth map `α : Euc2 → Euc4` with `α x₀ = (u₀, 0)`
and `snd ∘ α` having bijective derivative at `x₀`, constructs a compactly supported `C^∞`
diffeomorphism `H : Euc4 → Euc4` (supported in `closedBall u₀ δ_u ×ˢ closedBall 0 δ_w`, fixing
`{w = 0}` identically!) sending `α z` onto the flat fiber `{(u₀, w) | ‖w‖ < δ_w / 2}` for all `z`
in a ball `closedBall x₀ r_flat`! -/
theorem p1bStep3_euc4_flatFiber_straighten
    {u₀ x₀ : Euc2} {α : Euc2 → Euc4} {U_α : Set Euc2}
    (hUα_open : IsOpen U_α) (hx₀_U : x₀ ∈ U_α)
    (hα_cd : ContDiffOn ℝ ∞ α U_α)
    (hα_0 : α x₀ = euc2ProdToEuc4 (u₀, 0))
    (hβ_bij : Function.Bijective (fderiv ℝ (fun z => (euc4ToEuc2Prod (α z)).2) x₀))
    {δ_u η_max : ℝ} (hδu_pos : 0 < δ_u) (hη_pos : 0 < η_max) :
    ∃ (δ_w r_flat : ℝ) (H H_inv : Euc4 → Euc4),
      0 < δ_w ∧ δ_w ≤ η_max ∧ 0 < r_flat ∧
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H_inv ∧
      Function.LeftInverse H_inv H ∧ Function.RightInverse H_inv H ∧
      (∀ z : Euc4, δ_u ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∨ δ_w ≤ ‖(euc4ToEuc2Prod z).2‖ → H z = z) ∧
      (∀ u : Euc2, H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ z : Euc2, ‖z - x₀‖ ≤ r_flat →
        z ∈ U_α ∧ ∃ w : Euc2, ‖w‖ < δ_w / 2 ∧ H (α z) = euc2ProdToEuc4 (u₀, w)) := by
  classical
  let β : Euc2 → Euc2 := fun z => (euc4ToEuc2Prod (α z)).2
  let α₁ : Euc2 → Euc2 := fun z => (euc4ToEuc2Prod (α z)).1
  have hα_at : ContDiffAt ℝ ∞ α x₀ := hα_cd.contDiffAt (hUα_open.mem_nhds hx₀_U)
  have hβ_at : ContDiffAt ℝ ∞ β x₀ := euc4SndCLM.contDiff.contDiffAt.comp x₀ hα_at
  have hα₁_at : ContDiffAt ℝ ∞ α₁ x₀ := euc4FstCLM.contDiff.contDiffAt.comp x₀ hα_at
  have hβ_0 : β x₀ = 0 := by simp [β, hα_0, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hα₁_0 : α₁ x₀ = u₀ := by simp [α₁, hα_0, euc4ToEuc2Prod_euc2ProdToEuc4]
  let f' : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ β x₀)
    (LinearMap.ker_eq_bot.mpr hβ_bij.1) (LinearMap.range_eq_top.mpr hβ_bij.2)
  have hβ_strict : HasStrictFDerivAt β (f' : Euc2 →L[ℝ] Euc2) x₀ :=
    hβ_at.hasStrictFDerivAt_fderiv (by simp)
  let loc := hβ_strict.toOpenPartialHomeomorph β
  have hx₀_src : x₀ ∈ loc.source := hβ_strict.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc2) ∈ loc.target := by
    have hm := loc.map_source hx₀_src
    change β x₀ ∈ loc.target at hm
    rwa [hβ_0] at hm
  have hloc_symm_0 : loc.symm 0 = x₀ := by
    rw [← hβ_0]; exact loc.left_inv hx₀_src
  have hβ_cd_on : ContDiffOn ℝ ∞ β U_α := euc4SndCLM.contDiff.comp_contDiffOn hα_cd
  have hα₁_cd_on : ContDiffOn ℝ ∞ α₁ U_α := euc4FstCLM.contDiff.comp_contDiffOn hα_cd
  -- Open neighborhood of `x₀` inside `U_α ∩ loc.source` where `fderiv ℝ β z` stays bijective (Neumann ball around `f'`):
  let C_inv : ℝ := 1 + ‖(f'.symm : Euc2 →L[ℝ] Euc2)‖
  have hCinv_pos : 0 < C_inv := by positivity
  let U_bij : Set Euc2 := (U_α ∩ loc.source) ∩ (fderiv ℝ β) ⁻¹' Metric.ball (f' : Euc2 →L[ℝ] Euc2) (1 / (2 * C_inv))
  have hUbij_open : IsOpen U_bij :=
    ((hβ_cd_on.continuousOn_fderiv_of_isOpen hUα_open (by simp)).mono inter_subset_left).isOpen_inter_preimage
      (hUα_open.inter loc.open_source) Metric.isOpen_ball
  have hx₀_Ubij : x₀ ∈ U_bij := by
    refine ⟨⟨hx₀_U, hx₀_src⟩, ?_⟩
    change fderiv ℝ β x₀ ∈ Metric.ball (f' : Euc2 →L[ℝ] Euc2) (1 / (2 * C_inv))
    have hEq : fderiv ℝ β x₀ = (f' : Euc2 →L[ℝ] Euc2) := rfl
    rw [hEq]; exact Metric.mem_ball_self (by positivity)
  have hUbij_bij : ∀ z ∈ U_bij, Function.Bijective (fderiv ℝ β z) := by
    intro z hz
    have hdist : ‖fderiv ℝ β z - (f' : Euc2 →L[ℝ] Euc2)‖ < 1 / (2 * C_inv) :=
      mem_ball_iff_norm.mp hz.2
    have hinj : Function.Injective (fderiv ℝ β z).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : fderiv ℝ β z v = 0 := hv
      have hv_f : ‖v‖ ≤ C_inv * ‖f' v‖ := by
        have h1 : (f'.symm : Euc2 →L[ℝ] Euc2) (f' v) = v := f'.symm_apply_apply v
        have h2 := ContinuousLinearMap.le_opNorm (f'.symm : Euc2 →L[ℝ] Euc2) (f' v)
        rw [h1] at h2
        dsimp only [C_inv]; nlinarith [norm_nonneg (f' v)]
      have hsub : (fderiv ℝ β z - (f' : Euc2 →L[ℝ] Euc2)) v = -(f' v) := by
        simp [hv0]
      have h3 : ‖f' v‖ ≤ (1 / (2 * C_inv)) * ‖v‖ := by
        have h4 := ContinuousLinearMap.le_opNorm (fderiv ℝ β z - (f' : Euc2 →L[ℝ] Euc2)) v
        rw [hsub, norm_neg] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v))
      have h4 : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        have h5 : C_inv * ((1 / (2 * C_inv)) * ‖v‖) = (1 / 2 : ℝ) * ‖v‖ := by field_simp [hCinv_pos.ne']
        calc ‖v‖ ≤ C_inv * ‖f' v‖ := hv_f
          _ ≤ C_inv * ((1 / (2 * C_inv)) * ‖v‖) := mul_le_mul_of_nonneg_left h3 hCinv_pos.le
          _ = (1 / 2 : ℝ) * ‖v‖ := h5
      exact norm_eq_zero.mp (by linarith only [h4, norm_nonneg v])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let W_inv : Set Euc2 := loc.target ∩ loc.symm ⁻¹' U_bij
  have hWinv_open : IsOpen W_inv :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hUbij_open
  have h0_Winv : (0 : Euc2) ∈ W_inv := ⟨h0_tgt, by change loc.symm 0 ∈ U_bij; rw [hloc_symm_0]; exact hx₀_Ubij⟩
  let g_raw : Euc2 → Euc2 := fun w => α₁ (loc.symm w) - u₀
  have hg_cd_Winv : ∀ w ∈ W_inv, ContDiffAt ℝ ∞ g_raw w := by
    intro w hw
    rcases hw with ⟨hw_tgt, hw_Ubij⟩
    let z := loc.symm w
    have hβz : β z = w := loc.right_inv hw_tgt
    have hβz_at : ContDiffAt ℝ ∞ β z := hβ_cd_on.contDiffAt (hUα_open.mem_nhds hw_Ubij.1.1)
    have hbij_z := hUbij_bij z hw_Ubij
    let fz : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ β z)
      (LinearMap.ker_eq_bot.mpr hbij_z.1) (LinearMap.range_eq_top.mpr hbij_z.2)
    have hfz_strict : HasStrictFDerivAt β (fz : Euc2 →L[ℝ] Euc2) z :=
      hβz_at.hasStrictFDerivAt_fderiv (by simp)
    let loc_z := hfz_strict.toOpenPartialHomeomorph β
    have hloc_inv_cd : ContDiffAt ℝ ∞ loc_z.symm (β z) :=
      hβz_at.to_localInverse hfz_strict.hasFDerivAt (by simp)
    have hz_zsrc : z ∈ loc_z.source := hfz_strict.mem_toOpenPartialHomeomorph_source
    have hw_ztgt : w ∈ loc_z.target := by
      have hm := loc_z.map_source hz_zsrc; change β z ∈ loc_z.target at hm; rwa [hβz] at hm
    have hloc_inv_ev : loc.symm =ᶠ[𝓝 w] loc_z.symm := by
      have h2 : ∀ᶠ q in 𝓝 w, loc_z.symm q ∈ loc.source := by
        have hc : ContinuousAt loc_z.symm w := (hβz ▸ hloc_inv_cd).continuousAt
        have h0 : loc_z.symm w = z := by rw [← hβz]; exact loc_z.left_inv hz_zsrc
        exact hc.preimage_mem_nhds (loc.open_source.mem_nhds (h0.symm ▸ hw_Ubij.1.2))
      filter_upwards [loc_z.open_target.mem_nhds hw_ztgt, h2] with q hq1 hq2
      have h3 := loc.left_inv hq2
      have h4 : β (loc_z.symm q) = q := loc_z.right_inv hq1
      change loc.symm (β (loc_z.symm q)) = loc_z.symm q at h3
      rwa [h4] at h3
    have hsymm_cd_w : ContDiffAt ℝ ∞ loc.symm w := (hβz ▸ hloc_inv_cd).congr_of_eventuallyEq hloc_inv_ev
    have hα₁z_at : ContDiffAt ℝ ∞ α₁ (loc.symm w) := hα₁_cd_on.contDiffAt (hUα_open.mem_nhds hw_Ubij.1.1)
    exact (hα₁z_at.comp w hsymm_cd_w).sub contDiffAt_const
  have hg_cd_at : ContDiffAt ℝ ∞ g_raw 0 := hg_cd_Winv 0 h0_Winv
  have hg_0 : g_raw 0 = 0 := by simp [g_raw, hloc_symm_0, hα₁_0]
  obtain ⟨L_u, hLu_pos, hLu_bd⟩ := p1bStep3_bump2D_lip u₀ hδu_pos
  let eps_g : ℝ := min (1 / (4 * L_u)) (δ_u / 4)
  have heps_g_pos : 0 < eps_g := lt_min (by positivity) (by positivity)
  have hUg_mem : W_inv ∩ (g_raw ⁻¹' Metric.ball (0 : Euc2) eps_g) ∈ 𝓝 (0 : Euc2) :=
    Filter.inter_mem (hWinv_open.mem_nhds h0_Winv)
      (hg_cd_at.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hg_0]; exact mem_ball_self heps_g_pos)))
  obtain ⟨η_g, hηg_pos, hηg_sub⟩ := Metric.mem_nhds_iff.mp hUg_mem
  let δ_w : ℝ := min η_max (η_g / 2)
  have hδw_pos : 0 < δ_w := lt_min hη_pos (half_pos hηg_pos)
  have hδw_le_max : δ_w ≤ η_max := min_le_left _ _
  have hδw_lt_ηg : δ_w < η_g := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hηg_pos)
  let g_cut : Euc2 → Euc2 := fun w =>
    if ‖w‖ < δ_w then p1bStep3_bump2D 0 δ_w w • g_raw w else 0
  have hgcut_cd : ContDiff ℝ ∞ g_cut := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < δ_w
    · have hw_Ug : w ∈ Metric.ball (0 : Euc2) η_g := mem_ball_zero_iff.mpr (hw.trans hδw_lt_ηg)
      have hev : g_cut =ᶠ[𝓝 w] fun y => p1bStep3_bump2D 0 δ_w y • g_raw y := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
        dsimp only [g_cut]; rw [ite_eq_left hy]
      have hcd_raw : ContDiffAt ℝ ∞ g_raw w := hg_cd_Winv w (hηg_sub hw_Ug).1
      exact ((p1bStep3_bump2D_contDiff 0 δ_w).contDiffAt.smul hcd_raw).congr_of_eventuallyEq hev
    · push Not at hw
      have hgt : (3 / 4 : ℝ) * δ_w < ‖w‖ := by linarith
      have hev : g_cut =ᶠ[𝓝 w] fun _ => (0 : Euc2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        dsimp only [g_cut]; split_ifs with hy'
        · rw [p1bStep3_bump2D_eq_zero hδw_pos (by simpa [sub_zero] using (le_of_lt hy)), zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgcut_bd : ∀ w : Euc2, ‖g_cut w‖ ≤ 1 / (4 * L_u) := fun w => by
    dsimp only [g_cut]; split_ifs with hw
    · have hnorm_raw : ‖g_raw w‖ < eps_g := by
        have hm := (hηg_sub (mem_ball_zero_iff.mpr (hw.trans hδw_lt_ηg))).2
        simpa [mem_ball_zero_iff] using hm
      have hb := p1bStep3_bump2D_bounds 0 δ_w w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      have hle : ‖g_raw w‖ ≤ 1 / (4 * L_u) := hnorm_raw.le.trans (min_le_left _ _)
      nlinarith only [hb.1, hb.2, hle, norm_nonneg (g_raw w)]
    · rw [norm_zero]; positivity
  have hgcut_0 : g_cut 0 = 0 := by
    dsimp only [g_cut]; rw [norm_zero, ite_eq_left hδw_pos, hg_0, smul_zero]
  have hgcut_out : ∀ w : Euc2, δ_w ≤ ‖w‖ → g_cut w = 0 := fun w hw => by
    dsimp only [g_cut]; rw [ite_eq_right (not_lt.mpr hw)]
  let χu := p1bStep3_bump2D u₀ δ_u
  let H : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - χu (euc4ToEuc2Prod z).1 • g_cut (euc4ToEuc2Prod z).2,
      (euc4ToEuc2Prod z).2)
  have hH_cd : ContDiff ℝ ∞ H :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((euc4FstCLM.contDiff.sub
        (((p1bStep3_bump2D_contDiff u₀ δ_u).comp euc4FstCLM.contDiff).smul
          (hgcut_cd.comp euc4SndCLM.contDiff))).prodMk euc4SndCLM.contDiff)
  have hχu_lip : LipschitzWith ⟨L_u, hLu_pos.le⟩ χu :=
    lipschitzOnWith_univ.mp (convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (C := ⟨L_u, hLu_pos.le⟩)
      (fun x _ => ((p1bStep3_bump2D_contDiff u₀ δ_u).differentiable (by simp) x))
      (fun x _ => by exact_mod_cast hLu_bd x))
  have hslice_contr : ∀ w u₁ u₂ : Euc2,
      ‖χu u₁ • g_cut w - χu u₂ • g_cut w‖ ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ := fun w u₁ u₂ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |χu u₁ - χu u₂| ≤ L_u * ‖u₁ - u₂‖ := by
      have h := hχu_lip.dist_le_mul u₁ u₂
      rw [Real.dist_eq, dist_eq_norm] at h
      exact h
    have h2 : ‖g_cut w‖ ≤ 1 / (4 * L_u) := hgcut_bd w
    have h3 : L_u * (1 / (4 * L_u)) = 1 / 4 := by field_simp [hLu_pos.ne']
    calc |χu u₁ - χu u₂| * ‖g_cut w‖ ≤ (L_u * ‖u₁ - u₂‖) * (1 / (4 * L_u)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (L_u * (1 / (4 * L_u))) * ‖u₁ - u₂‖ := by ring
      _ = (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by rw [h3]
  have hH_bij : Function.Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      have hprod := congrArg euc4ToEuc2Prod hEq
      simp only [H, euc4ToEuc2Prod_euc2ProdToEuc4] at hprod
      rcases Prod.mk.inj hprod with ⟨huEq, hwEq⟩
      have hu_diff : (euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1 =
          χu (euc4ToEuc2Prod z₁).1 • g_cut (euc4ToEuc2Prod z₂).2 -
            χu (euc4ToEuc2Prod z₂).1 • g_cut (euc4ToEuc2Prod z₂).2 := by
        rw [hwEq] at huEq
        calc (euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1
            = ((euc4ToEuc2Prod z₁).1 - χu (euc4ToEuc2Prod z₁).1 • g_cut (euc4ToEuc2Prod z₂).2) -
              ((euc4ToEuc2Prod z₂).1 - χu (euc4ToEuc2Prod z₂).1 • g_cut (euc4ToEuc2Prod z₂).2) +
              (χu (euc4ToEuc2Prod z₁).1 • g_cut (euc4ToEuc2Prod z₂).2 -
                χu (euc4ToEuc2Prod z₂).1 • g_cut (euc4ToEuc2Prod z₂).2) := by abel
          _ = χu (euc4ToEuc2Prod z₁).1 • g_cut (euc4ToEuc2Prod z₂).2 -
              χu (euc4ToEuc2Prod z₂).1 • g_cut (euc4ToEuc2Prod z₂).2 := by rw [huEq, sub_self, zero_add]
      have hn : ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ ≤
          (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ :=
        calc ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖
            = ‖χu (euc4ToEuc2Prod z₁).1 • g_cut (euc4ToEuc2Prod z₂).2 -
                χu (euc4ToEuc2Prod z₂).1 • g_cut (euc4ToEuc2Prod z₂).2‖ := congrArg norm hu_diff
          _ ≤ (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1‖ :=
              hslice_contr (euc4ToEuc2Prod z₂).2 (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₂).1
      have hu0 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
        sub_eq_zero.mp (norm_eq_zero.mp
          (by linarith only [hn, norm_nonneg ((euc4ToEuc2Prod z₁).1 - (euc4ToEuc2Prod z₂).1)]))
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hu0 hwEq)
    · intro y
      let y₁ := (euc4ToEuc2Prod y).1
      let y₂ := (euc4ToEuc2Prod y).2
      let T : Euc2 → Euc2 := fun u => y₁ + χu u • g_cut y₂
      have hK_lt : (⟨1 / 4, by norm_num⟩ : NNReal) < 1 := by
        exact_mod_cast (by norm_num : (1 / 4 : ℝ) < 1)
      have hT_contr : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) T := by
        refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : T u₁ - T u₂ = χu u₁ • g_cut y₂ - χu u₂ • g_cut y₂ := by dsimp only [T]; abel
        rw [hsub]; exact hslice_contr y₂ u₁ u₂
      let u_fix : Euc2 := hT_contr.fixedPoint T
      have hfix : T u_fix = u_fix := hT_contr.fixedPoint_isFixedPt
      refine ⟨euc2ProdToEuc4 (u_fix, y₂), ?_⟩
      dsimp only [H]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have huf : u_fix - χu u_fix • g_cut y₂ = y₁ := sub_eq_of_eq_add (show u_fix = y₁ + χu u_fix • g_cut y₂ from hfix.symm)
      rw [huf, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_fderiv : ∀ z : Euc4, Function.Bijective (fderiv ℝ H z) := by
    intro z
    have hinj : Function.Injective (fderiv ℝ H z).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : fderiv ℝ H z v = 0 := hv
      have hH_diff : DifferentiableAt ℝ H z := hH_cd.differentiable (by simp) z
      have hsnd_eq : euc4SndCLM ∘ H = (euc4SndCLM : Euc4 → Euc2) := by
        funext q; change (euc4ToEuc2Prod (H q)).2 = (euc4ToEuc2Prod q).2
        simp [H, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv2 : (euc4ToEuc2Prod v).2 = 0 := by
        have h1 : HasFDerivAt (euc4SndCLM ∘ H) (euc4SndCLM.comp (fderiv ℝ H z)) z :=
          euc4SndCLM.hasFDerivAt.comp z hH_diff.hasFDerivAt
        rw [hsnd_eq] at h1
        have h2 := h1.unique euc4SndCLM.hasFDerivAt
        have h3 := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L v) h2
        change euc4SndCLM (fderiv ℝ H z v) = (euc4ToEuc2Prod v).2 at h3
        rw [hv0, map_zero] at h3
        exact h3.symm
      let u := (euc4ToEuc2Prod z).1
      let w := (euc4ToEuc2Prod z).2
      let v₁ := (euc4ToEuc2Prod v).1
      have hv_eq : v = euc2ProdToEuc4 (v₁, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
        exact congrArg euc2ProdToEuc4 (Prod.ext rfl hv2)
      let φ : Euc2 → Euc2 := fun q => q - χu q • g_cut w
      have hφ_comp : (fun q => euc4FstCLM (H (euc2ProdToEuc4 (q, w)))) = φ := by
        funext q; change (euc4ToEuc2Prod (H (euc2ProdToEuc4 (q, w)))).1 = q - χu q • g_cut w
        simp [H, euc4ToEuc2Prod_euc2ProdToEuc4]
      let emb : Euc2 → Euc4 := fun q => euc2ProdToEuc4 (q, w)
      have hemb_deriv : HasFDerivAt emb (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) u := by
        have h1 : emb = fun q => euc2ProdToEuc4CLM (q, w) := rfl
        rw [h1]
        have h2 : HasFDerivAt (fun q : Euc2 => (q, w)) (ContinuousLinearMap.inl ℝ Euc2 Euc2) u :=
          (hasFDerivAt_id u).prodMk (hasFDerivAt_const w u)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp u h2
      have hchain : HasFDerivAt φ
          (euc4FstCLM.comp ((fderiv ℝ H z).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)))) u := by
        rw [← hφ_comp]
        have hz_emb : emb u = z := euc2ProdToEuc4_euc4ToEuc2Prod z
        have hHz : HasFDerivAt H (fderiv ℝ H z) (emb u) := hz_emb.symm ▸ hH_diff.hasFDerivAt
        have hH_emb : HasFDerivAt (H ∘ emb)
            ((fderiv ℝ H z).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2))) u :=
          hHz.comp u hemb_deriv
        exact euc4FstCLM.hasFDerivAt.comp u hH_emb
      have hφ_direct : HasFDerivAt φ
          ((ContinuousLinearMap.id ℝ Euc2) - ((fderiv ℝ χu u).smulRight (g_cut w))) u := by
        have hχ : HasFDerivAt χu (fderiv ℝ χu u) u :=
          ((p1bStep3_bump2D_contDiff u₀ δ_u).differentiable (by simp) u).hasFDerivAt
        exact (hasFDerivAt_id u).sub (hχ.smul_const (g_cut w))
      have hL_eq := hchain.unique hφ_direct
      have hLv := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v₁) hL_eq
      have hlhs : (euc4FstCLM.comp ((fderiv ℝ H z).comp
          (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)))) v₁ = 0 := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        change euc4FstCLM ((fderiv ℝ H z) (euc2ProdToEuc4 (v₁, 0))) = 0
        rw [← hv_eq, show (fderiv ℝ H z) v = 0 from hv, map_zero]
      rw [hlhs] at hLv
      have hv1_eq : v₁ = (fderiv ℝ χu u v₁) • g_cut w := by
        have hsub : v₁ - (fderiv ℝ χu u v₁) • g_cut w = 0 := by
          simpa [ContinuousLinearMap.smulRight_apply] using hLv.symm
        exact sub_eq_zero.mp hsub
      have hn : ‖v₁‖ ≤ (1 / 4 : ℝ) * ‖v₁‖ := by
        calc ‖v₁‖ = ‖(fderiv ℝ χu u v₁) • g_cut w‖ := congrArg norm hv1_eq
          _ = ‖fderiv ℝ χu u v₁‖ * ‖g_cut w‖ := norm_smul _ _
          _ ≤ (‖fderiv ℝ χu u‖ * ‖v₁‖) * (1 / (4 * L_u)) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hgcut_bd w) (norm_nonneg _) (by positivity)
          _ ≤ (L_u * ‖v₁‖) * (1 / (4 * L_u)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hLu_bd u) (norm_nonneg _)) (by positivity)
          _ = (1 / 4 : ℝ) * ‖v₁‖ := by field_simp [hLu_pos.ne']
      have hv1_0 : v₁ = 0 := norm_eq_zero.mp (by linarith only [hn, norm_nonneg v₁])
      rw [hv_eq, hv1_0]; exact map_zero euc2ProdToEuc4CLM
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨H_inv, hHinv_cd, hH_left, hH_right⟩ := p1bStep3_contDiff_inv_of_bijective hH_cd hH_bij hH_fderiv
  -- Choose `r_flat > 0` so `z ∈ closedBall x₀ r_flat` implies `z ∈ U_α ∩ loc.source`, `‖β z‖ < δ_w / 2`, `‖α₁ z - u₀‖ ≤ δ_u / 2`:
  have hball_nhds : U_α ∩ loc.source ∩ (β ⁻¹' Metric.ball (0 : Euc2) (δ_w / 2)) ∩
      (α₁ ⁻¹' Metric.ball u₀ (δ_u / 2)) ∈ 𝓝 x₀ :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (hUα_open.mem_nhds hx₀_U) (loc.open_source.mem_nhds hx₀_src))
        (hβ_at.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [hβ_0]; exact mem_ball_self (half_pos hδw_pos)))))
      (hα₁_at.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hα₁_0]; exact mem_ball_self (half_pos hδu_pos))))
  obtain ⟨r_0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  refine ⟨δ_w, r_0 / 2, H, H_inv, hδw_pos, hδw_le_max, half_pos hr0_pos,
    hH_cd, hHinv_cd, hH_left, hH_right, ?_, ?_, ?_⟩
  · intro z hz
    dsimp only [H]
    rcases hz with hu | hw
    · have h0 : χu (euc4ToEuc2Prod z).1 = 0 :=
        p1bStep3_bump2D_eq_zero (c := u₀) (δ := δ_u) hδu_pos (u := (euc4ToEuc2Prod z).1)
          (by linarith only [hu, hδu_pos])
      rw [h0, zero_smul, sub_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
    · rw [hgcut_out _ hw, smul_zero, sub_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro u
    dsimp only [H]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hgcut_0, smul_zero, sub_zero]
  · intro z hz
    have hzb : z ∈ Metric.ball x₀ r_0 := mem_ball_iff_norm.mpr (by linarith only [hz, hr0_pos])
    rcases hr0_sub hzb with ⟨⟨⟨hzU, hz_src⟩, hzβ⟩, hzα₁⟩
    have hβ_half : ‖β z‖ < δ_w / 2 := mem_ball_zero_iff.mp hzβ
    have hα₁_half : ‖α₁ z - u₀‖ < δ_u / 2 := mem_ball_iff_norm.mp hzα₁
    refine ⟨hzU, β z, hβ_half, ?_⟩
    have hβ_lt : ‖β z‖ < δ_w := hβ_half.trans (half_lt_self hδw_pos)
    have hloc_inv : loc.symm (β z) = z := loc.left_inv hz_src
    have hgcut_eq : g_cut (β z) = α₁ z - u₀ := by
      dsimp only [g_cut]; rw [ite_eq_left hβ_lt,
        p1bStep3_bump2D_eq_one hδw_pos (by simpa [sub_zero] using hβ_half.le), one_smul]
      dsimp only [g_raw]; rw [hloc_inv]
    dsimp only [H, χu]
    change euc2ProdToEuc4 (α₁ z - p1bStep3_bump2D u₀ δ_u (α₁ z) • g_cut (β z), β z) = euc2ProdToEuc4 (u₀, β z)
    rw [p1bStep3_bump2D_eq_one hδu_pos hα₁_half.le, one_smul, hgcut_eq, sub_sub_cancel]

/-- **Manifold Flat-Fiber Straightening (`p1bStep3_transverse_flatFiber_straighten`)**:
Given an open embedding `(W_tube, F, inv_tube)` around `u₀ × {0}` in a 4-manifold `M`, a smooth
2D map `α_M : Euc2 → M` hitting `F (u₀, 0)` transversely at `x₀ ∈ OpenD2`, and an open target room
`O_supp ⊆ F '' W_tube` containing `F (u₀, 0)`, produces a compactly supported global
`SmoothDiffeo4D M` `Ψ_str` fixing `O_suppᶜ` AND `F (·, 0)` identically, and straightening
`α_M '' closedBall x₀ r_flat` into `{F (u₀, w) | ‖w‖ < δ_w / 2}`! -/
theorem p1bStep3_transverse_flatFiber_straighten
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W_tube : Set Euc4} {F : Euc4 → M} {inv_tube : M → Euc4}
    (hWt_open : IsOpen W_tube) (hFWt_open : IsOpen (F '' W_tube))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W_tube)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (F '' W_tube))
    (hleft : ∀ z ∈ W_tube, inv_tube (F z) = z)
    (hright : ∀ y ∈ F '' W_tube, F (inv_tube y) = y)
    {u₀ x₀ : Euc2} (hu₀_W : euc2ProdToEuc4 (u₀, 0) ∈ W_tube)
    {α_M : Euc2 → M} (hα_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α_M)
    (hα_eq : α_M x₀ = F (euc2ProdToEuc4 (u₀, 0)))
    (hα_transv : IsManifoldTransverseAt 4 (fun u => F (euc2ProdToEuc4 (u, 0))) α_M u₀ x₀)
    {O_supp : Set M} (hO_open : IsOpen O_supp) (hO_mem : F (euc2ProdToEuc4 (u₀, 0)) ∈ O_supp) :
    ∃ (δ_u δ_w r_flat : ℝ) (Ψ_str : SmoothDiffeo4D M),
      0 < δ_u ∧ 0 < δ_w ∧ 0 < r_flat ∧
      (∀ u w : Euc2, ‖u - u₀‖ ≤ δ_u → ‖w‖ ≤ δ_w →
        euc2ProdToEuc4 (u, w) ∈ W_tube ∧ F (euc2ProdToEuc4 (u, w)) ∈ O_supp) ∧
      (∀ y : M, y ∉ F '' (euc2ProdToEuc4 '' (Metric.closedBall u₀ δ_u ×ˢ Metric.closedBall (0 : Euc2) δ_w)) →
        Ψ_str y = y) ∧
      (∀ y : M, y ∉ O_supp → Ψ_str y = y) ∧
      (∀ u : Euc2, euc2ProdToEuc4 (u, 0) ∈ W_tube → Ψ_str (F (euc2ProdToEuc4 (u, 0))) = F (euc2ProdToEuc4 (u, 0))) ∧
      (∀ z : Euc2, ‖z - x₀‖ ≤ r_flat →
        ∃ w : Euc2, ‖w‖ < δ_w / 2 ∧ Ψ_str (α_M z) = F (euc2ProdToEuc4 (u₀, w))) := by
  classical
  -- Step 1: Choose box `closedBall u₀ δ_u ×ˢ closedBall 0 η_max ⊆ W_tube ∩ F⁻¹(O_supp)`.
  have hW_O_open : IsOpen (W_tube ∩ F ⁻¹' O_supp) :=
    hF_cd.continuousOn.isOpen_inter_preimage hWt_open hO_open
  obtain ⟨r_box, hrbox_pos, hrbox_sub⟩ :=
    Metric.isOpen_iff.mp hW_O_open _ ⟨hu₀_W, hO_mem⟩
  let δ_u : ℝ := r_box / 4
  let η_max : ℝ := r_box / 4
  have hδu_pos : 0 < δ_u := by positivity
  have hη_pos : 0 < η_max := by positivity
  have hbox_in : ∀ u w : Euc2, ‖u - u₀‖ ≤ δ_u → ‖w‖ ≤ η_max →
      euc2ProdToEuc4 (u, w) ∈ W_tube ∧ F (euc2ProdToEuc4 (u, w)) ∈ O_supp := by
    intro u w hu hw
    apply hrbox_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le u w u₀ 0
    rw [sub_zero] at hn
    dsimp only [δ_u, η_max] at hu hw
    linarith only [hn, hu, hw, hrbox_pos]
  -- Step 2: Pull `α_M` back to `α := inv_tube ∘ α_M` on `U_α := α_M ⁻¹' (F '' W_tube)`, verify `β = snd ∘ α` has bijective `fderiv` at `x₀`.
  let U_α : Set Euc2 := α_M ⁻¹' (F '' W_tube)
  have hUα_open : IsOpen U_α := hFWt_open.preimage hα_cd.continuous
  have hx₀_U : x₀ ∈ U_α := by
    change α_M x₀ ∈ F '' W_tube; rw [hα_eq]; exact ⟨euc2ProdToEuc4 (u₀, 0), hu₀_W, rfl⟩
  let α : Euc2 → Euc4 := inv_tube ∘ α_M
  have hα_cd_on : ContDiffOn ℝ ∞ α U_α := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α U_α :=
      hinv_cd.comp hα_cd.contMDiffOn (fun z hz => hz)
    rwa [contMDiffOn_iff_contDiffOn] at h1
  have hα_0 : α x₀ = euc2ProdToEuc4 (u₀, 0) := by
    dsimp only [α, Function.comp_apply]; rw [hα_eq, hleft _ hu₀_W]
  -- Transversality of `F(·, 0)` and `α_M` at `(u₀, x₀)` implies `fderiv (snd ∘ α) x₀` is surjective (hence bijective on `Euc2`!).
  have hβ_bij : Function.Bijective (fderiv ℝ (fun z => (euc4ToEuc2Prod (α z)).2) x₀) := by
    let p₀ : M := F (euc2ProdToEuc4 (u₀, 0))
    let ch := chartAt Euc4 p₀
    have hp₀_src : p₀ ∈ ch.source := mem_chart_source Euc4 p₀
    let ψ : Euc4 → Euc4 := inv_tube ∘ ch.symm
    have hψ_at : DifferentiableAt ℝ ψ (ch p₀) := by
      have hch_symm_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch.symm (ch p₀) :=
        (contMDiffOn_chart_symm (x := p₀)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hp₀_src))
      have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (ch.symm (ch p₀)) := by
        rw [ch.left_inv hp₀_src]
        exact hinv_cd.contMDiffAt (hFWt_open.mem_nhds ⟨_, hu₀_W, rfl⟩)
      have hcomp : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ (ch p₀) :=
        hinv_at.comp (ch p₀) hch_symm_cd
      exact hcomp.contDiffAt.differentiableAt (by simp)
    have htr : LinearMap.range (fderiv ℝ (ch ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (ch ∘ α_M) x₀).toLinearMap = ⊤ :=
      hα_transv hα_eq.symm
    have hF_core_at : DifferentiableAt ℝ (ch ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀ := by
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch p₀ :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds hp₀_src)
      have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F (euc2ProdToEuc4 (u₀, 0)) :=
        hF_cd.contMDiffAt (hWt_open.mem_nhds hu₀_W)
      have h0 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u => euc2ProdToEuc4 (u, 0)) u₀ :=
        ((euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)))).contMDiff.contMDiffAt
      exact ((hch_at.comp _ hF_at).comp u₀ h0).contDiffAt.differentiableAt (by simp)
    have hαM_at : DifferentiableAt ℝ (ch ∘ α_M) x₀ := by
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (α_M x₀) := by
        rw [hα_eq]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds hp₀_src)
      exact (hch_at.comp x₀ hα_cd.contMDiffAt).contDiffAt.differentiableAt (by simp)
    have hψ_F : (ψ ∘ (ch ∘ fun u => F (euc2ProdToEuc4 (u, 0)))) =ᶠ[𝓝 u₀]
        fun u => euc2ProdToEuc4 (u, 0) := by
      have hO : IsOpen ((fun u => euc2ProdToEuc4 (u, 0)) ⁻¹' (W_tube ∩ F ⁻¹' ch.source)) :=
        (hF_cd.continuousOn.isOpen_inter_preimage hWt_open ch.open_source).preimage
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
      filter_upwards [hO.mem_nhds ⟨hu₀_W, hp₀_src⟩] with u ⟨huW, huCh⟩
      dsimp only [ψ, Function.comp_apply]
      rw [ch.left_inv huCh, hleft _ huW]
    have hψ_α : (ψ ∘ (ch ∘ α_M)) =ᶠ[𝓝 x₀] α := by
      have hx_ch : x₀ ∈ α_M ⁻¹' ch.source := by change α_M x₀ ∈ ch.source; rw [hα_eq]; exact hp₀_src
      filter_upwards [(ch.open_source.preimage hα_cd.continuous).mem_nhds hx_ch] with z hz
      dsimp only [ψ, α, Function.comp_apply]; rw [ch.left_inv hz]
    have hsurj : Function.Surjective (fderiv ℝ (fun z => (euc4ToEuc2Prod (α z)).2) x₀).toLinearMap := by
      intro w_tgt
      let z_tgt : Euc4 := euc2ProdToEuc4 (0, w_tgt)
      -- `fderiv ℝ (ch ∘ F) (u₀, 0)` pushes `z_tgt` to `v ∈ Euc4`, which decomposes via `htr`!
      have hchF_at : DifferentiableAt ℝ (ch ∘ F) (euc2ProdToEuc4 (u₀, 0)) := by
        have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch p₀ :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds hp₀_src)
        exact (hch_at.comp _ (hF_cd.contMDiffAt (hWt_open.mem_nhds hu₀_W))).contDiffAt.differentiableAt (by simp)
      let v : Euc4 := fderiv ℝ (ch ∘ F) (euc2ProdToEuc4 (u₀, 0)) z_tgt
      have hψ_chF : (ψ ∘ (ch ∘ F)) =ᶠ[𝓝 (euc2ProdToEuc4 (u₀, 0))] id := by
        filter_upwards [(hF_cd.continuousOn.isOpen_inter_preimage hWt_open ch.open_source).mem_nhds ⟨hu₀_W, hp₀_src⟩]
          with q ⟨hqW, hqCh⟩
        dsimp only [ψ, Function.comp_apply, id]; rw [ch.left_inv hqCh, hleft _ hqW]
      have hψv : fderiv ℝ ψ (ch p₀) v = z_tgt := by
        have h1 := fderiv_comp (euc2ProdToEuc4 (u₀, 0)) hψ_at hchF_at
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L z_tgt) h1
        rw [hψ_chF.fderiv_eq, fderiv_id] at h2
        simpa [v, ContinuousLinearMap.comp_apply] using h2.symm
      have hv_mem : v ∈ LinearMap.range (fderiv ℝ (ch ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (ch ∘ α_M) x₀).toLinearMap := by rw [htr]; trivial
      rcases Submodule.mem_sup.mp hv_mem with ⟨_, ⟨du, rfl⟩, _, ⟨dz, rfl⟩, hsum⟩
      refine ⟨dz, ?_⟩
      have hψ_du : fderiv ℝ ψ (ch p₀) (fderiv ℝ (ch ∘ fun u => F (euc2ProdToEuc4 (u, 0))) u₀ du) =
          euc2ProdToEuc4 (du, 0) := by
        have h1 := fderiv_comp u₀ hψ_at hF_core_at
        have h2 := congrArg (fun L : Euc2 →L[ℝ] Euc4 => L du) h1
        rw [hψ_F.fderiv_eq] at h2
        have h3 : HasFDerivAt (fun u : Euc2 => euc2ProdToEuc4 (u, 0))
            (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) u₀ :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const 0 u₀))
        rw [h3.fderiv] at h2
        simpa [p₀, euc2ProdToEuc4CLM, ContinuousLinearMap.comp_apply] using h2.symm
      have hψ_dz : fderiv ℝ ψ (ch p₀) (fderiv ℝ (ch ∘ α_M) x₀ dz) = fderiv ℝ α x₀ dz := by
        have h1 : DifferentiableAt ℝ ψ ((ch ∘ α_M) x₀) := by
          change DifferentiableAt ℝ ψ (ch (α_M x₀)); rw [hα_eq]; exact hψ_at
        have h2 := fderiv_comp x₀ h1 hαM_at
        have h3 := congrArg (fun L : Euc2 →L[ℝ] Euc4 => L dz) h2
        rw [hψ_α.fderiv_eq] at h3
        simpa [hα_eq, ContinuousLinearMap.comp_apply] using h3.symm
      have hα_dz_snd : euc4SndCLM (fderiv ℝ α x₀ dz) = w_tgt := by
        have h1 := congrArg (fun q => euc4SndCLM (fderiv ℝ ψ (ch p₀) q)) hsum
        simp only [map_add, ContinuousLinearMap.coe_coe] at h1
        rw [hψv, hψ_du, hψ_dz] at h1
        have hs1 : euc4SndCLM (euc2ProdToEuc4 (du, 0)) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (du, 0))).2 = 0
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs2 : euc4SndCLM z_tgt = w_tgt := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w_tgt))).2 = w_tgt
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hs1, zero_add, hs2] at h1; exact h1
      have hcomp_snd : fderiv ℝ (fun z => (euc4ToEuc2Prod (α z)).2) x₀ =
          euc4SndCLM.comp (fderiv ℝ α x₀) :=
        (euc4SndCLM.hasFDerivAt.comp x₀
          ((hα_cd_on.contDiffAt (hUα_open.mem_nhds hx₀_U)).differentiableAt (by simp)).hasFDerivAt).fderiv
      change (fderiv ℝ (fun z => (euc4ToEuc2Prod (α z)).2) x₀) dz = w_tgt
      rw [hcomp_snd, ContinuousLinearMap.comp_apply]; exact hα_dz_snd
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- Step 3: Apply Euclidean flat-fiber straightening `p1bStep3_euc4_flatFiber_straighten` and lift via `SmoothDiffeo4D.ofOpenEmb`!
  obtain ⟨δ_w, r_flat, H, H_inv, hδw_pos, hδw_le, hrflat_pos, hH_cd, hHinv_cd,
      hH_left, hH_right, hH_out, hH_core, hH_flat⟩ :=
    p1bStep3_euc4_flatFiber_straighten hUα_open hx₀_U hα_cd_on hα_0 hβ_bij hδu_pos hη_pos
  let K_box : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall u₀ δ_u ×ˢ Metric.closedBall (0 : Euc2) δ_w)
  have hKbox_cpt : IsCompact K_box :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hKbox_sub_W : K_box ⊆ W_tube := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact (hbox_in u w (mem_closedBall_iff_norm.mp hu) ((mem_closedBall_zero_iff.mp hw).trans hδw_le)).1
  have hH_id_K : ∀ z : Euc4, z ∉ K_box → H z = z := fun z hz => by
    apply hH_out z
    by_contra hlt; push Not at hlt
    exact hz ⟨euc4ToEuc2Prod z, ⟨mem_closedBall_iff_norm.mpr hlt.1.le, mem_closedBall_zero_iff.mpr hlt.2.le⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  obtain ⟨Ψ_str, hΨ_on, _, hΨ_out_K⟩ := SmoothDiffeo4D.ofOpenEmb hWt_open hKbox_cpt hKbox_sub_W
    hFWt_open hF_cd hinv_cd hleft hright H H_inv hH_cd hHinv_cd hH_left hH_right hH_id_K
  refine ⟨δ_u, δ_w, r_flat, Ψ_str, hδu_pos, hδw_pos, hrflat_pos,
    fun u w hu hw => hbox_in u w hu (hw.trans hδw_le),
    hΨ_out_K, ?_, ?_, ?_⟩
  · intro y hyO
    apply hΨ_out_K
    rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
    exact hyO (hbox_in u w (mem_closedBall_iff_norm.mp hu) ((mem_closedBall_zero_iff.mp hw).trans hδw_le)).2
  · intro u huW
    rw [hΨ_on _ huW, hH_core u]
  · intro z hz
    obtain ⟨hzU, w, hw, hHα⟩ := hH_flat z hz
    have hα_in_W : α z ∈ W_tube := by
      rcases hzU with ⟨q, hqW, hqEq⟩
      dsimp only [α, Function.comp_apply]; rw [← hqEq, hleft _ hqW]; exact hqW
    have hFα : F (α z) = α_M z := hright (α_M z) hzU
    refine ⟨w, hw, ?_⟩
    rw [← hFα, hΨ_on _ hα_in_W, hHα]

end FlatFiberStraightening

/-! ## Section 2 — Basis Disjointness & Simultaneous Stage-Cap Collar Standardization -/

section StageCapStandardization

/-- The `2g` basis boundaries `(basisA j, basisB j)` of any `SmoothModelSurfaceStage4D b`
are globally pairwise disjoint! -/
lemma p1bStep3_torusBasis_pw_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    Pairwise fun a₁ a₂ : Fin S.toThickened.genus × Bool =>
      Disjoint
        (Set.range (if a₁.2 then S.toThickened.basisB a₁.1 else S.toThickened.basisA a₁.1).map)
        (Set.range (if a₂.2 then S.toThickened.basisB a₂.1 else S.toThickened.basisA a₂.1).map) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj
    have hs : s₁ ≠ s₂ := fun h => hne (by subst h; rfl)
    have hbe : ‖torusBaseE0‖ = 1 := by
      have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
      nlinarith only [hsq, norm_nonneg torusBaseE0]
    have hinv_v : ∀ (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ = 1 →
        torusThickInvV (torusThickMap θ φ v) = v := fun θ φ v hθ hφ hv => by
      have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le
      have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le
      have hp0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_le.mp hv0).1]
      have hp1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_le.mp hv1).1]
      have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
        unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ, mul_one]
      have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
        unfold torusThickMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ, mul_one]
      unfold torusThickInvV; rw [hn1, hn2]
      ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hAB : ∀ j : Fin S.toThickened.genus,
        Disjoint (Set.range (S.toThickened.basisA j).map) (Set.range (S.toThickened.basisB j).map) := fun j => by
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
      rw [S.basisA_eq j p₁, S.basisB_eq j p₂] at hEq
      have hmA : torusBasisAMap p₁ ∈ modelPuncturedTorus4D := by
        unfold torusBasisAMap modelPuncturedTorus4D
        refine ⟨((⟨p₁.1.1.1, p₁.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0])⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 1) torusBaseE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, hbe])⟩), ?_, rfl⟩
        refine ⟨?_, trivial⟩
        change (1 / 16 : ℝ) ≤ ‖(p₁.1.1 : Euc2) - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
        have hw0 : |(p₁.1.2 : Euc2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.1.2.1 0).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
        have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 0) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_d2], by linarith [(abs_le.mp hw0).2, Real.pi_gt_d2]⟩
        have hsq : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
          rw [euc2_norm_sq_expand]
          simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, add_zero]
          nlinarith [sq_nonneg (Real.sin ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 0))]
        nlinarith [sq_nonneg ‖(p₁.1.1 : Euc2) - torusBaseE0‖]
      have hmB : torusBasisBMap p₂ ∈ modelPuncturedTorus4D := by
        unfold torusBasisBMap modelPuncturedTorus4D
        refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 0) torusAntiE0,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0])⟩,
          ⟨p₂.1.1.1, p₂.2⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 1) torusAntiE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0])⟩), ?_, rfl⟩
        refine ⟨?_, trivial⟩
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖(p₂.1.1 : Euc2) - torusBaseE0‖ ^ 2
        have hw0 : |(p₂.1.2 : Euc2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.1.2.1 0).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
        have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 0) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_d2], by linarith [(abs_le.mp hw0).2, Real.pi_gt_d2]⟩
        have hsq : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
          rw [euc2_norm_sq_expand]
          simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, add_zero]
          nlinarith [sq_nonneg (Real.sin ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 0))]
        nlinarith [sq_nonneg ‖(p₂.1.1 : Euc2) - torusBaseE0‖]
      have hzEq := S.injOn_torus j hmB hmA hEq
      have hvEq := congrArg (fun z => (torusThickInvV z) 0) hzEq
      have hvA : (torusThickInvV (torusBasisAMap p₁)) 0 = Real.cos ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 1) := by
        unfold torusBasisAMap
        rw [hinv_v _ _ _ (mem_sphere_zero_iff_norm.mp p₁.2)
          (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0]) (by rw [norm_rotAngle2D, hbe])]
        simp [rotAngle2D, torusBaseE0]
      have hvB : (torusThickInvV (torusBasisBMap p₂)) 0 = -Real.cos ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 1) := by
        unfold torusBasisBMap
        rw [hinv_v _ _ _ (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p₂.2) (by rw [norm_rotAngle2D, v2Asm_norm_torusAntiE0])]
        simp [rotAngle2D, torusAntiE0]
      rw [hvA, hvB] at hvEq
      have hw1 : |(p₁.1.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.1.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
      have hw2 : |(p₂.1.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.1.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
      have hc1 : 0 < Real.cos ((1 / 8 : ℝ) * (p₁.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hw1).1, Real.pi_gt_d2], by linarith [(abs_le.mp hw1).2, Real.pi_gt_d2]⟩
      have hc2 : 0 < Real.cos ((1 / 8 : ℝ) * (p₂.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hw2).1, Real.pi_gt_d2], by linarith [(abs_le.mp hw2).2, Real.pi_gt_d2]⟩
      linarith
    cases s₁ <;> cases s₂
    · exact (hs rfl).elim
    · exact hAB j₁
    · exact (hAB j₁).symm
    · exact (hs rfl).elim
  · have hsub : ∀ (j : Fin S.toThickened.genus) (s : Bool),
        Set.range (if s then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆
          S.torusMap j '' modelPuncturedTorus4D := fun j s => by
      cases s
      · exact (S.basisA_subset_bdry j).trans sdiff_subset
      · exact (S.basisB_subset_bdry j).trans sdiff_subset
    exact (S.torus_pw_disjoint hj).mono (hsub j₁ s₁) (hsub j₂ s₂)

/-- Helper: boundary of `(S, j, s)` lies inside `S.toThickened.thickening \ range b.map`. -/
lemma p1bStep3_torusBasis_subset_thickening_sdiff_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (s : Bool) :
    Set.range (if s then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆
      S.toThickened.thickening \ Set.range b.map := by
  have htor : Set.range (if s then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆
      S.torusMap j '' modelPuncturedTorus4D := by
    cases s
    · exact (S.basisA_subset_bdry j).trans sdiff_subset
    · exact (S.basisB_subset_bdry j).trans sdiff_subset
  intro x hx
  refine ⟨?_, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) (htor hx)⟩
  rw [S.thickening_eq]
  exact Or.inr (mem_iUnion.mpr ⟨j, htor hx⟩)

/-- **Simultaneous Exterior Collar Standardization (`p1bStep3_standardize_stage_caps`)**:
Given `S : SmoothModelSurfaceStage4D b` and `2g` handle caps `C (j, s)` inside an open room
`V_room` (disjoint from `K`, containing `S.thickening \ range b.map` and every `(C a).openInt`),
plus any closed obstacle `Z_ext` disjoint from every basis boundary `range (basis j s).map`,
simultaneously standardizes all `2g` caps via `exists_cap_standardized_extCollar_ST` inside
pairwise-disjoint collar neighborhoods `V_col a ⊆ V_room \ Z_ext` so that:
- `C_std a` agrees identically with `C a` on `{‖p.1‖ ≤ 1 - δ a}` and matches the exact exterior
  collar `S.torusMap j ∘ extBasisModel4D s ∘ collarLinMap (Λ a)` on `{1 - δ a / 4 ≤ ‖p.1‖}`,
- `C_std a`'s collar band `{1 - δ a ≤ ‖p.1‖}` avoids `Z_ext`, ALL other `(C_std b).framing` (`b ≠ a`),
  and `(C a).framing '' {‖p.1‖ < 1 - δ a}` (ZERO new self- or mutual intersections anywhere!),
- ALL core double points (self and mutual!) and ALL core intersections with `Z_ext` occur strictly
  inside `{‖u‖ < 1 - δ a}` and coincide identically with those of `C`! -/
theorem p1bStep3_standardize_stage_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C : ∀ a : Fin S.toThickened.genus × Bool,
      SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1))
    (hC_disj : ∀ a, Disjoint ((C a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_room : Set M) (hV_open : IsOpen V_room) (hV_K : Disjoint V_room K)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    (hV_C : ∀ a, (C a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    (Z_ext : Set M) (hZ_closed : IsClosed Z_ext)
    (hZ_bdy : ∀ a : Fin S.toThickened.genus × Bool,
      Disjoint Z_ext (Set.range (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1).map)) :
    ∃ (C_std : ∀ a : Fin S.toThickened.genus × Bool,
        SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1))
      (δ Λ : Fin S.toThickened.genus × Bool → ℝ),
      (∀ a, 0 < δ a ∧ δ a ≤ 1 / 8 ∧ 0 < Λ a ∧ Λ a ≤ 1 / 2) ∧
      (∀ a (p : StandardHandle), ‖(p.1 : Euc2)‖ ≤ 1 - δ a →
        (C_std a).disc.framing p = (C a).disc.framing p) ∧
      (∀ a (p : StandardHandle), 1 - δ a / 4 ≤ ‖(p.1 : Euc2)‖ →
        (C_std a).disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap (Λ a) (handleToEuc4 p)))) ∧
      (∀ a, (C_std a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room) ∧
      (∀ a, Disjoint ((C_std a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening) ∧
      (∀ a, Disjoint ((C_std a).disc.framing '' {p : StandardHandle | 1 - δ a ≤ ‖(p.1 : Euc2)‖}) Z_ext) ∧
      (∀ a b', a ≠ b' →
        Disjoint ((C_std a).disc.framing '' {p : StandardHandle | 1 - δ a ≤ ‖(p.1 : Euc2)‖})
          (Set.range (C_std b').disc.framing)) ∧
      (∀ a (x y : ClosedD2), x ≠ y →
        ((C_std a).disc.core x = (C_std a).disc.core y ↔ (C a).disc.core x = (C a).disc.core y)) ∧
      (∀ a (x y : ClosedD2), x ≠ y → (C a).disc.core x = (C a).disc.core y →
        ‖(x : Euc2)‖ < 1 - δ a ∧ ‖(y : Euc2)‖ < 1 - δ a) ∧
      (∀ a b', a ≠ b' → ∀ x y : ClosedD2, (C_std a).disc.core x = (C_std b').disc.core y →
        ‖(x : Euc2)‖ < 1 - δ a ∧ ‖(y : Euc2)‖ < 1 - δ b' ∧
        (C_std a).disc.core x = (C a).disc.core x ∧
        (C_std b').disc.core y = (C b').disc.core y) ∧
      (∀ a (x : ClosedD2), (C_std a).disc.core x ∈ Z_ext →
        ‖(x : Euc2)‖ < 1 - δ a ∧ (C_std a).disc.core x = (C a).disc.core x) := by
  classical
  let Idx := Fin S.toThickened.genus × Bool
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let bdy (a : Idx) : Set M :=
    Set.range (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1).map
  have hbdy_cpt : ∀ a, IsCompact (bdy a) := fun a =>
    isCompact_range (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1).isEmbedding.continuous
  have hbdy_sub : ∀ a, bdy a ⊆ V_room ∩ Z_extᶜ := fun a x hx =>
    ⟨hV_S (p1bStep3_torusBasis_subset_thickening_sdiff_bdy S a.1 a.2 hx),
     Set.disjoint_right.mp (hZ_bdy a) hx⟩
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  obtain ⟨V_col_fin, hVcolf_open, hVcolf_bdy, hVcolf_sub, hVcolf_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact (fun i => bdy (eIdx i)) (V_room ∩ Z_extᶜ)
      (hV_open.inter hZ_closed.isOpen_compl) (fun i => hbdy_cpt (eIdx i))
      (fun i => hbdy_sub (eIdx i)) (fun i₁ i₂ hne => p1bStep3_torusBasis_pw_disjoint S (eIdx.injective.ne hne))
  let V_col : Idx → Set M := fun a => V_col_fin (eIdx.symm a)
  have hVcol_open : ∀ a, IsOpen (V_col a) := fun a => hVcolf_open (eIdx.symm a)
  have hVcol_bdy : ∀ a, bdy a ⊆ V_col a := fun a => by
    have h := hVcolf_bdy (eIdx.symm a); rwa [eIdx.apply_symm_apply] at h
  have hVcol_sub : ∀ a, V_col a ⊆ V_room ∩ Z_extᶜ := fun a => hVcolf_sub (eIdx.symm a)
  have hVcol_pw : Pairwise fun a₁ a₂ => Disjoint (V_col a₁) (V_col a₂) := fun a₁ a₂ hne =>
    hVcolf_pw (eIdx.symm.injective.ne hne)
  -- For each `a`, `A_avoid a := Z_ext ∪ ⋃ b' ≠ a, range (C b').framing` is closed and disjoint from `bdy a`!
  have hC_disj_other_bdy : ∀ a b', a ≠ b' → Disjoint (Set.range (C b').disc.framing) (bdy a) := by
    intro a b' hab
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ha
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hC_disj b') ⟨p, hp, rfl⟩
        ((p1bStep3_torusBasis_subset_thickening_sdiff_bdy S a.1 a.2 ha).1)
    · have hpn : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
      exact Set.disjoint_left.mp (p1bStep3_torusBasis_pw_disjoint S hab) ha ⟨q, ((C b').disc.agrees_boundary q).symm⟩
  let A_av (a : Idx) : Set M := Z_ext ∪ ⋃ b' : {b' : Idx // b' ≠ a}, Set.range (C b'.1).disc.framing
  have hAav_cl : ∀ a, IsClosed (A_av a) := fun a =>
    hZ_closed.union (isClosed_iUnion_of_finite fun b' => (isCompact_range (C b'.1).disc.framing.continuous).isClosed)
  have hAav_disj : ∀ a, Disjoint (A_av a) (bdy a) := fun a =>
    Disjoint.union_left (hZ_bdy a) (disjoint_iUnion_left.mpr fun ⟨b', hba⟩ => hC_disj_other_bdy a b' hba.symm)
  -- Shrink `V_col a` to avoid `A_av a` as well so `V_col' a` is disjoint from `A_av a` and `V_col' b'` (`b' ≠ a`)!
  let V_c (a : Idx) : Set M := V_col a ∩ (A_av a)ᶜ
  have hVc_open : ∀ a, IsOpen (V_c a) := fun a => (hVcol_open a).inter (hAav_cl a).isOpen_compl
  have hVc_bdy : ∀ a, bdy a ⊆ V_c a := fun a x hx =>
    ⟨hVcol_bdy a hx, Set.disjoint_right.mp (hAav_disj a) hx⟩
  have hVc_Vroom : ∀ a, V_c a ⊆ V_room := fun a =>
    inter_subset_left.trans ((hVcol_sub a).trans inter_subset_left)
  have hVc_K : ∀ a, Disjoint (V_c a) K := fun a => hV_K.mono_left (hVc_Vroom a)
  have hex : ∀ a : Idx,
      ∃ (D_std : SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1))
        (δ Λ : ℝ),
        0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
        (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ → D_std.disc.framing p = (C a).disc.framing p) ∧
        (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
          D_std.disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap Λ (handleToEuc4 p)))) ∧
        Set.range D_std.disc.framing ⊆ Set.range (C a).disc.framing ∪ V_c a ∧
        D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          ((C a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
            (V_c a \ S.toThickened.thickening) ∧
        Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖}) (A_av a) ∧
        Disjoint (D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖})
          ((C a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ}) ∧
        (∀ x y : ClosedD2, x ≠ y → (D_std.disc.core x = D_std.disc.core y ↔ (C a).disc.core x = (C a).disc.core y)) ∧
        (∀ x y : ClosedD2, x ≠ y → (C a).disc.core x = (C a).disc.core y →
          ‖(x : Euc2)‖ < 1 - δ ∧ ‖(y : Euc2)‖ < 1 - δ) ∧
        D_std.disc.framing '' {p : StandardHandle | 1 - δ ≤ ‖(p.1 : Euc2)‖} ⊆ V_c a := by
    intro a
    -- Also pass `A_av_ext a := A_av a ∪ (V_c a)ᶜ`? No, `exists_cap_standardized_extCollar_ST` guarantees `range ⊆ range C ∪ V_c`,
    -- wait: to guarantee the collar band `{1 - δ ≤ ‖p.1‖}` is INSIDE `V_c a`, just add `(V_c a)ᶜ` to `A_avoid`!
    let A_full : Set M := A_av a ∪ (V_c a)ᶜ
    have hAfull_cl : IsClosed A_full := (hAav_cl a).union (hVc_open a).isClosed_compl
    have hAfull_disj : Disjoint A_full (bdy a) :=
      Disjoint.union_left (hAav_disj a) (disjoint_compl_left.mono_right (hVc_bdy a))
    have hbdy_eq : ∀ p : attachingRegion,
        (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1).map p =
          S.torusMap a.1 (if a.2 then torusBasisBMap p else torusBasisAMap p) := fun p => by
      cases hs : a.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact S.basisA_eq a.1 p
      · simp only [↓reduceIte]; exact S.basisB_eq a.1 p
    obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, h_in, h_col, h_rng, h_open, h_av, h_disj_in, _, h_dp_iff, h_dp_lt, _, _⟩ :=
      exists_cap_standardized_extCollar_ST S a.1 a.2 (C a) hbdy_eq (hC_disj a)
        (V_c a) (hVc_open a) (hVc_bdy a) (hVc_K a) A_full hAfull_cl hAfull_disj
    refine ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, h_in, h_col, h_rng, h_open,
      h_av.mono_right subset_union_left, h_disj_in, h_dp_iff, h_dp_lt, ?_⟩
    rintro y hy
    by_contra hnot
    exact Set.disjoint_left.mp h_av hy (Or.inr hnot)
  choose C_std δ Λ hδ0 hδ8 hΛ0 hΛ2 h_in h_col h_rng h_open h_av h_disj_in h_dp_iff h_dp_lt h_col_Vc using hex
  have hcol_disj_other : ∀ a b', a ≠ b' →
      Disjoint ((C_std a).disc.framing '' {p : StandardHandle | 1 - δ a ≤ ‖(p.1 : Euc2)‖})
        (Set.range (C_std b').disc.framing) := by
    intro a b' hab
    refine (Disjoint.union_right
      ((h_av a).mono_right (subset_union_of_subset_right
        (subset_iUnion (fun q : {q : Idx // q ≠ a} => Set.range (C q.1).disc.framing) ⟨b', hab.symm⟩) _))
      ((hVcol_pw hab).mono ((h_col_Vc a).trans inter_subset_left) inter_subset_left)).mono_right (h_rng b')
  refine ⟨C_std, δ, Λ, fun a => ⟨hδ0 a, hδ8 a, hΛ0 a, hΛ2 a⟩, h_in, h_col, ?_, ?_, ?_, hcol_disj_other,
    h_dp_iff, h_dp_lt, ?_, ?_⟩
  · intro a
    exact (h_open a).trans (union_subset (hV_C a) (sdiff_subset.trans (hVc_Vroom a)))
  · intro a
    exact (Disjoint.union_left (hC_disj a) disjoint_sdiff_self_left).mono_left (h_open a)
  · intro a
    exact (h_av a).mono_right subset_union_left
  · intro a b' hab x y hEq
    have hx : ‖(x : Euc2)‖ < 1 - δ a := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp (hcol_disj_other a b' hab)
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
    have hy : ‖(y : Euc2)‖ < 1 - δ b' := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp (hcol_disj_other b' a hab.symm)
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq⟩
    exact ⟨hx, hy,
      h_in a (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx.le,
      h_in b' (y, ⟨0, mem_closedBall_self zero_le_one⟩) hy.le⟩
  · intro a x hxZ
    have hlt : ‖(x : Euc2)‖ < 1 - δ a := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp ((h_av a).mono_right subset_union_left)
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ hxZ
    exact ⟨hlt, h_in a (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt.le⟩

end StageCapStandardization

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_transverse_flatFiber_straighten
#print axioms Poincare4DModern.Core.p1bStep3_torusBasis_pw_disjoint
#print axioms Poincare4DModern.Core.p1bStep3_standardize_stage_caps
