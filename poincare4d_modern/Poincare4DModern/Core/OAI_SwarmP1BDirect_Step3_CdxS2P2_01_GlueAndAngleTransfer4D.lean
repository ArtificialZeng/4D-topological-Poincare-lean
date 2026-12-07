import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A1_P2CapHelpers4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1000000 in
/-- Glue a replacement inner cap and transfer the original collar's angle lift.
The output preserves genericity, balance, core clearance and the outer collar. -/
theorem cdxS2P2_glue_and_transfer
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_rod : FramedDiskBoundary M K_obs} (C_rod : SmoothCap4D b_rod)
    {b_in : FramedDiskBoundary M K_obs} (C_in D_out : SmoothCap4D b_in)
    {Ψ_tw : Euc4 → M} {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    {d_c d_t r_in' R_t R_c ε_c ρ_t : ℝ}
    (hdc_dt : d_c ≤ d_t) (hdt0 : 0 < d_t) (hdt_rin' : d_t < r_in')
    (hrin'_lt1 : r_in' < 1) (h1Rt : 1 < R_t) (hRt_Rc : R_t ≤ R_c) (hε_c0 : 0 < ε_c)
    (hρt0 : 0 < ρ_t) (hρt1 : ρ_t ≤ 1)
    (hAnn_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hVcol_o : IsOpen V_col)
    (hΨ_maps : MapsTo Ψ_tw U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hCrod_col : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) = Ψ_tw (euc2ProdToEuc4 (u, 0)))
    (hCrod_reg : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))))
    (hRaw_inj : InjOn (fun u => Ψ_tw (euc2ProdToEuc4 (u, 0))) {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hCin_ext : ∀ z : Euc4, C_in.disc.extMap z =
      C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2)))
    (hGerm : (D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C_in.disc.extMap ∘ complexTwoToEuc4CLE_A8))
    (hDout_open_nAout' : ∀ u : ClosedD2, ‖u.1‖ < 1 →
      D_out.disc.core u ∉ C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖})
    (hDout_gen : P1BStep2GenericCap orient D_out)
    (hDout_bal : discSelfInterSignSum orient D_out.disc = 0)
    {K_base Ω_star : Set M}
    (hDout_disj_base : Disjoint (range D_out.disc.core) K_base)
    (hCrod_outer_disj_base : ∀ u : Euc2, r_in' ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ K_base)
    (hDout_core_Ω : range D_out.disc.core ⊆ Ω_star)
    (hCrod_core_Ω : range C_rod.disc.core ⊆ Ω_star)
    (θ : Euc2 → ℝ)
    (hCrod_det : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hθ_trig : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.cos (θ u) = A (euc2BasisFun 0) 0 / Real.sqrt ((A (euc2BasisFun 0) 0)^2 + (A (euc2BasisFun 0) 1)^2) ∧
      Real.sin (θ u) = A (euc2BasisFun 0) 1 / Real.sqrt ((A (euc2BasisFun 0) 0)^2 + (A (euc2BasisFun 0) 1)^2)) :
    ∃ (b_gl : FramedDiskBoundary M K_obs) (C_gl : SmoothCap4D b_gl),
      P1BStep2GenericCap orient C_gl ∧ discSelfInterSignSum orient C_gl.disc = 0 ∧
      range C_gl.disc.core ⊆ Ω_star ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gl.disc u ∉ K_base) ∧
      (∀ u : Euc2, r_in' < ‖u‖ → ‖u‖ < R_t →
        C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) = Ψ_tw (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, r_in' < ‖u‖ → ‖u‖ < R_t →
        0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_gl.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ {u : Euc2 | r_in' < ‖u‖ ∧ ‖u‖ < R_t} ∧
      (∀ u : Euc2, r_in' < ‖u‖ → ‖u‖ < R_t →
        let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_gl.disc.extMap) (euc2ProdToEuc4 (u, 0)))
        Real.cos (θ u) = A (euc2BasisFun 0) 0 / Real.sqrt ((A (euc2BasisFun 0) 0)^2 + (A (euc2BasisFun 0) 1)^2) ∧
        Real.sin (θ u) = A (euc2BasisFun 0) 1 / Real.sqrt ((A (euc2BasisFun 0) 0)^2 + (A (euc2BasisFun 0) 1)^2)) := by
  have hrin'_pos := hdt0.trans hdt_rin'
  obtain ⟨b_gl, C_gl, c_norm, hc_pos, _, hCore_gl_eq, hCore_L, hCore_R, hCol_gl, _, hExt_R, hCgl_gen, hCgl_si⟩ :=
    p1bStep2_glue_inner_smoothCap orient C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hρt0 hρt1
      hCrod_col hCrod_reg hRaw_inj C_in D_out hCin_ext hGerm hDout_open_nAout' hDout_gen
  have hCgl_bal : discSelfInterSignSum orient C_gl.disc = 0 := by
    rw [hCgl_si, hDout_bal]
  have hCgl_core_Ω : range C_gl.disc.core ⊆ Ω_star := by
    rw [hCore_gl_eq]; exact union_subset hDout_core_Ω (image_subset_range _ _ |>.trans hCrod_core_Ω)
  have hCgl_open_own : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C_gl.disc u ∉ K_base := by
    intro u hu
    by_cases hur : ‖u‖ ≤ r_in'
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_base
      rw [hCore_L u hur]
      let u_in : ClosedD2 := ⟨r_in'⁻¹ • u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrin'_pos.le), inv_mul_le_iff₀ hrin'_pos, mul_one]; exact hur)⟩
      change discCoreMap4D D_out.disc u_in.1 ∉ K_base
      rw [discCoreMap4D_eq_core]
      exact disjoint_left.mp hDout_disj_base (mem_range_self u_in)
    · change C_gl.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_base
      rw [hCore_R u (le_of_not_ge hur)]
      exact hCrod_outer_disj_base u (le_of_not_ge hur) hu
  have hNB_scale (u : Euc2) (hlo : r_in' < ‖u‖) (hhi : ‖u‖ < R_t) :
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_gl.disc.extMap) (euc2ProdToEuc4 (u, 0))) =
        c_norm • normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))) := by
    have huU : euc2ProdToEuc4 (u, 0) ∈ U_col :=
      hAnn_U ⟨by simpa using hdc_dt.trans_lt (hdt_rin'.trans hlo), by simpa using hhi.trans_le hRt_Rc, by simpa using hε_c0⟩
    have huV : C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col := by
      rw [hCrod_col u (hdt_rin'.trans hlo) hhi]; exact hΨ_maps huU
    have hH_diff : DifferentiableAt ℝ (Φ_inv ∘ C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds huV)).comp _ C_rod.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hO_nhds : {q : Euc4 | r_in' < ‖(euc4ToEuc2Prod q).1‖} ∈ 𝓝 (euc2ProdToEuc4 (u, 0)) :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
        (by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hlo)
    refine sub1BC05A_normalBlock_comp_ballDiffeo hH_diff (Filter.eventuallyEq_of_mem hO_nhds fun q hq => ?_)
    change Φ_inv (C_gl.disc.extMap q) = _
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
    rw [hExt_R _ _ hq]; rfl
  have hTrig_scale (x a b : ℝ) :
      c_norm * x / Real.sqrt ((c_norm * a) ^ 2 + (c_norm * b) ^ 2) = x / Real.sqrt (a ^ 2 + b ^ 2) := by
    have hsq : (c_norm * a) ^ 2 + (c_norm * b) ^ 2 = c_norm ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg c_norm), Real.sqrt_sq hc_pos.le]
    exact mul_div_mul_left x (Real.sqrt (a ^ 2 + b ^ 2)) hc_pos.ne'
  refine ⟨b_gl, C_gl, hCgl_gen, hCgl_bal, hCgl_core_Ω, hCgl_open_own, hCol_gl, ?_, ?_, ?_⟩
  · intro u hlo hhi
    rw [hNB_scale u hlo hhi]
    change 0 < LinearMap.det (c_norm • (normalBlock4D_A8 _).toLinearMap)
    rw [LinearMap.det_smul]
    exact mul_pos (pow_pos hc_pos _) (hCrod_det u (hdt_rin'.trans hlo) hhi)
  · exact hθ_cd.mono fun _ hu => ⟨hdt_rin'.trans hu.1, hu.2⟩
  · intro u hlo hhi
    dsimp only
    rw [hNB_scale u hlo hhi]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hTrig_scale, hTrig_scale]
    exact hθ_trig u (hdt_rin'.trans hlo) hhi

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS2P2_glue_and_transfer
