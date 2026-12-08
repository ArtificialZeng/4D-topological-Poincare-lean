import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D

/-!
# ChildB Wire — Module 04S1: Decoupled Seam-Transition Phase C (Pure Taylor Homotopy)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04S1_SeamPhaseC4D`)

Builds the decoupled Phase-C Taylor homotopy
`Ψ_C(ξ, v) = (T_1(q_ex, v) + A_T(v) ξ + χ_C(v) • R_1(ξ, v), T_2(q_ex, v) + χ_C(v) • R_2(ξ, v))`
on `closedBall 0 δ_tor × closedBall 0 r_mid_1` with NO Phase-B cutoff `χ_B` coupled in:
- Smooth (`ContDiffOn ℝ ∞`) on an open neighborhood of the box,
- Everywhere `fderiv`-bijective on the box (hence on an open neighborhood via `childBAnn_isOpen_bij_fderiv4D`),
- Globally injective on `closedBall 0 δ_tor × closedBall 0 r_mid_1` by triangular convex MVT,
- Equals `(T_1(q_ex, v) + A_T(v) ξ, T_2(q_ex, v))` for `r_mid_1 - Δ_C/4 ≤ ‖v‖`,
- Equals exact `T(q_ex + ξ, v)` for `‖v‖ ≤ r_end + Δ_C/4`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamPhaseC

/-- Monotonicity of `childBAnnProdBox` in both base and fiber radii. -/
private lemma childBAnnProdBox_mono_radius {p₀ : Euc 2} {δ₁ δ₂ R₁ R₂ : ℝ} {z : Euc4}
    (hz : z ∈ childBAnnProdBox p₀ δ₁ R₁) (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    z ∈ childBAnnProdBox p₀ δ₂ R₂ := by
  rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact ⟨(u, v), ⟨Metric.closedBall_subset_closedBall hδ hu,
    Metric.closedBall_subset_closedBall hR hv⟩, rfl⟩

/-- Explicit `HasFDerivAt` for `v ↦ A_T(v) ξ` where `A_T(v) h = euc4FstCLM (fderiv T (q_ex, v) (childBAnnInl4 h))`. -/
private lemma childBWire_hasFDerivAt_AT_apply
    {T : Euc4 → Euc4} {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    (hT_cd : ContDiffOn ℝ ∞ T W_t) {q_ex v ξ : Euc 2}
    (hqv : euc2ProdToEuc4 (q_ex, v) ∈ W_t) :
    HasFDerivAt
      (fun w : Euc 2 => euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)))
      (euc4FstCLM.comp
        ((((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
          (fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)))).comp childBAnnInr4))) v := by
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t :=
    hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hTfd_d : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)))
      (euc2ProdToEuc4 (q_ex, v)) :=
    ((hTfd_cd.contDiffAt (hWt_open.mem_nhds hqv)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (q_ex, w)))
      ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) v :=
    hTfd_d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v)
  have h2 : HasFDerivAt
      (fun w : Euc 2 => (fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ))
      ((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
        ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
    (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).hasFDerivAt.comp v h1
  exact (euc4FstCLM.hasFDerivAt.comp v h2).congr_fderiv (by ext h; rfl)

/-- Operator-norm bound on `v ↦ A_T(v) ξ` from `‖fderiv (fderiv T)‖ ≤ M_T`. -/
private lemma childBWire_opNorm_dAT_apply
    {T : Euc4 → Euc4} {q_ex v ξ : Euc 2} {M_T : ℝ} (hMT0 : 0 ≤ M_T)
    (hD2 : ‖fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))‖ ≤ M_T) :
    ‖euc4FstCLM.comp
      ((((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
        (fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)))).comp childBAnnInr4))‖ ≤ M_T * ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h1 := childBAnn_euc4Fst_norm_le
    (((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ))
  have h2 := ContinuousLinearMap.le_opNorm
    ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ)
  have h3 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)
  have hInl : ‖childBAnnInl4 ξ‖ ≤ ‖ξ‖ := by
    simpa using (ContinuousLinearMap.le_opNorm childBAnnInl4 ξ).trans
      (mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inl4 (norm_nonneg ξ))
  have hInr : ‖childBAnnInr4 h‖ ≤ ‖h‖ := by
    simpa using (ContinuousLinearMap.le_opNorm childBAnnInr4 h).trans
      (mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inr4 (norm_nonneg h))
  calc ‖euc4FstCLM (((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ))‖
      ≤ ‖((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h))‖ * ‖childBAnnInl4 ξ‖ := h1.trans h2
    _ ≤ (M_T * ‖h‖) * ‖ξ‖ := mul_le_mul (h3.trans (mul_le_mul hD2 hInr (norm_nonneg _) hMT0))
        hInl (norm_nonneg _) (by positivity)
    _ = M_T * ‖ξ‖ * ‖h‖ := by ring

/-- **Decoupled Seam-Transition Phase C (`childBWire_seamTransition_phaseC_regular`)**:
Pure Taylor homotopy on `closedBall 0 δ_tor × closedBall 0 r_mid_1`, transitioning from the
fiber-linearized map `(T_1(q_ex, v) + A_T(v) ξ, T_2(q_ex, v))` near `‖v‖ = r_mid_1` to exact
`T(q_ex + ξ, v)` near `‖v‖ = r_end`. -/
theorem childBWire_seamTransition_phaseC_regular
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (_hδ0 : 0 < δ_0) (_hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4)
    (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm1_le : r_mid_1 ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)))
    (hSmall_C1 : M_T * (‖q_ex - p_0‖ + (r_mid_1 - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_δ1 : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) ((r_mid_1 - r_end) / 8)))
    (hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + (2 * M_st / (r_mid_1 - r_end)) * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T)) :
    let Δ_C := r_mid_1 - r_end
    let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    let Ψ_C : Euc4 → Euc4 := fun z =>
      let ξ := euc4FstCLM z; let v := euc4SndCLM z
      euc2ProdToEuc4
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
          χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
         euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) +
          χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
    ∃ U_C : Set Euc4,
      IsOpen U_C ∧
      childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1 ⊆ U_C ∧
      ContDiffOn ℝ ∞ Ψ_C U_C ∧
      (∀ z ∈ U_C, Function.Bijective (fderiv ℝ Ψ_C z)) ∧
      Set.InjOn Ψ_C (childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1) ∧
      (∀ ξ v : Euc 2, r_mid_1 - Δ_C / 4 ≤ ‖v‖ →
        Ψ_C (euc2ProdToEuc4 (ξ, v)) =
          euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ,
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))) ∧
      (∀ ξ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 →
        Ψ_C (euc2ProdToEuc4 (ξ, v)) = T (euc2ProdToEuc4 (q_ex + ξ, v))) ∧
      (∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid_1,
        ‖euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤
          2 * M_T * δ_tor ∧
        ‖euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤
          M_T * δ_tor) := by
  intro Δ_C χ_C A_T Ψ_C
  have hΔC : 0 < Δ_C := sub_pos.mpr hrm1
  have hMT0 : 0 < M_T := by linarith
  have hMst0 : 0 < M_st := by linarith
  have hχ := childBAnn_radialCutoff_props (r_a := r_end + Δ_C / 4) (r_b := r_mid_1 - Δ_C / 4) (M_st := M_st)
    (by linarith) (by dsimp only [Δ_C]; linarith) hMst (by linarith)
  rw [show (r_mid_1 - Δ_C / 4) - (r_end + Δ_C / 4) = Δ_C / 2 by dsimp only [Δ_C]; ring] at hχ
  change ContDiff ℝ ∞ χ_C ∧ (∀ v : Euc 2, 0 ≤ χ_C v ∧ χ_C v ≤ 1) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 → χ_C v = 1) ∧
    (∀ v : Euc 2, r_mid_1 - Δ_C / 4 ≤ ‖v‖ → χ_C v = 0) ∧
    (∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ M_st / (Δ_C / 2)) at hχ
  obtain ⟨hχ_cd, hχ_01, hχ_1, hχ_0, hχ_fd⟩ := hχ
  have hχ_fd2 : ∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ 2 * M_st / Δ_C := fun v => by
    have h := hχ_fd v; rwa [div_div_eq_mul_div, mul_comm M_st 2] at h
  -- Open domain `U_0` on which `Ψ_C` is `C^∞`:
  let U_0 : Set Euc4 :=
    {z : Euc4 | ‖euc4FstCLM z‖ < δ_0 / 2 ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0}
  have hU0_open : IsOpen U_0 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBox_U0 : childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1 ⊆ U_0 := by
    rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [childBAnn_euc4Fst_mk]; linarith [mem_closedBall_zero_iff.mp hξ]
    · rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]
  have hqex_dist : ‖q_ex - p_0‖ ≤ δ_0 / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hqex
  have hInBox : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun {ξ v} hξ hv => by
    refine ⟨(q_ex + ξ, v), ⟨mem_closedBall.mpr ?_, mem_closedBall_zero_iff.mpr (hv.trans hrm1_le)⟩, rfl⟩
    rw [dist_eq_norm, show q_ex + ξ - p_0 = (q_ex - p_0) + ξ by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hU0_Wt : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W_t := fun z hz => by
    apply hBox_sub
    refine ⟨(q_ex + euc4FstCLM z, euc4SndCLM z), ⟨mem_closedBall.mpr ?_, mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
    rw [dist_eq_norm, show q_ex + euc4FstCLM z - p_0 = (q_ex - p_0) + euc4FstCLM z by abel]
    exact (norm_add_le _ _).trans (by linarith [hz.1])
  have hU0_Wt0 : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W_t := fun z hz => by
    apply hBox_sub
    refine ⟨(q_ex, euc4SndCLM z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hT0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
    hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt0
  have hTx_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) U_0 :=
    hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt
  have hAT_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z) (euc4FstCLM z)) U_0 := by
    have hfd_z : ContDiffOn ℝ ∞ (fun z : Euc4 => fderiv ℝ T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
      hTfd_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt0
    have hlin : ContDiffOn ℝ ∞ (fun z : Euc4 => (fderiv ℝ T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) (childBAnnInl4 (euc4FstCLM z))) U_0 :=
      hfd_z.clm_apply (childBAnnInl4.contDiff.comp euc4FstCLM.contDiff).contDiffOn
    exact euc4FstCLM.contDiff.comp_contDiffOn hlin
  have hΨC_cd : ContDiffOn ℝ ∞ Ψ_C U_0 := by
    have hχz : ContDiffOn ℝ ∞ (fun z : Euc4 => χ_C (euc4SndCLM z)) U_0 :=
      (hχ_cd.comp euc4SndCLM.contDiff).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) +
        A_T (euc4SndCLM z) (euc4FstCLM z) +
        χ_C (euc4SndCLM z) • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) - A_T (euc4SndCLM z) (euc4FstCLM z))) U_0 :=
      ((euc4FstCLM.contDiff.comp_contDiffOn hT0_cd).add hAT_cd).add
        (hχz.smul (((euc4FstCLM.contDiff.comp_contDiffOn hTx_cd).sub
          (euc4FstCLM.contDiff.comp_contDiffOn hT0_cd)).sub hAT_cd))
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) +
        χ_C (euc4SndCLM z) • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))))) U_0 :=
      (euc4SndCLM.contDiff.comp_contDiffOn hT0_cd).add
        (hχz.smul ((euc4SndCLM.contDiff.comp_contDiffOn hTx_cd).sub
          (euc4SndCLM.contDiff.comp_contDiffOn hT0_cd)))
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)
  -- Core Taylor remainder & coordinate-derivative bounds on `closedBall 0 δ_tor × closedBall 0 r_mid_1`:
  have hDiff_fderiv : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))‖ ≤ M_T * ‖ξ‖ := by
    intro ξ v hξ hv
    have hm := (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (q_ex + x, v))) (C := M_T)
      (fun x hx => by
        have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
          hBox_sub (childBAnnProdBox_mono_radius (hInBox (mem_closedBall_zero_iff.mp hx) hv) (by linarith) (by linarith))
        exact ((hTfd_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).comp x
          (childBAnn_hasFDerivAt_prod_inl q_ex v x).differentiableAt)
      (fun x hx => by
        have hxB := hInBox (mem_closedBall_zero_iff.mp hx) hv
        have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
          hBox_sub (childBAnnProdBox_mono_radius hxB (by linarith) (by linarith))
        have hd : HasFDerivAt (fun y : Euc 2 => fderiv ℝ T (euc2ProdToEuc4 (q_ex + y, v)))
            ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex + x, v))).comp childBAnnInl4) x :=
          (((hTfd_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt).comp x
            (childBAnn_hasFDerivAt_prod_inl q_ex v x)
        rw [hd.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ hMT0.le fun h => ?_
        simp only [ContinuousLinearMap.comp_apply]
        have hInl : ‖childBAnnInl4 h‖ ≤ ‖h‖ := by
          simpa using (ContinuousLinearMap.le_opNorm childBAnnInl4 h).trans
            (mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inl4 (norm_nonneg h))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hBox_est _ hxB).2.2 hInl (norm_nonneg _) hMT0.le))
      (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hδtor0.le))
      (mem_closedBall_zero_iff.mpr hξ)
    simpa only [add_zero, sub_zero] using hm
  have hR2_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤
        M_T * ‖ξ‖ := by
    intro ξ v hξ hv
    have hm := (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, v)))) (C := M_T)
      (fun x hx => by
        have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
          hBox_sub (childBAnnProdBox_mono_radius (hInBox (mem_closedBall_zero_iff.mp hx) hv) (by linarith) (by linarith))
        exact euc4SndCLM.differentiableAt.comp x
          (((hT_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).comp x
            (childBAnn_hasFDerivAt_prod_inl q_ex v x).differentiableAt))
      (fun x hx => by
        have hxB := hInBox (mem_closedBall_zero_iff.mp hx) hv
        have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
          hBox_sub (childBAnnProdBox_mono_radius hxB (by linarith) (by linarith))
        have hd : HasFDerivAt (fun y : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + y, v))))
            (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + x, v))).comp childBAnnInl4)) x :=
          euc4SndCLM.hasFDerivAt.comp x
            ((((hT_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt).comp x
              (childBAnn_hasFDerivAt_prod_inl q_ex v x))
        rw [hd.fderiv]
        exact (childBAnn_opNorm_snd_inl _).trans (hBox_est _ hxB).2.1)
      (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hδtor0.le))
      (mem_closedBall_zero_iff.mpr hξ)
    simpa only [add_zero, sub_zero] using hm
  have hR1_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ‖ ≤
        M_T * ‖ξ‖ ^ 2 := by
    intro ξ v hξ hv
    by_cases hξ0 : ‖ξ‖ = 0
    · have h0 : ξ = 0 := norm_eq_zero.mp hξ0
      subst h0; simp [map_zero]
    · have hm := (convex_closedBall (0 : Euc 2) ‖ξ‖).norm_image_sub_le_of_norm_fderiv_le
        (f := fun x : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v x) (C := M_T * ‖ξ‖)
        (fun x hx => by
          have hxδ : ‖x‖ ≤ δ_tor := (mem_closedBall_zero_iff.mp hx).trans hξ
          have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
            hBox_sub (childBAnnProdBox_mono_radius (hInBox hxδ hv) (by linarith) (by linarith))
          exact ((euc4FstCLM.differentiableAt.comp x
            (((hT_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).comp x
              (childBAnn_hasFDerivAt_prod_inl q_ex v x).differentiableAt)).sub (differentiableAt_const _)).sub
            (A_T v).differentiableAt)
        (fun x hx => by
          have hxle : ‖x‖ ≤ ‖ξ‖ := mem_closedBall_zero_iff.mp hx
          have hxδ : ‖x‖ ≤ δ_tor := hxle.trans hξ
          have hxW : euc2ProdToEuc4 (q_ex + x, v) ∈ W_t :=
            hBox_sub (childBAnnProdBox_mono_radius (hInBox hxδ hv) (by linarith) (by linarith))
          have hd : HasFDerivAt
              (fun y : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + y, v))) -
                euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v y)
              (euc4FstCLM.comp (((fderiv ℝ T (euc2ProdToEuc4 (q_ex + x, v)) -
                fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4))) x := by
            have h1 := ((euc4FstCLM.hasFDerivAt.comp x
              ((((hT_cd.contDiffAt (hWt_open.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt).comp x
                (childBAnn_hasFDerivAt_prod_inl q_ex v x))).sub
                (hasFDerivAt_const (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))) x)).sub (A_T v).hasFDerivAt
            refine h1.congr_fderiv ?_; ext h; simp [A_T]
          rw [hd.fderiv]
          exact ((childBAnn_opNorm_fst_inl _).trans (hDiff_fderiv hxδ hv)).trans
            (mul_le_mul_of_nonneg_left hxle hMT0.le))
        (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact norm_nonneg ξ))
        (mem_closedBall_zero_iff.mpr le_rfl)
      simp only [add_zero, sub_self, map_zero, sub_zero] at hm
      simpa only [sq, mul_assoc] using hm
  -- Component derivative estimates for `ξ ↦ Ψ_C(ξ, v)` and `v ↦ Ψ_C(ξ, v)`:
  have hDξ1_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖fderiv ℝ (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) ξ‖ ≤ c_A / 4 := by
    intro ξ v hξ hv
    have hξW : euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius (hInBox hξ hv) (by linarith) (by linarith))
    have hfn : (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) =
        fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) +
          χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v x) := by
      funext x; dsimp only [Ψ_C]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]; abel
    rw [hfn]
    have hd : HasFDerivAt
        (fun x : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) +
          χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v x))
        (χ_C v • (euc4FstCLM.comp (((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)))) ξ := by
      have h1 := ((((euc4FstCLM.hasFDerivAt.comp ξ
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hξW)).differentiableAt (by simp)).hasFDerivAt).comp ξ
          (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub
        (hasFDerivAt_const (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))) ξ)).sub
        (A_T v).hasFDerivAt).const_smul (χ_C v)).const_add (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))))
      refine h1.congr_fderiv ?_; ext h; simp [A_T]
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
    have h1 := (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
      (((childBAnn_opNorm_fst_inl _).trans (hDiff_fderiv hξ hv)).trans
        (mul_le_mul_of_nonneg_left hξ hMT0.le))
    exact h1.trans (hSmall_δ1.trans (min_le_left _ _))
  have hDξ2_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖fderiv ℝ (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v)))) ξ‖ ≤ M_T := by
    intro ξ v hξ hv
    have hξW : euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius (hInBox hξ hv) (by linarith) (by linarith))
    have hfn : (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v)))) =
        fun x => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) +
          χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) := by
      funext x; dsimp only [Ψ_C]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    rw [hfn]
    have hd : HasFDerivAt
        (fun x : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) +
          χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
        (χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4))) ξ := by
      have h1 := (((euc4SndCLM.hasFDerivAt.comp ξ
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hξW)).differentiableAt (by simp)).hasFDerivAt).comp ξ
          (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub
        (hasFDerivAt_const (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) ξ)).const_smul (χ_C v)).const_add
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))
      refine h1.congr_fderiv ?_; ext h; simp
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
      ((childBAnn_opNorm_snd_inl _).trans (hBox_est _ (hInBox hξ hv)).2.1)
  have hDv1_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖fderiv ℝ (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) v‖ ≤ c_A / (16 * M_T) := by
    intro ξ v hξ hv
    have h0B := hInBox (ξ := 0) (by rw [norm_zero]; exact hδtor0.le) hv
    rw [add_zero] at h0B
    have h0W : euc2ProdToEuc4 (q_ex, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius h0B (by linarith) (by linarith))
    have hξW : euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius (hInBox hξ hv) (by linarith) (by linarith))
    have hfn : (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) =
        fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ +
          χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) - A_T w ξ) := by
      funext w; dsimp only [Ψ_C]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    rw [hfn]
    let dT0 : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)
    let dTx : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)
    let dAT : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp
      ((((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
        (fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)))).comp childBAnnInr4))
    have hdT0 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w)))) dT0 v :=
      euc4FstCLM.hasFDerivAt.comp v
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt).comp v
          (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hdTx : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w)))) dTx v :=
      euc4FstCLM.hasFDerivAt.comp v
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hξW)).differentiableAt (by simp)).hasFDerivAt).comp v
          (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
    have hdAT : HasFDerivAt (fun w : Euc 2 => A_T w ξ) dAT v :=
      childBWire_hasFDerivAt_AT_apply hWt_open hT_cd h0W
    have hsmul := (hχ_cd.differentiable (by simp) v).hasFDerivAt.smul ((hdTx.sub hdT0).sub hdAT)
    have hd := (hdT0.add hdAT).add hsmul
    have hfd : fderiv ℝ (fun w : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ +
        χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) - A_T w ξ)) v =
        dT0 + dAT + (χ_C v • (dTx - dT0 - dAT) +
          (fderiv ℝ χ_C v).smulRight (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ)) := hd.fderiv
    rw [hfd]
    have hmax : max 0 (‖v‖ - 1) ≤ r_mid_1 - 1 := max_le (by linarith) (by linarith)
    have h1 : ‖dT0‖ ≤ c_A / (32 * M_T) :=
      ((hDeriv_bd v (mem_closedBall_zero_iff.mpr (hv.trans hrm1_le))).1.trans (by gcongr)).trans
        (hSmall_C1.trans (min_le_right _ _))
    have h2 : ‖dAT‖ ≤ M_T * δ_tor :=
      (childBWire_opNorm_dAT_apply hMT0.le (hBox_est _ h0B).2.2).trans (mul_le_mul_of_nonneg_left hξ hMT0.le)
    have h3 : ‖dTx - dT0‖ ≤ M_T * δ_tor := by
      have hEq : dTx - dT0 = euc4FstCLM.comp (((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) := by
        ext h; simp [dTx, dT0]
      rw [hEq]
      exact ((childBAnn_opNorm_fst_inr _).trans (hDiff_fderiv hξ hv)).trans (mul_le_mul_of_nonneg_left hξ hMT0.le)
    have h4 : ‖χ_C v • (dTx - dT0 - dAT)‖ ≤ 2 * (M_T * δ_tor) := by
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
        ((norm_sub_le _ _).trans (by linarith))
    have h5 : ‖(fderiv ℝ χ_C v).smulRight (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ)‖ ≤
        (2 * M_st / Δ_C) * δ_tor * (M_T * δ_tor) := by
      have hR1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ‖ ≤ M_T * δ_tor ^ 2 :=
        (hR1_bd hξ hv).trans (mul_le_mul_of_nonneg_left (by nlinarith only [hξ, norm_nonneg ξ]) hMT0.le)
      calc _ ≤ ‖fderiv ℝ χ_C v‖ * ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ‖ := childBAnn_opNorm_smulRight_le _ _
        _ ≤ (2 * M_st / Δ_C) * (M_T * δ_tor ^ 2) := mul_le_mul (hχ_fd2 v) hR1 (norm_nonneg _) (by positivity)
        _ = (2 * M_st / Δ_C) * δ_tor * (M_T * δ_tor) := by ring
    have h6 : ‖dT0 + dAT + (χ_C v • (dTx - dT0 - dAT) + (fderiv ℝ χ_C v).smulRight
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ))‖ ≤
        ‖dT0‖ + ‖dAT‖ + (‖χ_C v • (dTx - dT0 - dAT)‖ + ‖(fderiv ℝ χ_C v).smulRight
          (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    have hdist : (3 + 2 * M_st / Δ_C * δ_tor) * (M_T * δ_tor) =
        M_T * δ_tor + 2 * (M_T * δ_tor) + (2 * M_st / Δ_C) * δ_tor * (M_T * δ_tor) := by ring
    have hhalf : c_A / (32 * M_T) + c_A / (32 * M_T) = c_A / (16 * M_T) := by ring
    linarith only [h6, h1, h2, h4, h5, hSmall_δ3, hdist, hhalf]
  have hDv2_bd : ∀ {ξ v : Euc 2}, ‖ξ‖ ≤ δ_tor → ‖v‖ ≤ r_mid_1 →
      ‖fderiv ℝ (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w) v‖ ≤ 1 / 2 := by
    intro ξ v hξ hv
    have h0B := hInBox (ξ := 0) (by rw [norm_zero]; exact hδtor0.le) hv
    rw [add_zero] at h0B
    have h0W : euc2ProdToEuc4 (q_ex, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius h0B (by linarith) (by linarith))
    have hξW : euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_t :=
      hBox_sub (childBAnnProdBox_mono_radius (hInBox hξ hv) (by linarith) (by linarith))
    have hfn : (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w) =
        fun w => (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))) - w) +
          χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w)))) := by
      funext w; dsimp only [Ψ_C]; rw [childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]; abel
    rw [hfn]
    let dT0 : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)
    let dTx : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)
    have hdT0 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w)))) dT0 v :=
      euc4SndCLM.hasFDerivAt.comp v
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt).comp v
          (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hdTx : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w)))) dTx v :=
      euc4SndCLM.hasFDerivAt.comp v
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hξW)).differentiableAt (by simp)).hasFDerivAt).comp v
          (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
    have hd := (hdT0.sub (hasFDerivAt_id v)).add
      ((hχ_cd.differentiable (by simp) v).hasFDerivAt.smul (hdTx.sub hdT0))
    have hfd : fderiv ℝ (fun w : Euc 2 => (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))) - w) +
        χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))) v =
        (dT0 - ContinuousLinearMap.id ℝ (Euc 2)) +
          (χ_C v • (dTx - dT0) +
            (fderiv ℝ χ_C v).smulRight (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))) := hd.fderiv
    rw [hfd]
    have hmax : max 0 (‖v‖ - 1) ≤ r_mid_1 - 1 := max_le (by linarith) (by linarith)
    have h1 : ‖dT0 - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 / 8 :=
      ((hDeriv_bd v (mem_closedBall_zero_iff.mpr (hv.trans hrm1_le))).2.trans (by gcongr)).trans
        (hSmall_C1.trans (min_le_left _ _))
    have h2 : ‖χ_C v • (dTx - dT0)‖ ≤ 1 / 16 := by
      have hEq : dTx - dT0 = euc4SndCLM.comp (((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) := by
        ext h; simp [dTx, dT0]
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1, hEq]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
        (((childBAnn_opNorm_snd_inr _).trans (hDiff_fderiv hξ hv)).trans
          ((mul_le_mul_of_nonneg_left hξ hMT0.le).trans
            (hSmall_δ1.trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have h3 : ‖(fderiv ℝ χ_C v).smulRight (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))‖ ≤ 1 / 8 :=
      (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul (hχ_fd2 v) ((hR2_bd hξ hv).trans (mul_le_mul_of_nonneg_left hξ hMT0.le))
          (norm_nonneg _) (by positivity)).trans hSmall_δ2)
    calc ‖(dT0 - ContinuousLinearMap.id ℝ (Euc 2)) +
          (χ_C v • (dTx - dT0) +
            (fderiv ℝ χ_C v).smulRight (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))‖
        ≤ ‖dT0 - ContinuousLinearMap.id ℝ (Euc 2)‖ +
          ‖χ_C v • (dTx - dT0) +
            (fderiv ℝ χ_C v).smulRight (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))‖ := norm_add_le _ _
      _ ≤ ‖dT0 - ContinuousLinearMap.id ℝ (Euc 2)‖ +
          (‖χ_C v • (dTx - dT0)‖ +
            ‖(fderiv ℝ χ_C v).smulRight (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ ≤ 1 / 8 + (1 / 16 + 1 / 8) := by linarith only [h1, h2, h3]
      _ ≤ 1 / 2 := by norm_num
  -- Pointwise `fderiv` bijectivity on `childBAnnProdBox 0 δ_tor r_mid_1`:
  have hBij_box : ∀ z ∈ childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1, Function.Bijective (fderiv ℝ Ψ_C z) := by
    rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    have hξ' : ‖ξ‖ ≤ δ_tor := mem_closedBall_zero_iff.mp hξ
    have hv' : ‖v‖ ≤ r_mid_1 := mem_closedBall_zero_iff.mp hv
    have hzU : euc2ProdToEuc4 (ξ, v) ∈ U_0 := hBox_U0 ⟨(ξ, v), ⟨hξ, hv⟩, rfl⟩
    have hΨd : HasFDerivAt Ψ_C (fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) (euc2ProdToEuc4 (ξ, v)) :=
      ((hΨC_cd.contDiffAt (hU0_open.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    suffices hinj : Function.Injective (fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    let h1 := euc4FstCLM h; let h2 := euc4SndCLM h
    have hh_eq : h = childBAnnInl4 h1 + childBAnnInr4 h2 := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4 (h1, h2) = euc2ProdToEuc4CLM (h1, 0) + euc2ProdToEuc4CLM (0, h2)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hlin : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, v)) childBAnnInl4 ξ := by
      simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v ξ
    have hrin : HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (ξ, w)) childBAnnInr4 v :=
      childBAnn_hasFDerivAt_prod_inr ξ v
    have hΨlin : HasFDerivAt (fun x : Euc 2 => Ψ_C (euc2ProdToEuc4 (x, v)))
        ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4) ξ := by
      change HasFDerivAt (Ψ_C ∘ fun x : Euc 2 => euc2ProdToEuc4 (x, v)) _ ξ
      exact hΨd.comp ξ hlin
    have hΨrin : HasFDerivAt (fun w : Euc 2 => Ψ_C (euc2ProdToEuc4 (ξ, w)))
        ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4) v := by
      change HasFDerivAt (Ψ_C ∘ fun w : Euc 2 => euc2ProdToEuc4 (ξ, w)) _ v
      exact hΨd.comp v hrin
    have hL1_eq : euc4FstCLM ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) h) =
        (fderiv ℝ (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) ξ) h1 +
        A_T v h1 +
        (fderiv ℝ (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) v) h2 := by
      have hd1 : HasFDerivAt (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x)
          (euc4FstCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4) - A_T v) ξ :=
        (euc4FstCLM.hasFDerivAt.comp ξ hΨlin).sub (A_T v).hasFDerivAt
      have hd2 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))))
          (euc4FstCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4)) v :=
        euc4FstCLM.hasFDerivAt.comp v hΨrin
      have hfd1 : fderiv ℝ (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) ξ =
          euc4FstCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4) - A_T v := hd1.fderiv
      have hfd2 : fderiv ℝ (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) v =
          euc4FstCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4) := hd2.fderiv
      rw [hfd1, hfd2, hh_eq, map_add, map_add]; simp
    have hL2_eq : euc4SndCLM ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) h) =
        (fderiv ℝ (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v)))) ξ) h1 +
        (fderiv ℝ (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w) v) h2 + h2 := by
      have hd1 : HasFDerivAt (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v))))
          (euc4SndCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4)) ξ :=
        euc4SndCLM.hasFDerivAt.comp ξ hΨlin
      have hd2 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w)
          (euc4SndCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4) -
            ContinuousLinearMap.id ℝ (Euc 2)) v :=
        (euc4SndCLM.hasFDerivAt.comp v hΨrin).sub (hasFDerivAt_id v)
      have hfd1 : fderiv ℝ (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v)))) ξ =
          euc4SndCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4) := hd1.fderiv
      have hfd2 : fderiv ℝ (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w) v =
          euc4SndCLM.comp ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4) -
            ContinuousLinearMap.id ℝ (Euc 2) := hd2.fderiv
      rw [hfd1, hfd2, hh_eq, map_add, map_add]; simp; abel
    have h0B := hInBox (ξ := 0) (by rw [norm_zero]; exact hδtor0.le) hv'
    rw [add_zero] at h0B
    have hAT_lo : c_A * ‖h1‖ ≤ ‖A_T v h1‖ := (hBox_est _ h0B).1 h1
    have hL1_zero : euc4FstCLM ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) h) = 0 := by rw [hh, map_zero]
    have hL2_zero : euc4SndCLM ((fderiv ℝ Ψ_C (euc2ProdToEuc4 (ξ, v))) h) = 0 := by rw [hh, map_zero]
    have h2_le : (1 / 2 : ℝ) * ‖h2‖ ≤ M_T * ‖h1‖ := by
      have heq : h2 = -((fderiv ℝ (fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v)))) ξ) h1 +
          (fderiv ℝ (fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ, w))) - w) v) h2) := by
        rw [hL2_zero] at hL2_eq; exact eq_neg_of_add_eq_zero_right hL2_eq.symm
      have hn : ‖h2‖ ≤ M_T * ‖h1‖ + (1 / 2 : ℝ) * ‖h2‖ := by
        conv_lhs => rw [heq]
        rw [norm_neg]
        exact (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDξ2_bd hξ' hv') (norm_nonneg h1)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDv2_bd hξ' hv') (norm_nonneg h2))))
      linarith only [hn]
    have h1_le : c_A * ‖h1‖ ≤ (c_A / 4) * ‖h1‖ + (c_A / (16 * M_T)) * ‖h2‖ := by
      have heq : A_T v h1 = -((fderiv ℝ (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) ξ) h1 +
          (fderiv ℝ (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) v) h2) := by
        rw [hL1_zero] at hL1_eq
        have : (fderiv ℝ (fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v))) - A_T v x) ξ) h1 +
            (fderiv ℝ (fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ, w)))) v) h2 + A_T v h1 = 0 := by
          rw [hL1_eq]; abel
        exact eq_neg_of_add_eq_zero_right this
      have hn : ‖A_T v h1‖ ≤ (c_A / 4) * ‖h1‖ + (c_A / (16 * M_T)) * ‖h2‖ := by
        conv_lhs => rw [heq]
        rw [norm_neg]
        exact (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDξ1_bd hξ' hv') (norm_nonneg h1)))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hDv1_bd hξ' hv') (norm_nonneg h2))))
      exact hAT_lo.trans hn
    have hmul : (c_A / (16 * M_T)) * ‖h2‖ ≤ (c_A / 8) * ‖h1‖ := by
      have h2' : ‖h2‖ ≤ 2 * M_T * ‖h1‖ := by linarith only [h2_le]
      have hpos : 0 ≤ c_A / (16 * M_T) := by positivity
      calc (c_A / (16 * M_T)) * ‖h2‖ ≤ (c_A / (16 * M_T)) * (2 * M_T * ‖h1‖) := mul_le_mul_of_nonneg_left h2' hpos
        _ = (c_A / 8) * ‖h1‖ := by field_simp [hMT0.ne']; ring
    have hh1_0 : h1 = 0 := norm_le_zero_iff.mp (by nlinarith only [h1_le, hmul, hcA, norm_nonneg h1])
    have hh2_0 : h2 = 0 := norm_le_zero_iff.mp (by rw [hh1_0, norm_zero, mul_zero] at h2_le; linarith only [h2_le])
    rw [hh_eq, hh1_0, hh2_0, map_zero, map_zero, add_zero]
  -- Global injectivity on `childBAnnProdBox 0 δ_tor r_mid_1` by triangular convex MVT:
  have hInj_box : Set.InjOn Ψ_C (childBAnnProdBox (0 : Euc 2) δ_tor r_mid_1) := by
    rintro _ ⟨⟨ξ1, v1⟩, ⟨hξ1, hv1⟩, rfl⟩ _ ⟨⟨ξ2, v2⟩, ⟨hξ2, hv2⟩, rfl⟩ hEq
    have hξ1' : ‖ξ1‖ ≤ δ_tor := mem_closedBall_zero_iff.mp hξ1
    have hξ2' : ‖ξ2‖ ≤ δ_tor := mem_closedBall_zero_iff.mp hξ2
    have hv1' : ‖v1‖ ≤ r_mid_1 := mem_closedBall_zero_iff.mp hv1
    have hv2' : ‖v2‖ ≤ r_mid_1 := mem_closedBall_zero_iff.mp hv2
    have hEq1 : euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) = euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2))) :=
      congrArg euc4FstCLM hEq
    have hEq2 : euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) = euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2))) :=
      congrArg euc4SndCLM hEq
    -- Step 1: ‖v1 - v2‖ ≤ 2 * M_T * ‖ξ1 - ξ2‖ from second coordinate:
    have hξ_step2 : ‖euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) -
        euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1)))‖ ≤ M_T * ‖ξ1 - ξ2‖ :=
      (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
        (f := fun x : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (x, v1)))) (C := M_T)
        (fun x hx => by
          have hlin_d : DifferentiableAt ℝ (fun y : Euc 2 => euc2ProdToEuc4 (y, v1)) x := by
            simpa only [zero_add] using (childBAnn_hasFDerivAt_prod_inl 0 v1 x).differentiableAt
          have hΨ_d : DifferentiableAt ℝ Ψ_C (euc2ProdToEuc4 (x, v1)) :=
            (hΨC_cd.contDiffAt (hU0_open.mem_nhds (hBox_U0 ⟨(x, v1), ⟨hx, hv1⟩, rfl⟩))).differentiableAt (by simp)
          have hcomp : DifferentiableAt ℝ (Ψ_C ∘ fun y : Euc 2 => euc2ProdToEuc4 (y, v1)) x := hΨ_d.comp x hlin_d
          exact euc4SndCLM.differentiableAt.comp x hcomp)
        (fun x hx => hDξ2_bd (mem_closedBall_zero_iff.mp hx) hv1') hξ2 hξ1
    have hv_step2 : ‖(euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - v1) -
        (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2))) - v2)‖ ≤ (1 / 2 : ℝ) * ‖v1 - v2‖ :=
      (convex_closedBall (0 : Euc 2) r_mid_1).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w : Euc 2 => euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, w))) - w) (C := 1 / 2)
        (fun w hw => by
          have hΨ_d : DifferentiableAt ℝ Ψ_C (euc2ProdToEuc4 (ξ2, w)) :=
            (hΨC_cd.contDiffAt (hU0_open.mem_nhds (hBox_U0 ⟨(ξ2, w), ⟨hξ2, hw⟩, rfl⟩))).differentiableAt (by simp)
          have hcomp : DifferentiableAt ℝ (Ψ_C ∘ fun u : Euc 2 => euc2ProdToEuc4 (ξ2, u)) w :=
            hΨ_d.comp w (childBAnn_hasFDerivAt_prod_inr ξ2 w).differentiableAt
          exact (euc4SndCLM.differentiableAt.comp w hcomp).sub differentiableAt_id)
        (fun w hw => hDv2_bd hξ2' (mem_closedBall_zero_iff.mp hw)) hv2 hv1
    have hΔv_le : ‖v1 - v2‖ ≤ 2 * M_T * ‖ξ1 - ξ2‖ := by
      have hfirst : ‖euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2)))‖ ≤
          M_T * ‖ξ1 - ξ2‖ := by
        rw [← hEq2, norm_sub_rev]; exact hξ_step2
      have htri := norm_add_le
        (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2))))
        ((v1 - v2) - (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2)))))
      rw [add_sub_cancel,
        show (v1 - v2) - (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2)))) =
          -((euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - v1) - (euc4SndCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2))) - v2)) by abel,
        norm_neg] at htri
      linarith only [htri, hfirst, hv_step2]
    -- Step 2: (3/4)*c_A*‖ξ1 - ξ2‖ ≤ (c_A/(16*M_T))*‖v1 - v2‖ from first coordinate:
    have hξ_step1 : ‖(euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) - A_T v1 ξ1) -
        (euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - A_T v1 ξ2)‖ ≤ (c_A / 4) * ‖ξ1 - ξ2‖ :=
      (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
        (f := fun x : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (x, v1))) - A_T v1 x) (C := c_A / 4)
        (fun x hx => by
          have hlin_d : DifferentiableAt ℝ (fun y : Euc 2 => euc2ProdToEuc4 (y, v1)) x := by
            simpa only [zero_add] using (childBAnn_hasFDerivAt_prod_inl 0 v1 x).differentiableAt
          have hΨ_d : DifferentiableAt ℝ Ψ_C (euc2ProdToEuc4 (x, v1)) :=
            (hΨC_cd.contDiffAt (hU0_open.mem_nhds (hBox_U0 ⟨(x, v1), ⟨hx, hv1⟩, rfl⟩))).differentiableAt (by simp)
          have hcomp : DifferentiableAt ℝ (Ψ_C ∘ fun y : Euc 2 => euc2ProdToEuc4 (y, v1)) x := hΨ_d.comp x hlin_d
          exact (euc4FstCLM.differentiableAt.comp x hcomp).sub (A_T v1).differentiableAt)
        (fun x hx => hDξ1_bd (mem_closedBall_zero_iff.mp hx) hv1') hξ2 hξ1
    have hv_step1 : ‖euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) -
        euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v2)))‖ ≤ (c_A / (16 * M_T)) * ‖v1 - v2‖ :=
      (convex_closedBall (0 : Euc 2) r_mid_1).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w : Euc 2 => euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, w)))) (C := c_A / (16 * M_T))
        (fun w hw => by
          have hΨ_d : DifferentiableAt ℝ Ψ_C (euc2ProdToEuc4 (ξ2, w)) :=
            (hΨC_cd.contDiffAt (hU0_open.mem_nhds (hBox_U0 ⟨(ξ2, w), ⟨hξ2, hw⟩, rfl⟩))).differentiableAt (by simp)
          have hcomp : DifferentiableAt ℝ (Ψ_C ∘ fun u : Euc 2 => euc2ProdToEuc4 (ξ2, u)) w :=
            hΨ_d.comp w (childBAnn_hasFDerivAt_prod_inr ξ2 w).differentiableAt
          exact euc4FstCLM.differentiableAt.comp w hcomp)
        (fun w hw => hDv1_bd hξ2' (mem_closedBall_zero_iff.mp hw)) hv2 hv1
    have h0B1 := hInBox (ξ := 0) (by rw [norm_zero]; exact hδtor0.le) hv1'
    rw [add_zero] at h0B1
    have hAT_lo : c_A * ‖ξ1 - ξ2‖ ≤ ‖A_T v1 (ξ1 - ξ2)‖ := (hBox_est _ h0B1).1 (ξ1 - ξ2)
    have hΔξ_le : c_A * ‖ξ1 - ξ2‖ ≤ (c_A / 4) * ‖ξ1 - ξ2‖ + (c_A / (16 * M_T)) * ‖v1 - v2‖ := by
      have hfirst : ‖euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) -
          euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1)))‖ ≤ (c_A / (16 * M_T)) * ‖v1 - v2‖ := by
        rw [hEq1, norm_sub_rev]; exact hv_step1
      have htri := norm_add_le
        (euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) - euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))))
        (A_T v1 (ξ1 - ξ2) - (euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) - euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1)))))
      rw [add_sub_cancel, map_sub,
        show (A_T v1 ξ1 - A_T v1 ξ2) -
            (euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) - euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1)))) =
          -((euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ1, v1))) - A_T v1 ξ1) -
            (euc4FstCLM (Ψ_C (euc2ProdToEuc4 (ξ2, v1))) - A_T v1 ξ2)) by abel,
        norm_neg] at htri
      rw [map_sub] at hAT_lo
      linarith only [hAT_lo, htri, hξ_step1, hfirst]
    have hmul : (c_A / (16 * M_T)) * ‖v1 - v2‖ ≤ (c_A / 8) * ‖ξ1 - ξ2‖ := by
      have hpos : 0 ≤ c_A / (16 * M_T) := by positivity
      calc (c_A / (16 * M_T)) * ‖v1 - v2‖ ≤ (c_A / (16 * M_T)) * (2 * M_T * ‖ξ1 - ξ2‖) :=
            mul_le_mul_of_nonneg_left hΔv_le hpos
        _ = (c_A / 8) * ‖ξ1 - ξ2‖ := by field_simp [hMT0.ne']; ring
    have hξ_eq : ξ1 = ξ2 := sub_eq_zero.mp (norm_le_zero_iff.mp
      (by nlinarith only [hΔξ_le, hmul, hcA, norm_nonneg (ξ1 - ξ2)]))
    have hv_eq : v1 = v2 := sub_eq_zero.mp (norm_le_zero_iff.mp
      (by rw [hξ_eq, sub_self, norm_zero, mul_zero] at hΔv_le; exact hΔv_le))
    rw [hξ_eq, hv_eq]
  -- Assemble open `U_C := U_0 ∩ {z | Bijective (fderiv Ψ_C z)}` + boundary & error bounds:
  let U_C : Set Euc4 := U_0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Ψ_C z)}
  refine ⟨U_C, childBAnn_isOpen_bij_fderiv4D hU0_open hΨC_cd,
    fun z hz => ⟨hBox_U0 hz, hBij_box z hz⟩,
    hΨC_cd.mono inter_subset_left, fun z hz => hz.2, hInj_box, ?_, ?_, ?_⟩
  · intro ξ v hv
    dsimp only [Ψ_C]
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ_0 v hv, zero_smul, zero_smul, add_zero, add_zero]
  · intro ξ v hv
    dsimp only [Ψ_C]
    rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ_1 v hv, one_smul, one_smul]
    conv_rhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T (euc2ProdToEuc4 (q_ex + ξ, v)))]
    congr 1; exact Prod.ext
      (by change _ = euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))); abel_nf)
      (by change _ = euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))); abel_nf)
  · intro ξ hξ v hv
    have hξ' : ‖ξ‖ ≤ δ_tor := mem_closedBall_zero_iff.mp hξ
    have hv' : ‖v‖ ≤ r_mid_1 := mem_closedBall_zero_iff.mp hv
    have h0B := hInBox (ξ := 0) (by rw [norm_zero]; exact hδtor0.le) hv'
    rw [add_zero] at h0B
    refine ⟨?_, ?_⟩
    · dsimp only [Ψ_C]
      rw [childBAnn_euc4Fst_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, add_assoc, add_sub_cancel_left]
      have hATξ : ‖A_T v ξ‖ ≤ M_T * δ_tor :=
        ((ContinuousLinearMap.le_opNorm (A_T v) ξ).trans
          (mul_le_mul_of_nonneg_right ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h0B).2.1) (norm_nonneg ξ))).trans
          (mul_le_mul_of_nonneg_left hξ' hMT0.le)
      have hR1 : ‖χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ)‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
        have hδ1 : δ_tor ≤ 1 := by
          have : M_T * δ_tor ≤ 1 / 16 := hSmall_δ1.trans ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith only [this, hMT1, hδtor0]
        have hsq : ‖ξ‖ ^ 2 ≤ δ_tor := by nlinarith only [hξ', hδ1, norm_nonneg ξ]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
          ((hR1_bd hξ' hv').trans (mul_le_mul_of_nonneg_left hsq hMT0.le))
      exact (norm_add_le _ _).trans (by linarith only [hATξ, hR1])
    · dsimp only [Ψ_C]
      rw [childBAnn_euc4Snd_mk, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
        ((hR2_bd hξ' hv').trans (mul_le_mul_of_nonneg_left hξ' hMT0.le))

end SeamPhaseC

#print axioms childBWire_seamTransition_phaseC_regular

end Poincare4DModern.Core
