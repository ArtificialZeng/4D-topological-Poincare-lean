import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A2: Unified Phase-BC Taylor Contraction
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A2_PhaseBCTaylor4D`)

Unifies Phase B (`ψ`, normal blend from `id` to `T_2(q_ex, ·)`) and Phase C (`χ_C`, Taylor
homotopy from `(T_1(q_ex, v) + A_T(q_ex, v) ξ, T_2(q_ex, v))` to exact `T(q_ex + ξ, v)`) into
a single `C^∞` map `Ψ_BC` on `childBAnnProdBox 0 δ_tor r_mid`, proving `fderiv`-bijectivity and
global `InjOn` via `childBAnn_phaseBC_bij_and_inj` (`ChildBAnn_02A1_SeamBlendAndTaylor4D`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PhaseBCTaylor

set_option maxHeartbeats 250000 in
/-- `ξ`-derivative, Lipschitz, and value estimates for Phase-C Taylor remainder `R₁`. -/
private lemma childBAnn_phaseBC_R1_bounds
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T r_mid δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_in_Wt : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t)
    (hMT1 : 1 ≤ M_T) (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4) (hrm_le : r_mid ≤ 1 + ε_0)
    (hfd_lip : ∀ a ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ b ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖)
    (hSmall_δ1 : M_T * δ_tor ≤ c_A / 4) :
    let R₁ : Euc 2 → Euc 2 → Euc 2 := fun ξ v =>
      euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ))
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      (∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₁ x v) L ξ ∧ ‖L‖ ≤ c_A / 4) ∧
      ‖R₁ ξ v‖ ≤ (M_T * δ_tor) * δ_tor) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₁ ξ₁ v - R₁ ξ₂ v‖ ≤ (c_A / 4) * ‖ξ₁ - ξ₂‖) := by
  intro R₁
  have hInBox : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun ξ hξ v hv =>
    ⟨(q_ex + ξ, v), ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex, mem_closedBall_zero_iff.mp hξ]),
      Metric.closedBall_subset_closedBall hrm_le hv⟩, rfl⟩
  have hInBox0 : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
    fun v hv => by simpa only [add_zero] using hInBox 0 (mem_closedBall_self hδtor0.le) v hv
  have hR1_d : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      HasFDerivAt (fun x => R₁ x v)
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) ξ ∧
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)‖ ≤ M_T * δ_tor := fun v hv ξ hξ => by
    have hTd := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt (hInBox ξ hξ v hv)))).differentiableAt (by simp)).hasFDerivAt
    let A0 : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    have hraw := ((euc4FstCLM.hasFDerivAt.comp ξ (hTd.comp ξ (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub_const
      (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))))).sub A0.hasFDerivAt
    have hd : HasFDerivAt (fun x => R₁ x v)
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) ξ :=
      hraw.congr_fderiv (by ext h; simp only [A0, ContinuousLinearMap.comp_apply, sub_apply, map_sub])
    refine ⟨hd, (childBAnn_opNorm_fst_inl _).trans ((hfd_lip _ (hInBox ξ hξ v hv) _ (hInBox0 v hv)).trans ?_)⟩
    rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) (by linarith)
  have hR1_lip : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₁ ξ₁ v - R₁ ξ₂ v‖ ≤ (M_T * δ_tor) * ‖ξ₁ - ξ₂‖ := fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
    (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le (f := fun x => R₁ x v)
      (fun x hx => (hR1_d v hv x hx).1.differentiableAt)
      (fun x hx => by rw [(hR1_d v hv x hx).1.fderiv]; exact (hR1_d v hv x hx).2) hξ₂ hξ₁
  have hR1_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖R₁ ξ v‖ ≤ (M_T * δ_tor) * δ_tor := fun v hv ξ hξ => by
    have h1 := hR1_lip v hv ξ hξ 0 (mem_closedBall_self hδtor0.le)
    have h0 : R₁ 0 v = 0 := by dsimp only [R₁]; rw [add_zero, sub_self, map_zero, map_zero, map_zero, sub_zero]
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) (by positivity))
  exact ⟨fun v hv ξ hξ => ⟨⟨_, (hR1_d v hv ξ hξ).1, (hR1_d v hv ξ hξ).2.trans hSmall_δ1⟩, hR1_val v hv ξ hξ⟩,
    fun v hv ξ₁ hξ₁ ξ₂ hξ₂ => (hR1_lip v hv ξ₁ hξ₁ ξ₂ hξ₂).trans (mul_le_mul_of_nonneg_right hSmall_δ1 (norm_nonneg _))⟩

set_option maxHeartbeats 250000 in
/-- `ξ`-derivative, Lipschitz, and value estimates for Phase-C Taylor remainder `R₂`. -/
private lemma childBAnn_phaseBC_R2_bounds
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 M_T r_mid δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_in_Wt : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t)
    (hMT1 : 1 ≤ M_T) (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4) (hrm_le : r_mid ≤ 1 + ε_0)
    (hBox_d1 : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ‖fderiv ℝ T q‖ ≤ M_T) :
    let R₂ : Euc 2 → Euc 2 → Euc 2 := fun ξ v =>
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      (∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₂ x v) L ξ ∧ ‖L‖ ≤ M_T) ∧
      ‖R₂ ξ v‖ ≤ M_T * δ_tor) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₂ ξ₁ v - R₂ ξ₂ v‖ ≤ M_T * ‖ξ₁ - ξ₂‖) := by
  intro R₂
  have hInBox : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun ξ hξ v hv =>
    ⟨(q_ex + ξ, v), ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex, mem_closedBall_zero_iff.mp hξ]),
      Metric.closedBall_subset_closedBall hrm_le hv⟩, rfl⟩
  have hR2_d : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      HasFDerivAt (fun x => R₂ x v)
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4)) ξ ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4)‖ ≤ M_T := fun v hv ξ hξ => by
    have hTd := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt (hInBox ξ hξ v hv)))).differentiableAt (by simp)).hasFDerivAt
    exact ⟨(euc4SndCLM.hasFDerivAt.comp ξ (hTd.comp ξ (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub_const
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))),
      (childBAnn_opNorm_snd_inl _).trans (hBox_d1 _ (hInBox ξ hξ v hv))⟩
  have hR2_lip : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₂ ξ₁ v - R₂ ξ₂ v‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
    (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le (f := fun x => R₂ x v)
      (fun x hx => (hR2_d v hv x hx).1.differentiableAt)
      (fun x hx => by rw [(hR2_d v hv x hx).1.fderiv]; exact (hR2_d v hv x hx).2) hξ₂ hξ₁
  have hR2_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖R₂ ξ v‖ ≤ M_T * δ_tor := fun v hv ξ hξ => by
    have h1 := hR2_lip v hv ξ hξ 0 (mem_closedBall_self hδtor0.le)
    have h0 : R₂ 0 v = 0 := by dsimp only [R₂]; rw [add_zero, sub_self]
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) (by linarith))
  exact ⟨fun v hv ξ hξ => ⟨⟨_, (hR2_d v hv ξ hξ).1, (hR2_d v hv ξ hξ).2⟩, hR2_val v hv ξ hξ⟩, hR2_lip⟩

set_option maxHeartbeats 600000 in
/-- `v`-derivative bounds for blended Phase-C components `(F₁, χ_C • R₂)`. -/
private lemma childBAnn_phaseBC_v_bounds
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T C_χ r_mid δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_in_Wt : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t)
    (hMT1 : 1 ≤ M_T) (hCχ0 : 0 ≤ C_χ)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4)
    (hrm1 : 1 < r_mid) (hrm_le : r_mid ≤ 1 + ε_0)
    (hBox_d2 : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hfd_lip : ∀ a ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ b ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖)
    (hC1_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ c_A / (32 * M_T))
    (hSmall_δ16 : M_T * δ_tor ≤ 1 / 16)
    (hSmall_δ2 : C_χ * (M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + C_χ * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T))
    {χ_C : Euc 2 → ℝ} (hχC_cd : ContDiff ℝ ∞ χ_C)
    (hχC_01 : ∀ v : Euc 2, 0 ≤ χ_C v ∧ χ_C v ≤ 1)
    (hχC_n : ∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ C_χ)
    (hR1_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ))‖ ≤ (M_T * δ_tor) * δ_tor)
    (hR2_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ M_T * δ_tor)
    {ξ v : Euc 2} (hξ : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor) (hv : v ∈ Metric.closedBall (0 : Euc 2) r_mid) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun w =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))).comp childBAnnInl4)
    let R₁ : Euc 2 → Euc 2 → Euc 2 := fun x w =>
      euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, w))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) - A_T w x
    let R₂ : Euc 2 → Euc 2 → Euc 2 := fun x w =>
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, w))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w)))
    DifferentiableAt ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ + χ_C w • R₁ ξ w) v ∧
    ‖fderiv ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ + χ_C w • R₁ ξ w) v‖ ≤ c_A / (16 * M_T) ∧
    DifferentiableAt ℝ (fun w => χ_C w • R₂ ξ w) v ∧
    ‖fderiv ℝ (fun w => χ_C w • R₂ ξ w) v‖ ≤ 1 / 4 := by
  intro A_T R₁ R₂
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hInBox : euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
    ⟨(q_ex + ξ, v), ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex, mem_closedBall_zero_iff.mp hξ]),
      Metric.closedBall_subset_closedBall hrm_le hv⟩, rfl⟩
  have hInBox0 : euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
    ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, Metric.closedBall_subset_closedBall hrm_le hv⟩, rfl⟩
  have hT0d := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt hInBox0))).differentiableAt (by simp)).hasFDerivAt
  have hT1d := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt hInBox))).differentiableAt (by simp)).hasFDerivAt
  have hfd_T0d := ((hTfd_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt hInBox0))).differentiableAt (by simp)).hasFDerivAt.comp
    v (childBAnn_hasFDerivAt_prod_inr q_ex v)
  let L_AT : Euc 2 →L[ℝ] Euc 2 :=
    euc4FstCLM.comp ((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
      ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4))
  have hATξ_d : HasFDerivAt (fun w => A_T w ξ) L_AT v :=
    euc4FstCLM.hasFDerivAt.comp v ((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).hasFDerivAt.comp v hfd_T0d)
  let L_T0 : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)
  let L_T1 : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)
  have hT0_1d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w)))) L_T0 v :=
    euc4FstCLM.hasFDerivAt.comp v (hT0d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v))
  have hT1_1d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w)))) L_T1 v :=
    euc4FstCLM.hasFDerivAt.comp v (hT1d.comp v (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
  have hF1_d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ + χ_C w • R₁ ξ w)
      ((L_T0 + L_AT) + (χ_C v • (L_T1 - L_T0 - L_AT) + (fderiv ℝ χ_C v).smulRight (R₁ ξ v))) v := by
    have hR1_dv : HasFDerivAt (R₁ ξ) (L_T1 - L_T0 - L_AT) v := (hT1_1d.sub hT0_1d).sub hATξ_d
    have hsm : HasFDerivAt (fun w => χ_C w • R₁ ξ w) (χ_C v • (L_T1 - L_T0 - L_AT) + (fderiv ℝ χ_C v).smulRight (R₁ ξ v)) v :=
      ((hχC_cd.differentiable (by simp) v).hasFDerivAt.smul hR1_dv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact (hT0_1d.add hATξ_d).add hsm
  have hR2_dv : HasFDerivAt (R₂ ξ)
      (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
        fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
    ((euc4SndCLM.hasFDerivAt.comp v (hT1d.comp v (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))).sub
      (euc4SndCLM.hasFDerivAt.comp v (hT0d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v)))).congr_fderiv
      (by ext h; simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub])
  have hprod : HasFDerivAt (fun w => χ_C w • R₂ ξ w)
      (χ_C v • euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
        fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) +
        (fderiv ℝ χ_C v).smulRight (R₂ ξ v)) v :=
    ((hχC_cd.differentiable (by simp) v).hasFDerivAt.smul hR2_dv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine ⟨hF1_d.differentiableAt, ?_, hprod.differentiableAt, ?_⟩
  · rw [hF1_d.fderiv]
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := Metric.closedBall_subset_closedBall hrm_le hv
    have hb1 : ‖L_T0‖ ≤ c_A / (32 * M_T) := by
      have hmax : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith [mem_closedBall_zero_iff.mp hv])
      exact ((hC1_bd v hv_eps).trans (by gcongr)).trans hSmall_B1
    have hbAT : ‖L_AT‖ ≤ M_T * δ_tor := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      have hL : L_AT h = euc4FstCLM ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)) (childBAnnInr4 h)) (childBAnnInl4 ξ)) := rfl
      rw [hL]
      calc ‖euc4FstCLM ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)) (childBAnnInr4 h)) (childBAnnInl4 ξ))‖
          ≤ ‖(fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v)) (childBAnnInr4 h)) (childBAnnInl4 ξ)‖ := childBAnn_euc4Fst_norm_le _
        _ ≤ (‖fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))‖ * ‖childBAnnInr4 h‖) * ‖childBAnnInl4 ξ‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (M_T * (1 * ‖h‖)) * (1 * δ_tor) := by
            gcongr
            · exact hBox_d2 _ hInBox0
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inr4 (norm_nonneg h))
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul childBAnn_clm_opNorm_le_one_inl4 (mem_closedBall_zero_iff.mp hξ) (norm_nonneg _) zero_le_one)
        _ = M_T * δ_tor * ‖h‖ := by ring
    have hbDiff : ‖L_T1 - L_T0‖ ≤ M_T * δ_tor := by
      refine (childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _).trans
        ((hfd_lip _ hInBox _ hInBox0).trans ?_)
      rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) (by linarith)
    have hbSmulR : ‖(fderiv ℝ χ_C v).smulRight (R₁ ξ v)‖ ≤ (C_χ * δ_tor) * (M_T * δ_tor) :=
      (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul (hχC_n v) (hR1_val v hv ξ hξ) (norm_nonneg _) hCχ0).trans_eq (by ring))
    have hbχR1 : ‖χ_C v • (L_T1 - L_T0 - L_AT)‖ ≤ 2 * (M_T * δ_tor) := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans ((norm_sub_le _ _).trans (by linarith))
    have htri1 := norm_add_le (L_T0 + L_AT) (χ_C v • (L_T1 - L_T0 - L_AT) + (fderiv ℝ χ_C v).smulRight (R₁ ξ v))
    have htri2 := norm_add_le L_T0 L_AT
    have htri3 := norm_add_le (χ_C v • (L_T1 - L_T0 - L_AT)) ((fderiv ℝ χ_C v).smulRight (R₁ ξ v))
    have hsum_eq : M_T * δ_tor + 2 * (M_T * δ_tor) + (C_χ * δ_tor) * (M_T * δ_tor) =
        (3 + C_χ * δ_tor) * (M_T * δ_tor) := by ring
    have hhalf_eq : c_A / (32 * M_T) + c_A / (32 * M_T) = c_A / (16 * M_T) := by ring
    linarith [hSmall_δ3]
  · rw [hprod.fderiv]
    have hb1 : ‖χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
        fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4))‖ ≤ M_T * δ_tor := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
        ((childBAnn_opNorm_snd_inr _).trans ((hfd_lip _ hInBox _ hInBox0).trans ?_))
      rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) (by linarith)
    have hb2 : ‖(fderiv ℝ χ_C v).smulRight (R₂ ξ v)‖ ≤ 1 / 8 :=
      (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul (hχC_n v) (hR2_val v hv ξ hξ) (norm_nonneg _) hCχ0).trans hSmall_δ2)
    exact (norm_add_le _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- **Unified Phase-BC Seam-Transition Map (`childBAnn_seamTransition_phaseBC_regular`)**:
Unifies Phase B (`ψ`) and Phase C (`χ_C` Taylor homotopy into exact `T`) on
`closedBall 0 δ_tor × closedBall 0 r_mid`, proving `ContDiffOn`, `fderiv`-bijectivity, and
global `InjOn` via the two-block `(v, ξ)` contraction estimate. -/
theorem childBAnn_seamTransition_phaseBC_regular
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_0 / 4)
    (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid) (hrm_le : r_mid ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (hSmall_δ1 : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) ((r_mid - r_mid_1) / 4)))
    (hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (M_T * δ_tor) ≤ 1 / 8)
    (hSmall_δ3 : (3 + 2 * M_st / (r_mid_1 - r_end) * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T)) :
    let Δ_B := r_mid - r_mid_1
    let Δ_C := r_mid_1 - r_end
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid_1 + Δ_B / 4)) / (Δ_B / 2))
    let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
    let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
    let Ψ_BC : Euc4 → Euc4 := fun z =>
      let ξ := euc4FstCLM z
      let v := euc4SndCLM z
      euc2ProdToEuc4
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
          χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
         ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
    ∃ U_BC : Set Euc4,
      IsOpen U_BC ∧
      childBAnnProdBox 0 δ_tor r_mid ⊆ U_BC ∧
      ContDiffOn ℝ ∞ Ψ_BC U_BC ∧
      (∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Ψ_BC z)) ∧
      Set.InjOn Ψ_BC (childBAnnProdBox 0 δ_tor r_mid) ∧
      (∀ ξ v : Euc 2, r_mid - Δ_B / 4 ≤ ‖v‖ →
        Ψ_BC (euc2ProdToEuc4 (ξ, v)) =
          euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ, v)) ∧
      (∀ ξ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 →
        Ψ_BC (euc2ProdToEuc4 (ξ, v)) = T (euc2ProdToEuc4 (q_ex + ξ, v))) ∧
      (∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
        ‖euc4FstCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤
          2 * M_T * δ_tor ∧
        ‖euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v))) - v‖ ≤
          2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
        (‖v‖ < r_mid → ‖euc4SndCLM (Ψ_BC (euc2ProdToEuc4 (ξ, v)))‖ < r_mid)) := by
  intro Δ_B Δ_C A_T χ_B χ_C ψ Ψ_BC
  have hΔB : 0 < Δ_B := sub_pos.mpr hrm
  have hΔC : 0 < Δ_C := sub_pos.mpr hrm1
  have hδ1_16 : M_T * δ_tor ≤ 1 / 16 := (hSmall_δ1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ1_ΔB : M_T * δ_tor ≤ Δ_B / 4 := (hSmall_δ1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hψ_res :=
    childBAnn_seamTransition_normalBlend_diffeo T hWt_open hT_cd hBox_sub
      hδ0 hε0 hMT1 hMst1 hMst (Metric.closedBall_subset_closedBall (by linarith) hqex)
      (by linarith) hrm hrm_le (fun v hv => (hDeriv_bd v hv).2.1) (fun v hv => (hDeriv_bd v hv).2.2)
      (hSmall_B1.trans (min_le_left _ _)) hSmall_B2
  change ContDiffOn ℝ ∞ ψ (Metric.ball (0 : Euc 2) (1 + 2 * ε_0)) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖fderiv ℝ (fun w => ψ w - w) v‖ ≤ 1 / 4 ∧
      (∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖) ∧
      Function.Bijective (fderiv ℝ ψ v)) ∧
    (∀ v₁ ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (3 / 4 : ℝ) * ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_mid_1 + Δ_B / 4 → ψ v = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) ∧
    (∀ v : Euc 2, r_mid - Δ_B / 4 ≤ ‖v‖ → ψ v = v) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖ψ v - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) at hψ_res
  obtain ⟨hψ_cd, hψ_fd, hψ_bilip, hψ_lo, hψ_hi, hψ_err⟩ := hψ_res
  have hχC := childBAnn_radialCutoff_props (r_a := r_end + Δ_C / 4) (r_b := r_mid_1 - Δ_C / 4) (M_st := M_st)
    (by linarith) (by dsimp only [Δ_C]; linarith) hMst (by linarith)
  rw [show (r_mid_1 - Δ_C / 4) - (r_end + Δ_C / 4) = Δ_C / 2 by dsimp only [Δ_C]; ring] at hχC
  change ContDiff ℝ ∞ χ_C ∧ (∀ v : Euc 2, 0 ≤ χ_C v ∧ χ_C v ≤ 1) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_end + Δ_C / 4 → χ_C v = 1) ∧
    (∀ v : Euc 2, r_mid_1 - Δ_C / 4 ≤ ‖v‖ → χ_C v = 0) ∧
    (∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ M_st / (Δ_C / 2)) at hχC
  obtain ⟨hχC_cd, hχC_01, hχC_1, hχC_0, hχC_fd⟩ := hχC
  have hχC_n : ∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ 2 * M_st / Δ_C := fun v => by
    have := hχC_fd v; rwa [div_div_eq_mul_div, mul_comm M_st 2] at this
  let U_0 : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < δ_0 / 2 ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0}
  have hU0_open : IsOpen U_0 := (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBox_sub_U0 : childBAnnProdBox 0 δ_tor r_mid ⊆ U_0 := by
    rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    exact ⟨by rw [childBAnn_euc4Fst_mk]; linarith [mem_closedBall_zero_iff.mp hξ], by rw [childBAnn_euc4Snd_mk]; linarith [mem_closedBall_zero_iff.mp hv]⟩
  have hqex_add_mem : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W_t := fun z hz =>
    hBox_sub ⟨(q_ex + euc4FstCLM z, euc4SndCLM z), ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex, hz.1]),
      mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hqex_v_mem : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W_t := fun z hz =>
    hBox_sub ⟨(q_ex, euc4SndCLM z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex, mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hBox_in_Wt : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hBox_sub ⟨(x, y), ⟨Metric.closedBall_subset_closedBall (by linarith) hx, Metric.closedBall_subset_closedBall (by linarith) hy⟩, rfl⟩
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ_BC U_0 := by
    have hmap0 : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex, euc4SndCLM z)) :=
      euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)
    have hmap1 : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z)) :=
      euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
    have hT0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap0.contDiffOn hqex_v_mem
    have hT1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap1.contDiffOn hqex_add_mem
    have hAT_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z)) U_0 :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)) euc4FstCLM).contDiff.comp_contDiffOn
        (((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInl4).contDiff.comp_contDiffOn
          (hTfd_cd.comp hmap0.contDiffOn hqex_v_mem))
    have hATξ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z) (euc4FstCLM z)) U_0 :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc 2) (F := Euc 2)).contDiff.comp_contDiffOn
        (hAT_cd.prodMk euc4FstCLM.contDiff.contDiffOn)
    have hχCz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => χ_C (euc4SndCLM z)) U_0 :=
      (hχC_cd.comp euc4SndCLM.contDiff).contDiffOn
    have hψz_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ψ (euc4SndCLM z)) U_0 :=
      hψ_cd.comp euc4SndCLM.contDiff.contDiffOn fun z hz => mem_ball_zero_iff.mpr hz.2
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((((euc4FstCLM.contDiff.comp_contDiffOn hT0_cd).add hATξ_cd).add
        (hχCz_cd.smul (((euc4FstCLM.contDiff.comp_contDiffOn hT1_cd).sub
          (euc4FstCLM.contDiff.comp_contDiffOn hT0_cd)).sub hATξ_cd))).prodMk
        (hψz_cd.add (hχCz_cd.smul ((euc4SndCLM.contDiff.comp_contDiffOn hT1_cd).sub
          (euc4SndCLM.contDiff.comp_contDiffOn hT0_cd)))))
  have hfd_lip : ∀ a ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ b ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖ := fun a ha b hb =>
    childBAnn_fderiv_lip_on_prodBox hWt_open hT_cd hBox_in_Wt (fun q hq => (hBox_est q hq).2.2) ha hb
  obtain ⟨hR1_pt, hR1_lip⟩ := childBAnn_phaseBC_R1_bounds T hWt_open hT_cd hBox_in_Wt
    hMT1 hqex hδtor0 hδtor_le hrm_le hfd_lip (hSmall_δ1.trans (min_le_left _ _))
  obtain ⟨hR2_pt, hR2_lip⟩ := childBAnn_phaseBC_R2_bounds T hWt_open hT_cd hBox_in_Wt
    hMT1 hqex hδtor0 hδtor_le hrm_le (fun q hq => (hBox_est q hq).2.1)
  have hF_dv : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ +
        χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) - A_T w ξ)) v ∧
      ‖fderiv ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) + A_T w ξ +
        χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) - A_T w ξ)) v‖ ≤ c_A / (16 * M_T) ∧
      DifferentiableAt ℝ (fun w => χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))) v ∧
      ‖fderiv ℝ (fun w => χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))) v‖ ≤ 1 / 4 :=
    fun ξ hξ v hv => childBAnn_phaseBC_v_bounds T hWt_open hT_cd hBox_in_Wt
      hMT1 (by positivity) hqex hδtor0 hδtor_le (by linarith) hrm_le
      (fun q hq => (hBox_est q hq).2.2) hfd_lip (fun w hw => (hDeriv_bd w hw).1)
      (hSmall_B1.trans (min_le_right _ _)) hδ1_16 hSmall_δ2 hSmall_δ3 hχC_cd hχC_01 hχC_n
      (fun w hw x hx => (hR1_pt w hw x hx).2) (fun w hw x hx => (hR2_pt w hw x hx).2) hξ hv
  have hΨ_split : ∀ ξ v : Euc 2, Ψ_BC (euc2ProdToEuc4 (ξ, v)) =
      euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
        χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
        ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))) := fun ξ v => by
    dsimp only [Ψ_BC]; rw [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
  have hInBox0 : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun v hv =>
    ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      Metric.closedBall_subset_closedBall hrm_le hv⟩, rfl⟩
  obtain ⟨hΨ_bij_box, hΨ_inj⟩ := childBAnn_phaseBC_bij_and_inj
    (T₁ := fun v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))) (ψ := ψ) (A_T := A_T) (χ_C := χ_C)
    (R₁ := fun ξ v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
      euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ)
    (R₂ := fun ξ v => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))
    hcA hMT1 hU0_open hBox_sub_U0 hΨ_cd hχC_01
    (fun v hv => (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])))).differentiableAt (by simp))
    (fun v hv => (hψ_fd v hv).2.1) hψ_bilip
    (fun v hv => (hBox_est _ (hInBox0 v hv)).1) hΨ_split
    (fun v hv ξ hξ => (hR1_pt v hv ξ hξ).1) hR1_lip (fun v hv ξ hξ => (hR2_pt v hv ξ hξ).1) hR2_lip
    (fun ξ hξ v hv => ⟨(hF_dv ξ hξ v hv).1, (hF_dv ξ hξ v hv).2.1⟩)
    (fun ξ hξ v hv => ⟨(hF_dv ξ hξ v hv).2.2.1, (hF_dv ξ hξ v hv).2.2.2⟩)
  refine ⟨U_0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ Ψ_BC z)},
    childBAnn_isOpen_bij_fderiv4D hU0_open hΨ_cd, fun z hz => ⟨hBox_sub_U0 hz, hΨ_bij_box z hz⟩,
    hΨ_cd.mono inter_subset_left, fun _ hz => hz.2, hΨ_inj, ?_, ?_, ?_⟩
  · intro ξ v hv
    rw [hΨ_split, hχC_0 v (by dsimp only [Δ_B, Δ_C] at *; linarith), zero_smul, zero_smul, add_zero, add_zero, hψ_hi v hv]
  · intro ξ v hv
    rw [hΨ_split, hχC_1 v hv, one_smul, one_smul, hψ_lo v (by dsimp only [Δ_B, Δ_C] at *; linarith)]
    have h1 : euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) := by abel
    have h2 : euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) +
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) := by abel
    rw [h1, h2]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro ξ hξ v hv
    rw [hΨ_split, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    let r1 : Euc 2 := euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ
    let r2 : Euc 2 := euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))
    have hR1_v : ‖r1‖ ≤ (M_T * δ_tor) * δ_tor := (hR1_pt v hv ξ hξ).2
    have hR2_v : ‖r2‖ ≤ M_T * δ_tor := (hR2_pt v hv ξ hξ).2
    have hF1_err : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ + χ_C v • r1 -
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ 2 * M_T * δ_tor := by
      rw [add_assoc, add_sub_cancel_left]
      have ha : ‖A_T v ξ‖ ≤ M_T * δ_tor :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ (hInBox0 v hv)).2.1)
          (mem_closedBall_zero_iff.mp hξ) (norm_nonneg _) (by linarith))
      have hb : ‖χ_C v • r1‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
        have hδ1 : δ_tor ≤ 1 := by nlinarith only [hδ1_16, hMT1, hδtor0]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans (hR1_v.trans (mul_le_of_le_one_right (by positivity) hδ1))
      exact (norm_add_le _ _).trans (by linarith)
    have hF2_err : ‖ψ v + χ_C v • r2 - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor := by
      rw [show ψ v + χ_C v • r2 - v = (ψ v - v) + χ_C v • r2 by abel]
      have hb : ‖χ_C v • r2‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans hR2_v
      exact (norm_add_le _ _).trans (add_le_add (hψ_err v hv) hb)
    refine ⟨hF1_err, hF2_err, fun hvlt => ?_⟩
    by_cases hhi : r_mid - Δ_B / 4 ≤ ‖v‖
    · rw [hχC_0 v (by dsimp only [Δ_B, Δ_C] at *; linarith), zero_smul, add_zero, hψ_hi v hhi]; exact hvlt
    · have hψ_small : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) ≤ Δ_B / 16 := by
        have h2 : (2 / Δ_B) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 :=
          le_trans (by gcongr; nlinarith only [hMst1]) hSmall_B2
        have h3 := mul_le_mul_of_nonneg_left h2 hΔB.le
        rw [show Δ_B * (2 / Δ_B * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2))) =
          2 * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) by field_simp [hΔB.ne']] at h3; linarith
      by_cases hmid1 : r_mid_1 ≤ ‖v‖
      · rw [hχC_0 v (by dsimp only [Δ_C]; linarith), zero_smul, add_zero]
        have htri := norm_add_le (ψ v - v) v; rw [sub_add_cancel] at htri; linarith [hψ_err v hv, not_le.mp hhi]
      · have htri := norm_add_le (ψ v + χ_C v • r2 - v) v; rw [sub_add_cancel] at htri
        dsimp only [Δ_B] at hψ_small hδ1_ΔB; linarith [hF2_err, not_le.mp hmid1]

end PhaseBCTaylor

#print axioms childBAnn_seamTransition_phaseBC_regular

end Poincare4DModern.Core
