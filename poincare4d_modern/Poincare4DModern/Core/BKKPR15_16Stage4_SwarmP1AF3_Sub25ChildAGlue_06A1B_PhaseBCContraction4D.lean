import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A1_RadialReverseAndUntwist4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 06A1B: Phase-BC Two-Block Contraction
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A1B_PhaseBCContraction4D`)

Provides the abstract two-block `(ξ, v)` contraction lemma `sub25ChildAGlue_phaseBC_bij_and_inj`
proving pointwise `fderiv`-bijectivity and global `InjOn` on `childBAnnProdBox 0 δ_tor r_mid`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Abstract two-block `(ξ, v)` contraction yielding `fderiv`-bijectivity and global `InjOn` for
`Ψ_BC(ξ, v) = (T₁(v) + A_T(v) ξ + χ_C(v) • R₁(ξ, v), ψ(v) + χ_C(v) • R₂(ξ, v))`. -/
theorem sub25ChildAGlue_phaseBC_bij_and_inj
    {T₁ ψ : Euc 2 → Euc 2} {A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2)}
    {χ_C : Euc 2 → ℝ} {R₁ R₂ : Euc 2 → Euc 2 → Euc 2}
    {Ψ_BC : Euc4 → Euc4} {U_0 : Set Euc4}
    {c_A M_T δ_tor r_mid : ℝ}
    (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hU0_open : IsOpen U_0) (hBox_U0 : childBAnnProdBox 0 δ_tor r_mid ⊆ U_0)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ_BC U_0)
    (hχC_01 : ∀ v : Euc 2, 0 ≤ χ_C v ∧ χ_C v ≤ 1)
    (hψ_diff : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, DifferentiableAt ℝ ψ v)
    (hψ_lo : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖)
    (hψ_bilip : ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (3 / 4 : ℝ) * ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖)
    (hA_lo : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ h : Euc 2, c_A * ‖h‖ ≤ ‖A_T v h‖)
    (hΨ_split : ∀ ξ v : Euc 2, Ψ_BC (euc2ProdToEuc4 (ξ, v)) =
      euc2ProdToEuc4 (T₁ v + A_T v ξ + χ_C v • R₁ ξ v, ψ v + χ_C v • R₂ ξ v))
    (hR1_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₁ x v) L ξ ∧ ‖L‖ ≤ c_A / 4)
    (hR1_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₁ ξ₁ v - R₁ ξ₂ v‖ ≤ (c_A / 4) * ‖ξ₁ - ξ₂‖)
    (hR2_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₂ x v) L ξ ∧ ‖L‖ ≤ M_T)
    (hR2_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₂ ξ₁ v - R₂ ξ₂ v‖ ≤ M_T * ‖ξ₁ - ξ₂‖)
    (hF1_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ (fun w => T₁ w + A_T w ξ + χ_C w • R₁ ξ w) v ∧
      ‖fderiv ℝ (fun w => T₁ w + A_T w ξ + χ_C w • R₁ ξ w) v‖ ≤ c_A / (16 * M_T))
    (hχR2_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ (fun w => χ_C w • R₂ ξ w) v ∧
      ‖fderiv ℝ (fun w => χ_C w • R₂ ξ w) v‖ ≤ 1 / 4) :
    (∀ z ∈ childBAnnProdBox 0 δ_tor r_mid, Function.Bijective (fderiv ℝ Ψ_BC z)) ∧
    Set.InjOn Ψ_BC (childBAnnProdBox 0 δ_tor r_mid) := by
  let F₁ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => T₁ v + A_T v ξ + χ_C v • R₁ ξ v
  let F₂ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => ψ v + χ_C v • R₂ ξ v
  have hMT0 : 0 < M_T := by linarith
  constructor
  · rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    suffices hinj : Function.Injective (fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    let hξv := euc4FstCLM h; let hv_v := euc4SndCLM h
    have hsplit : h = childBAnnInl4 hξv + childBAnnInr4 hv_v := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
      change euc2ProdToEuc4CLM (hξv, hv_v) = euc2ProdToEuc4CLM (hξv, 0) + euc2ProdToEuc4CLM (0, hv_v)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hdiff_Ψ := (hΨ_cd.contDiffAt (hU0_open.mem_nhds (hBox_U0 ⟨(ξ, v), ⟨hξ, hv⟩, rfl⟩))).differentiableAt (by simp)
    have hF1_eq0 : fderiv ℝ (fun x => F₁ x v) ξ hξv + fderiv ℝ (F₁ ξ) v hv_v = 0 := by
      have hl : HasFDerivAt (fun x => F₁ x v) (euc4FstCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4)) ξ := by
        have h1 := euc4FstCLM.hasFDerivAt.comp ξ (hdiff_Ψ.hasFDerivAt.comp ξ (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v ξ))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Fst_mk] using h1
      have hr : HasFDerivAt (F₁ ξ) (euc4FstCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4)) v := by
        have h1 := euc4FstCLM.hasFDerivAt.comp v (hdiff_Ψ.hasFDerivAt.comp v (childBAnn_hasFDerivAt_prod_inr ξ v))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Fst_mk] using h1
      rw [hl.fderiv, hr.fderiv]
      change euc4FstCLM (fderiv ℝ Ψ_BC _ (childBAnnInl4 hξv)) + euc4FstCLM (fderiv ℝ Ψ_BC _ (childBAnnInr4 hv_v)) = 0
      rw [← map_add, ← map_add, ← hsplit, hh, map_zero]
    have hF2_eq0 : fderiv ℝ (fun x => F₂ x v) ξ hξv + fderiv ℝ (F₂ ξ) v hv_v = 0 := by
      have hl : HasFDerivAt (fun x => F₂ x v) (euc4SndCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4)) ξ := by
        have h1 := euc4SndCLM.hasFDerivAt.comp ξ (hdiff_Ψ.hasFDerivAt.comp ξ (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v ξ))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Snd_mk] using h1
      have hr : HasFDerivAt (F₂ ξ) (euc4SndCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4)) v := by
        have h1 := euc4SndCLM.hasFDerivAt.comp v (hdiff_Ψ.hasFDerivAt.comp v (childBAnn_hasFDerivAt_prod_inr ξ v))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Snd_mk] using h1
      rw [hl.fderiv, hr.fderiv]
      change euc4SndCLM (fderiv ℝ Ψ_BC _ (childBAnnInl4 hξv)) + euc4SndCLM (fderiv ℝ Ψ_BC _ (childBAnnInr4 hv_v)) = 0
      rw [← map_add, ← map_add, ← hsplit, hh, map_zero]
    obtain ⟨L₁, hL1_d, hL1_bd⟩ := hR1_dξ v hv ξ hξ
    have hF1_dξ : HasFDerivAt (fun x => F₁ x v) (A_T v + χ_C v • L₁) ξ :=
      ((A_T v).hasFDerivAt.const_add (T₁ v)).add (hL1_d.const_smul (χ_C v))
    have hB1 : (3 / 4 : ℝ) * c_A * ‖hξv‖ ≤ (c_A / (16 * M_T)) * ‖hv_v‖ := by
      have hlo : (3 / 4 : ℝ) * c_A * ‖hξv‖ ≤ ‖fderiv ℝ (fun x => F₁ x v) ξ hξv‖ := by
        rw [hF1_dξ.fderiv, add_apply, smul_apply]
        have hb : ‖χ_C v • L₁ hξv‖ ≤ (c_A / 4) * ‖hξv‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
            ((ContinuousLinearMap.le_opNorm L₁ hξv).trans (mul_le_mul_of_nonneg_right hL1_bd (norm_nonneg _)))
        have htri := norm_add_le (A_T v hξv + χ_C v • L₁ hξv) (-(χ_C v • L₁ hξv))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith [hA_lo v hv hξv]
      have hhi : ‖fderiv ℝ (fun x => F₁ x v) ξ hξv‖ ≤ (c_A / (16 * M_T)) * ‖hv_v‖ := by
        rw [show fderiv ℝ (fun x => F₁ x v) ξ hξv = -(fderiv ℝ (F₁ ξ) v hv_v) from eq_neg_of_add_eq_zero_left hF1_eq0, norm_neg]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hF1_dv_bd ξ hξ v hv).2 (norm_nonneg _))
      exact hlo.trans hhi
    obtain ⟨L₂, hL2_d, hL2_bd⟩ := hR2_dξ v hv ξ hξ
    have hF2_dξ : HasFDerivAt (fun x => F₂ x v) (χ_C v • L₂) ξ :=
      (hL2_d.const_smul (χ_C v)).const_add (ψ v)
    have hF2_dv : fderiv ℝ (F₂ ξ) v = fderiv ℝ ψ v + fderiv ℝ (fun w => χ_C w • R₂ ξ w) v :=
      ((hψ_diff v hv).hasFDerivAt.add (hχR2_dv_bd ξ hξ v hv).1.hasFDerivAt).fderiv
    have hB2 : (1 / 2 : ℝ) * ‖hv_v‖ ≤ M_T * ‖hξv‖ := by
      have hlo : (1 / 2 : ℝ) * ‖hv_v‖ ≤ ‖fderiv ℝ (F₂ ξ) v hv_v‖ := by
        rw [hF2_dv, add_apply]
        have hb : ‖fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v‖ ≤ (1 / 4 : ℝ) * ‖hv_v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hχR2_dv_bd ξ hξ v hv).2 (norm_nonneg _))
        have htri := norm_add_le (fderiv ℝ ψ v hv_v + fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v)
          (-(fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith [hψ_lo v hv hv_v]
      have hhi : ‖fderiv ℝ (F₂ ξ) v hv_v‖ ≤ M_T * ‖hξv‖ := by
        rw [show fderiv ℝ (F₂ ξ) v hv_v = -(fderiv ℝ (fun x => F₂ x v) ξ hξv) from eq_neg_of_add_eq_zero_right hF2_eq0,
          norm_neg, hF2_dξ.fderiv, smul_apply, norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
          ((ContinuousLinearMap.le_opNorm L₂ hξv).trans (mul_le_mul_of_nonneg_right hL2_bd (norm_nonneg _)))
      exact hlo.trans hhi
    have hB1' : (3 / 4 : ℝ) * c_A * M_T * ‖hξv‖ ≤ (c_A / 16) * ‖hv_v‖ := by
      have h1 := mul_le_mul_of_nonneg_left hB1 hMT0.le
      have h2 : M_T * (c_A / (16 * M_T) * ‖hv_v‖) = (c_A / 16) * ‖hv_v‖ := by field_simp [hMT0.ne']
      linarith
    have hv0 : ‖hv_v‖ = 0 := le_antisymm (by nlinarith only [hB1', hB2, hcA, hMT0, norm_nonneg hv_v, norm_nonneg hξv]) (norm_nonneg _)
    have hξ0 : ‖hξv‖ = 0 := le_antisymm (by rw [hv0] at hB1; nlinarith only [hB1, hcA, hMT0, norm_nonneg hξv]) (norm_nonneg _)
    rw [hsplit, norm_eq_zero.mp hξ0, norm_eq_zero.mp hv0, map_zero, map_zero, add_zero]
  · rintro _ ⟨⟨ξ₁, v₁⟩, ⟨hξ₁, hv₁⟩, rfl⟩ _ ⟨⟨ξ₂, v₂⟩, ⟨hξ₂, hv₂⟩, rfl⟩ hEq
    have hF1_eq : F₁ ξ₁ v₁ = F₁ ξ₂ v₂ := by simpa [hΨ_split, childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq
    have hF2_eq : F₂ ξ₁ v₁ = F₂ ξ₂ v₂ := by simpa [hΨ_split, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have hB1 : (3 / 4 : ℝ) * c_A * ‖ξ₁ - ξ₂‖ ≤ (c_A / (16 * M_T)) * ‖v₁ - v₂‖ := by
      have hlo : (3 / 4 : ℝ) * c_A * ‖ξ₁ - ξ₂‖ ≤ ‖F₁ ξ₁ v₁ - F₁ ξ₂ v₁‖ := by
        have hdiff : F₁ ξ₁ v₁ - F₁ ξ₂ v₁ = A_T v₁ (ξ₁ - ξ₂) + χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁) := by
          dsimp only [F₁]; rw [map_sub, smul_sub]; abel
        rw [hdiff]
        have hb : ‖χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁)‖ ≤ (c_A / 4) * ‖ξ₁ - ξ₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hχC_01 v₁).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v₁).2).trans (hR1_lip_ξ v₁ hv₁ ξ₁ hξ₁ ξ₂ hξ₂)
        have htri := norm_add_le (A_T v₁ (ξ₁ - ξ₂) + χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁))
          (-(χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁)))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith [hA_lo v₁ hv₁ (ξ₁ - ξ₂)]
      have hhi : ‖F₁ ξ₁ v₁ - F₁ ξ₂ v₁‖ ≤ (c_A / (16 * M_T)) * ‖v₁ - v₂‖ := by
        rw [hF1_eq, norm_sub_rev]
        simpa only [norm_sub_rev] using (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le
          (f := F₁ ξ₂) (fun v hv => (hF1_dv_bd ξ₂ hξ₂ v hv).1) (fun v hv => (hF1_dv_bd ξ₂ hξ₂ v hv).2) hv₁ hv₂
      exact hlo.trans hhi
    have hB2 : (1 / 2 : ℝ) * ‖v₁ - v₂‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := by
      have hlo : (1 / 2 : ℝ) * ‖v₁ - v₂‖ ≤ ‖F₂ ξ₁ v₁ - F₂ ξ₁ v₂‖ := by
        have hdiff : F₂ ξ₁ v₁ - F₂ ξ₁ v₂ = (ψ v₁ - ψ v₂) + (χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂) := by
          dsimp only [F₂]; abel
        rw [hdiff]
        have hb : ‖χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
          simpa only [norm_sub_rev] using (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le
            (f := fun w => χ_C w • R₂ ξ₁ w) (fun v hv => (hχR2_dv_bd ξ₁ hξ₁ v hv).1)
            (fun v hv => (hχR2_dv_bd ξ₁ hξ₁ v hv).2) hv₂ hv₁
        have htri := norm_add_le ((ψ v₁ - ψ v₂) + (χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂))
          (-(χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith [hψ_bilip v₁ hv₁ v₂ hv₂]
      have hhi : ‖F₂ ξ₁ v₁ - F₂ ξ₁ v₂‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := by
        rw [hF2_eq]
        have hdiff : F₂ ξ₂ v₂ - F₂ ξ₁ v₂ = χ_C v₂ • (R₂ ξ₂ v₂ - R₂ ξ₁ v₂) := by
          dsimp only [F₂]; rw [smul_sub]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (hχC_01 v₂).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v₂).2).trans
          (by simpa only [norm_sub_rev] using hR2_lip_ξ v₂ hv₂ ξ₂ hξ₂ ξ₁ hξ₁)
      exact hlo.trans hhi
    have hB1' : (3 / 4 : ℝ) * c_A * M_T * ‖ξ₁ - ξ₂‖ ≤ (c_A / 16) * ‖v₁ - v₂‖ := by
      have h1 := mul_le_mul_of_nonneg_left hB1 hMT0.le
      have h2 : M_T * (c_A / (16 * M_T) * ‖v₁ - v₂‖) = (c_A / 16) * ‖v₁ - v₂‖ := by field_simp [hMT0.ne']
      linarith
    have hv0 : ‖v₁ - v₂‖ = 0 := le_antisymm (by nlinarith only [hB1', hB2, hcA, hMT0, norm_nonneg (v₁ - v₂), norm_nonneg (ξ₁ - ξ₂)]) (norm_nonneg _)
    have hξ0 : ‖ξ₁ - ξ₂‖ = 0 := le_antisymm (by rw [hv0] at hB1; nlinarith only [hB1, hcA, hMT0, norm_nonneg (ξ₁ - ξ₂)]) (norm_nonneg _)
    rw [sub_eq_zero.mp (norm_eq_zero.mp hξ0), sub_eq_zero.mp (norm_eq_zero.mp hv0)]

#print axioms Poincare4DModern.Core.sub25ChildAGlue_phaseBC_bij_and_inj

end Poincare4DModern.Core
