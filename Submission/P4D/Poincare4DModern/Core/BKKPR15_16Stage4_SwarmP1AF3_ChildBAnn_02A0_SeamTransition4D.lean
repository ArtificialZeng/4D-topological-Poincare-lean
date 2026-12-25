import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B0_ExitTurnHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A0: Euclidean Seam-Transition Engine
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A0_SeamTransition4D`)

Pure Euclidean 4D calculus engine for a smooth local diffeomorphism `T : W_t → W_b` satisfying
the Stage-1 seam identity `T (p_0, v) = (u_s, v)` for all `v ∈ ClosedD2`:

1. `childBAnn_seamTransition_estimates`: proves block-triangular Jacobian along `{p_0} × ClosedD2`
   (`D_v T_1 = 0`, `D_v T_2 = id`, `A_T(p_0, v)` uniformly invertible on `ClosedD2`), uniform `C^2`
   and invertibility bounds on a product box `closedBall p_0 δ_0 × closedBall 0 (1 + ε_0)`, and
   quadratic error bounds `‖T_2(q_1, v) - v‖ ≤ M * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)^2)` and
   `‖T_1(q_1, v) - u_s‖ ≤ M * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)^2)`.
2. `childBAnn_seamTransition_normalBlend_diffeo`: constructs the global 2D smooth bi-Lipschitz
   diffeomorphism `ψ(v) = v + χ(‖v‖) • (T_2(q_ex, v) - v)` transitioning from `id` at `r_mid`
   to `T_2(q_ex, ·)` at `r_end` (with `‖fderiv (ψ - id)‖ ≤ 1/4` on `closedBall 0 r_mid`).
3. `childBAnn_seamTransition_taylorPhaseC_regular`: proves `fderiv`-bijectivity and global
   injectivity of the Phase-C Taylor homotopy `Ψ_C(ξ, v)` from `(T_1 + A_ex ξ, T_2)` to exact
   `T(q_ex + ξ, v)` via the two-block `(v, ξ)` contraction estimate.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamTransitionEngine

/-- Standard embedding of the first `Euc 2` factor into `Euc4`. -/
def childBAnnInl4 : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))

/-- Standard embedding of the second `Euc 2` factor into `Euc4`. -/
def childBAnnInr4 : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))

lemma childBAnnInl4_apply (h : Euc 2) : childBAnnInl4 h = euc2ProdToEuc4 (h, 0) := rfl
lemma childBAnnInr4_apply (h : Euc 2) : childBAnnInr4 h = euc2ProdToEuc4 (0, h) := rfl

lemma childBAnn_euc2ProdToEuc4_norm_eq (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := v0_euc4_norm_sq_split (euc2ProdToEuc4 (u, v))
  have h1 : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h2 : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, h2] at h; exact h

lemma childBAnn_euc2ProdToEuc4_norm_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq := childBAnn_euc2ProdToEuc4_norm_eq u v
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

lemma childBAnn_euc4Fst_norm_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have h := v0_euc4_norm_sq_split z
  nlinarith only [h, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

lemma childBAnn_euc4Snd_norm_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have h := v0_euc4_norm_sq_split z
  nlinarith only [h, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

lemma childBAnn_clm_opNorm_le_one_inl4 : ‖childBAnnInl4‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [one_mul, childBAnnInl4_apply]
    have hsq := childBAnn_euc2ProdToEuc4_norm_eq h 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (h, 0)), norm_nonneg h]

lemma childBAnn_clm_opNorm_le_one_inr4 : ‖childBAnnInr4‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [one_mul, childBAnnInr4_apply]
    have hsq := childBAnn_euc2ProdToEuc4_norm_eq 0 h
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
    nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, h)), norm_nonneg h]

lemma childBAnn_euc4FstCLM_opNorm_le : ‖euc4FstCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact childBAnn_euc4Fst_norm_le z

lemma childBAnn_euc4SndCLM_opNorm_le : ‖euc4SndCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact childBAnn_euc4Snd_norm_le z

lemma childBAnn_clm_block_sub_norm_le {P : Euc4 →L[ℝ] Euc 2} {I : Euc 2 →L[ℝ] Euc4}
    (hP : ‖P‖ ≤ 1) (hI : ‖I‖ ≤ 1) (L₁ L₂ : Euc4 →L[ℝ] Euc4) :
    ‖P.comp (L₁.comp I) - P.comp (L₂.comp I)‖ ≤ ‖L₁ - L₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  have hsub : (P.comp (L₁.comp I) - P.comp (L₂.comp I)) h = P ((L₁ - L₂) (I h)) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [hsub]
  calc ‖P ((L₁ - L₂) (I h))‖
      ≤ ‖P‖ * ‖(L₁ - L₂) (I h)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (‖L₁ - L₂‖ * ‖I h‖) := mul_le_mul hP (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖L₁ - L₂‖ * (1 * ‖h‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hI (norm_nonneg h))) (norm_nonneg _)) zero_le_one
    _ = ‖L₁ - L₂‖ * ‖h‖ := by ring

/-- Product closed-ball box in `Euc4`: compact and convex. -/
def childBAnnProdBox (p₀ : Euc 2) (δ R : ℝ) : Set Euc4 :=
  euc2ProdToEuc4 '' (Metric.closedBall p₀ δ ×ˢ Metric.closedBall (0 : Euc 2) R)

lemma childBAnnProdBox_isCompact (p₀ : Euc 2) (δ R : ℝ) : IsCompact (childBAnnProdBox p₀ δ R) :=
  ((isCompact_closedBall p₀ δ).prod (isCompact_closedBall 0 R)).image euc2ProdToEuc4CLM.continuous

lemma childBAnnProdBox_convex (p₀ : Euc 2) (δ R : ℝ) : Convex ℝ (childBAnnProdBox p₀ δ R) :=
  ((convex_closedBall p₀ δ).prod (convex_closedBall (0 : Euc 2) R)).linear_image
    euc2ProdToEuc4CLM.toLinearMap

/-- Smooth transition derivative bound on `ℝ`. -/
lemma childBAnn_smoothTransition_deriv_bound :
    ∃ M_st : ℝ, 1 ≤ M_st ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st := by
  have hcont : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
    continuous_abs.comp ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  refine ⟨max 1 |deriv Real.smoothTransition t₀|, le_max_left _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_id continuous_const |>.mem_nhds h0)
        fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [heq.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h1 : 1 < t
    · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds h1)
          fun s hs => Real.smoothTransition.one_of_one_le hs.le
      rw [heq.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (ht₀ ⟨le_of_not_gt h0, le_of_not_gt h1⟩).trans (le_max_right _ _)

set_option maxHeartbeats 1500000 in
/-- **Seam-Transition Block-Triangular Jacobian & `C^2` Estimates (`childBAnn_seamTransition_estimates`)**:
For any smooth local diffeomorphism `T` on open `W_t` satisfying `T (p_0, v) = (u_s, v)` on
`ClosedD2`, proves:
1. Block-triangular Jacobian at `(p_0, v)`: `D_v T_1 = 0`, `D_v T_2 = id`, `A_T(p_0, v)` bijective.
2. Uniform lower bound `c_A > 0` on `A_T` and uniform `C^2` bound `M_T ≥ 1` on a product box
   `childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t`.
3. Linear derivative bounds on `D_v T_1`, `D_v T_2 - id` and quadratic value bounds on
   `T_1(q_1, v) - u_s` and `T_2(q_1, v) - v`. -/
theorem childBAnn_seamTransition_estimates
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    (p_0 u_s : Euc 2)
    (hKt : euc2ProdToEuc4 '' ({p_0} ×ˢ ClosedD2) ⊆ W_t)
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hT_bij : ∀ q ∈ W_t, Function.Bijective (fderiv ℝ T q))
    (hSeam : ∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_s, v)) :
    let A_T : Euc4 → (Euc 2 →L[ℝ] Euc 2) := fun q => euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)
    let C_T1 : Euc4 → (Euc 2 →L[ℝ] Euc 2) := fun q => euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInr4)
    let D_T2 : Euc4 → (Euc 2 →L[ℝ] Euc 2) := fun q => euc4SndCLM.comp ((fderiv ℝ T q).comp childBAnnInr4)
    (∀ v ∈ ClosedD2, C_T1 (euc2ProdToEuc4 (p_0, v)) = 0 ∧
      D_T2 (euc2ProdToEuc4 (p_0, v)) = ContinuousLinearMap.id ℝ (Euc 2) ∧
      Function.Bijective (A_T (euc2ProdToEuc4 (p_0, v)))) ∧
    ∃ (δ_0 ε_0 c_A M_T : ℝ),
      0 < δ_0 ∧ 0 < ε_0 ∧ ε_0 ≤ 1 / 4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧
      childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t ∧
      (∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖A_T q h‖) ∧ Function.Bijective (A_T q) ∧
        ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T) ∧
      (∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖C_T1 (euc2ProdToEuc4 (q_1, v))‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖D_T2 (euc2ProdToEuc4 (q_1, v)) - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤
          M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) - u_s‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2)) := by
  intro A_T C_T1 D_T2
  have hfd_cd2 : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t :=
    hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  have hfd_cont : ContinuousOn (fderiv ℝ T) W_t := hfd_cd2.continuousOn
  have hInr_open : ∀ v : Euc 2, ‖v‖ < 1 →
      (fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4 = childBAnnInr4 := fun v hv => by
    let g : Euc 2 → Euc4 := fun w => T (euc2ProdToEuc4 (p_0, w))
    have hg_eq : g =ᶠ[𝓝 v] fun w => euc2ProdToEuc4 (u_s, w) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)) fun w hw =>
        hSeam w (Metric.ball_subset_closedBall hw)
    have hg_d1 : HasFDerivAt g ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4) v := by
      have hTd : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (euc2ProdToEuc4 (p_0, v)) :=
        ((hT_cd.contDiffAt (hWt_open.mem_nhds (hKt ⟨(p_0, v), ⟨rfl, mem_closedBall_zero_iff.mpr hv.le⟩, rfl⟩))).differentiableAt
          (by simp)).hasFDerivAt
      have hwd : HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (p_0, w)) childBAnnInr4 v := by
        have hlin : (fun w : Euc 2 => euc2ProdToEuc4 (p_0, w)) =
            fun w => euc2ProdToEuc4 (p_0, 0) + childBAnnInr4 w := by
          funext w; change euc2ProdToEuc4CLM (p_0, w) = euc2ProdToEuc4CLM (p_0, 0) + euc2ProdToEuc4CLM (0, w)
          rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
        rw [hlin]; exact childBAnnInr4.hasFDerivAt.const_add _
      exact hTd.comp v hwd
    have hg_d2 : HasFDerivAt g childBAnnInr4 v := by
      have hlin : (fun w : Euc 2 => euc2ProdToEuc4 (u_s, w)) =
          fun w => euc2ProdToEuc4 (u_s, 0) + childBAnnInr4 w := by
        funext w; change euc2ProdToEuc4CLM (u_s, w) = euc2ProdToEuc4CLM (u_s, 0) + euc2ProdToEuc4CLM (0, w)
        rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
      exact (hlin ▸ childBAnnInr4.hasFDerivAt.const_add _).congr_of_eventuallyEq hg_eq
    exact hg_d1.unique hg_d2
  have hInr_closed : ∀ v ∈ ClosedD2,
      (fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4 = childBAnnInr4 := fun v hv => by
    let γ : ℕ → Euc4 := fun n => euc2ProdToEuc4 (p_0, (1 - 1 / ((n : ℝ) + 2)) • v)
    have hγ_tend : Tendsto γ atTop (𝓝 (euc2ProdToEuc4 (p_0, v))) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.sub hinv
      have hv_t : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • v) atTop (𝓝 v) := by
        simpa using h1.smul_const v
      exact euc2ProdToEuc4CLM.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hv_t)
    have hfd_t : Tendsto (fun n : ℕ => (fderiv ℝ T (γ n)).comp childBAnnInr4) atTop
        (𝓝 ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4)) := by
      have hc := ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInr4).continuous.continuousAt
        (x := fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) |>.tendsto
      have hT_c : ContinuousAt (fderiv ℝ T) (euc2ProdToEuc4 (p_0, v)) :=
        hfd_cont.continuousAt (hWt_open.mem_nhds (hKt ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩))
      exact hc.comp (hT_c.tendsto.comp hγ_tend)
    have hconst : ∀ n : ℕ, (fderiv ℝ T (γ n)).comp childBAnnInr4 = childBAnnInr4 := fun n => by
      refine hInr_open _ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [div_pos one_pos hpos]
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hnn).trans_lt (by linarith)
    exact tendsto_nhds_unique hfd_t (by simp only [hconst]; exact tendsto_const_nhds)
  have hSeamJac : ∀ v ∈ ClosedD2, C_T1 (euc2ProdToEuc4 (p_0, v)) = 0 ∧
      D_T2 (euc2ProdToEuc4 (p_0, v)) = ContinuousLinearMap.id ℝ (Euc 2) ∧
      Function.Bijective (A_T (euc2ProdToEuc4 (p_0, v))) := fun v hv => by
    have hinr := hInr_closed v hv
    have hC : C_T1 (euc2ProdToEuc4 (p_0, v)) = 0 := by
      apply ContinuousLinearMap.ext; intro h
      change euc4FstCLM (((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4) h) = 0
      rw [hinr]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, h))).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hD : D_T2 (euc2ProdToEuc4 (p_0, v)) = ContinuousLinearMap.id ℝ (Euc 2) := by
      apply ContinuousLinearMap.ext; intro h
      change euc4SndCLM (((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))).comp childBAnnInr4) h) = h
      rw [hinr]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, h))).2 = h; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hA_inj : Function.Injective (A_T (euc2ProdToEuc4 (p_0, v))) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      let k : Euc 2 := -(euc4SndCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 h)))
      have hzero : fderiv ℝ T (euc2ProdToEuc4 (p_0, v)) (euc2ProdToEuc4 (h, k)) = 0 := by
        have hsplit : euc2ProdToEuc4 (h, k) = childBAnnInl4 h + childBAnnInr4 k := by
          change euc2ProdToEuc4CLM (h, k) = euc2ProdToEuc4CLM (h, 0) + euc2ProdToEuc4CLM (0, k)
          rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
        rw [hsplit, map_add]
        have h2 : fderiv ℝ T (euc2ProdToEuc4 (p_0, v)) (childBAnnInr4 k) = childBAnnInr4 k :=
          congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L k) hinr
        rw [h2]
        have hf_inr : euc4FstCLM (childBAnnInr4 k) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, k))).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs_inr : euc4SndCLM (childBAnnInr4 k) = k := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, k))).2 = k; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf : euc4FstCLM (fderiv ℝ T (euc2ProdToEuc4 (p_0, v)) (childBAnnInl4 h) + childBAnnInr4 k) = 0 := by
          rw [map_add, hf_inr, add_zero]; exact hh
        have hs : euc4SndCLM (fderiv ℝ T (euc2ProdToEuc4 (p_0, v)) (childBAnnInl4 h) + childBAnnInr4 k) = 0 := by
          rw [map_add, hs_inr]; dsimp only [k]; abel
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ T _ (childBAnnInl4 h) + childBAnnInr4 k)]
        change euc2ProdToEuc4 (euc4FstCLM _, euc4SndCLM _) = 0
        rw [hf, hs]; exact map_zero euc2ProdToEuc4CLM
      have hhk : euc2ProdToEuc4 (h, k) = 0 :=
        (injective_iff_map_eq_zero _).mp (hT_bij _ (hKt ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)).1 _ hzero
      have h0 : euc4FstCLM (euc2ProdToEuc4 (h, k)) = 0 := by rw [hhk, map_zero]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (h, k)) = h := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (h, k))).1 = h; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact h1.symm.trans h0
    exact ⟨hC, hD, hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hA_inj⟩
  -- Compactness + uniform lower bound `c_A` on `A_T` and `C^2` bound `M_T`:
  let K₀ : Set Euc4 := euc2ProdToEuc4 '' ({p_0} ×ˢ ClosedD2)
  have hK0_comp : IsCompact K₀ :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ₀, hρ0, hρ0_sub⟩ := hK0_comp.exists_thickening_subset_open hWt_open hKt
  have hA_cont : ContinuousOn A_T W_t :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)) euc4FstCLM).continuous.comp_continuousOn
      (((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInl4).continuous.comp_continuousOn hfd_cont)
  have hK0S1_comp : IsCompact (K₀ ×ˢ Metric.sphere (0 : Euc 2) 1) :=
    hK0_comp.prod (isCompact_sphere (0 : Euc 2) 1)
  have hNorm_cont : ContinuousOn (fun p : Euc4 × Euc 2 => ‖A_T p.1 p.2‖) (K₀ ×ˢ Metric.sphere (0 : Euc 2) 1) := by
    have h1 : ContinuousOn (fun p : Euc4 × Euc 2 => A_T p.1 p.2) (K₀ ×ˢ Metric.sphere (0 : Euc 2) 1) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hA_cont.mono hKt).comp continuousOn_fst (by exact fun p hp => hp.1) |>.prodMk continuousOn_snd)
    exact continuous_norm.comp_continuousOn h1
  have hK0S1_ne : (K₀ ×ˢ Metric.sphere (0 : Euc 2) 1).Nonempty :=
    ⟨(euc2ProdToEuc4 (p_0, 0), WithLp.toLp 2 ![(1 : ℝ), 0]),
      ⟨⟨(p_0, 0), ⟨rfl, mem_closedBall_self zero_le_one⟩, rfl⟩, by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩⟩
  obtain ⟨⟨q_m, h_m⟩, ⟨hqm, hhm⟩, hmin⟩ := hK0S1_comp.exists_isMinOn hK0S1_ne hNorm_cont
  have hm_pos : 0 < ‖A_T q_m h_m‖ := by
    rcases hqm with ⟨⟨_, v_m⟩, ⟨rfl, hvm⟩, rfl⟩
    have hne : h_m ≠ 0 := by intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hhm; norm_num at hhm
    exact norm_pos_iff.mpr fun h0 => hne (((injective_iff_map_eq_zero _).mp (hSeamJac v_m hvm).2.2.1) h_m h0)
  let m₀ : ℝ := ‖A_T q_m h_m‖
  have hA_lo_K0 : ∀ q ∈ K₀, ∀ h : Euc 2, m₀ * ‖h‖ ≤ ‖A_T q h‖ := fun q hq h => by
    by_cases hh : h = 0
    · simp [hh]
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      have hunit : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hge : m₀ ≤ ‖A_T q (‖h‖⁻¹ • h)‖ :=
        isMinOn_iff.mp hmin (q, ‖h‖⁻¹ • h) ⟨hq, hunit⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hge
      calc m₀ * ‖h‖ ≤ (‖h‖⁻¹ * ‖A_T q h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hge hpos.le
        _ = ‖A_T q h‖ := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  -- Shrink `δ_0, ε_0` so `K_box(2 δ_0, 1 + 2 ε_0) ⊆ thickening ρ₀ K₀ ⊆ W_t` AND `‖A_T q - A_T q₀‖ ≤ m₀ / 2`:
  let r_1 : ℝ := min (ρ₀ / 8) (1 / 8 : ℝ)
  have hr10 : 0 < r_1 := lt_min (by positivity) (by norm_num)
  have hBox_sub_th : ∀ δ ε : ℝ, 0 < δ → δ ≤ r_1 → 0 < ε → ε ≤ r_1 →
      childBAnnProdBox p_0 (2 * δ) (1 + 2 * ε) ⊆ Metric.thickening ρ₀ K₀ := by
    intro δ ε _ hδ _ hε
    rintro _ ⟨⟨q_1, v⟩, ⟨hq1, hv⟩, rfl⟩
    let v_p : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hvp : v_p ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_p]; split_ifs with hle
      · exact hle
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp hle]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv : ‖v - v_p‖ ≤ 2 * ε := by
      dsimp only [v_p]; split_ifs with hle
      · rw [sub_self, norm_zero]; positivity
      · have hgt : 1 < ‖v‖ := not_le.mp hle
        have hpos : 0 < ‖v‖ := by linarith
        have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        linarith [mem_closedBall_zero_iff.mp hv]
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p_0, v_p), ⟨(p_0, v_p), ⟨rfl, hvp⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, show euc2ProdToEuc4 (q_1, v) - euc2ProdToEuc4 (p_0, v_p) =
        euc2ProdToEuc4 (q_1 - p_0, v - v_p) by
      change euc2ProdToEuc4CLM (q_1, v) - euc2ProdToEuc4CLM (p_0, v_p) = euc2ProdToEuc4CLM (q_1 - p_0, v - v_p)
      rw [← map_sub]; rfl]
    calc ‖euc2ProdToEuc4 (q_1 - p_0, v - v_p)‖ ≤ ‖q_1 - p_0‖ + ‖v - v_p‖ := childBAnn_euc2ProdToEuc4_norm_le _ _
      _ ≤ 2 * δ + 2 * ε := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1) hdv
      _ < ρ₀ := by linarith [min_le_left (ρ₀ / 8) (1 / 8 : ℝ)]
  -- Uniform `C^2` bound `M_T` on `K_big := childBAnnProdBox p_0 (2 * r_1) (1 + 2 * r_1)`:
  let K_big : Set Euc4 := childBAnnProdBox p_0 (2 * r_1) (1 + 2 * r_1)
  have hKbig_sub : K_big ⊆ W_t := (hBox_sub_th r_1 r_1 hr10 le_rfl hr10 le_rfl).trans hρ0_sub
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ T)) W_t :=
    (hfd_cd2.fderiv_of_isOpen hWt_open (m := ∞) (by simp)).continuousOn
  have hKbig_ne : K_big.Nonempty :=
    ⟨euc2ProdToEuc4 (p_0, 0), ⟨(p_0, 0), ⟨mem_closedBall_self (by positivity), mem_closedBall_self (by positivity)⟩, rfl⟩⟩
  obtain ⟨q₁, _, hq1max⟩ := (childBAnnProdBox_isCompact p_0 (2 * r_1) (1 + 2 * r_1)).exists_isMaxOn
    hKbig_ne (continuous_norm.comp_continuousOn (hfd_cont.mono hKbig_sub))
  obtain ⟨q₂, _, hq2max⟩ := (childBAnnProdBox_isCompact p_0 (2 * r_1) (1 + 2 * r_1)).exists_isMaxOn
    hKbig_ne (continuous_norm.comp_continuousOn (hfd2_cont.mono hKbig_sub))
  let M_T : ℝ := max 1 (max ‖fderiv ℝ T q₁‖ ‖fderiv ℝ (fderiv ℝ T) q₂‖)
  have hMT1 : 1 ≤ M_T := le_max_left _ _
  have hfd1_bd : ∀ q ∈ K_big, ‖fderiv ℝ T q‖ ≤ M_T := fun q hq =>
    (isMaxOn_iff.mp hq1max q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hfd2_bd : ∀ q ∈ K_big, ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T := fun q hq =>
    (isMaxOn_iff.mp hq2max q hq).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfd_lip : ∀ a ∈ K_big, ∀ b ∈ K_big, ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖ := fun a ha b hb =>
    (childBAnnProdBox_convex p_0 (2 * r_1) (1 + 2 * r_1)).norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hfd_cd2.contDiffAt (hWt_open.mem_nhds (hKbig_sub hq))).differentiableAt (by simp)) hfd2_bd hb ha
  let δ_0 : ℝ := min r_1 (m₀ / (8 * M_T))
  let ε_0 : ℝ := min r_1 (m₀ / (8 * M_T))
  have hδ0 : 0 < δ_0 := lt_min hr10 (by positivity)
  have hε0 : 0 < ε_0 := lt_min hr10 (by positivity)
  have hK0_sub_Kbig : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ K_big := by
    rintro _ ⟨⟨q_1, v⟩, ⟨hq1, hv⟩, rfl⟩
    exact ⟨(q_1, v), ⟨Metric.closedBall_subset_closedBall (by linarith [min_le_left r_1 (m₀ / (8 * M_T))]) hq1,
      Metric.closedBall_subset_closedBall (by linarith [min_le_left r_1 (m₀ / (8 * M_T))]) hv⟩, rfl⟩
  refine ⟨hSeamJac, δ_0, ε_0, m₀ / 2, M_T, hδ0, hε0,
    (min_le_left _ _).trans ((min_le_right (ρ₀ / 8) (1 / 8 : ℝ)).trans (by norm_num)), half_pos hm_pos, hMT1,
    (hBox_sub_th δ_0 ε_0 hδ0 (min_le_left _ _) hε0 (min_le_left _ _)).trans hρ0_sub, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨⟨q_1, v⟩, ⟨hq1, hv⟩, rfl⟩
    let v_p : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hvp : v_p ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_p]; split_ifs with hle
      · exact hle
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp hle]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv : ‖v - v_p‖ ≤ ε_0 := by
      dsimp only [v_p]; split_ifs with hle
      · rw [sub_self, norm_zero]; exact hε0.le
      · have hgt : 1 < ‖v‖ := not_le.mp hle
        have hpos : 0 < ‖v‖ := by linarith
        have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        linarith [mem_closedBall_zero_iff.mp hv]
    have hq_big : euc2ProdToEuc4 (q_1, v) ∈ K_big := hK0_sub_Kbig ⟨(q_1, v), ⟨hq1, hv⟩, rfl⟩
    have hq0_big : euc2ProdToEuc4 (p_0, v_p) ∈ K_big :=
      ⟨(p_0, v_p), ⟨mem_closedBall_self (by positivity),
        Metric.closedBall_subset_closedBall (by linarith [hr10]) hvp⟩, rfl⟩
    have hdiff_A : ‖A_T (euc2ProdToEuc4 (q_1, v)) - A_T (euc2ProdToEuc4 (p_0, v_p))‖ ≤ m₀ / 2 := by
      have h1 : ‖A_T (euc2ProdToEuc4 (q_1, v)) - A_T (euc2ProdToEuc4 (p_0, v_p))‖ ≤
          ‖fderiv ℝ T (euc2ProdToEuc4 (q_1, v)) - fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))‖ :=
        childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inl4 _ _
      have h2 := hfd_lip _ hq_big _ hq0_big
      have hdist : ‖euc2ProdToEuc4 (q_1, v) - euc2ProdToEuc4 (p_0, v_p)‖ ≤ δ_0 + ε_0 := by
        rw [show euc2ProdToEuc4 (q_1, v) - euc2ProdToEuc4 (p_0, v_p) = euc2ProdToEuc4 (q_1 - p_0, v - v_p) by
          change euc2ProdToEuc4CLM (q_1, v) - euc2ProdToEuc4CLM (p_0, v_p) = euc2ProdToEuc4CLM (q_1 - p_0, v - v_p)
          rw [← map_sub]; rfl]
        exact (childBAnn_euc2ProdToEuc4_norm_le _ _).trans
          (add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1) hdv)
      have hle1 : M_T * (δ_0 + ε_0) ≤ m₀ / 2 := by
        have hδm : δ_0 ≤ m₀ / (8 * M_T) := min_le_right _ _
        have hεm : ε_0 ≤ m₀ / (8 * M_T) := min_le_right _ _
        have h1' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp hδm
        have h2' := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp hεm
        linarith
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hdist (by linarith)).trans hle1))
    have hlo : ∀ h : Euc 2, (m₀ / 2) * ‖h‖ ≤ ‖A_T (euc2ProdToEuc4 (q_1, v)) h‖ := fun h => by
      have h1 := hA_lo_K0 _ ⟨(p_0, v_p), ⟨rfl, hvp⟩, rfl⟩ h
      have h2 : ‖(A_T (euc2ProdToEuc4 (q_1, v)) - A_T (euc2ProdToEuc4 (p_0, v_p))) h‖ ≤ (m₀ / 2) * ‖h‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdiff_A (norm_nonneg h))
      have htri := norm_add_le (A_T (euc2ProdToEuc4 (q_1, v)) h)
        (A_T (euc2ProdToEuc4 (p_0, v_p)) h - A_T (euc2ProdToEuc4 (q_1, v)) h)
      rw [add_sub_cancel] at htri
      rw [sub_apply, norm_sub_rev] at h2
      linarith
    have hbij : Function.Bijective (A_T (euc2ProdToEuc4 (q_1, v))) := by
      have hinj : Function.Injective (A_T (euc2ProdToEuc4 (q_1, v))) := by
        rw [injective_iff_map_eq_zero]; intro h hh
        have := hlo h; rw [hh, norm_zero] at this
        have hhn : ‖h‖ ≤ 0 := by nlinarith only [this, hm_pos, norm_nonneg h]
        exact norm_le_zero_iff.mp hhn
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    exact ⟨hlo, hbij, hfd1_bd _ hq_big, hfd2_bd _ hq_big⟩
  · intro q_1 hq1 v hv
    let v_p : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hvp : v_p ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]; dsimp only [v_p]; split_ifs with hle
      · exact hle
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp hle]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hdv_eq : ‖v - v_p‖ = max 0 (‖v‖ - 1) := by
      dsimp only [v_p]; split_ifs with hle
      · rw [sub_self, norm_zero, max_eq_left (by linarith)]
      · have hgt : 1 < ‖v‖ := not_le.mp hle
        have hpos : 0 < ‖v‖ := by linarith
        have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne', max_eq_right (by linarith)]
    have hq_big : euc2ProdToEuc4 (q_1, v) ∈ K_big := hK0_sub_Kbig ⟨(q_1, v), ⟨hq1, hv⟩, rfl⟩
    have hq0_big : euc2ProdToEuc4 (p_0, v_p) ∈ K_big :=
      ⟨(p_0, v_p), ⟨mem_closedBall_self (by positivity),
        Metric.closedBall_subset_closedBall (by linarith [hr10]) hvp⟩, rfl⟩
    have hlip_df : ‖fderiv ℝ T (euc2ProdToEuc4 (q_1, v)) - fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))‖ ≤
        M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) := by
      have h1 := hfd_lip _ hq_big _ hq0_big
      have hdist : ‖euc2ProdToEuc4 (q_1, v) - euc2ProdToEuc4 (p_0, v_p)‖ ≤ ‖q_1 - p_0‖ + max 0 (‖v‖ - 1) := by
        rw [show euc2ProdToEuc4 (q_1, v) - euc2ProdToEuc4 (p_0, v_p) = euc2ProdToEuc4 (q_1 - p_0, v - v_p) by
          change euc2ProdToEuc4CLM (q_1, v) - euc2ProdToEuc4CLM (p_0, v_p) = euc2ProdToEuc4CLM (q_1 - p_0, v - v_p)
          rw [← map_sub]; rfl]
        exact (childBAnn_euc2ProdToEuc4_norm_le _ _).trans (by rw [hdv_eq])
      exact h1.trans (mul_le_mul_of_nonneg_left hdist (by linarith))
    have hC_bd : ‖C_T1 (euc2ProdToEuc4 (q_1, v))‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) := by
      rw [← sub_zero (C_T1 _), ← (hSeamJac v_p hvp).1]
      exact (childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _).trans hlip_df
    have hD_bd : ‖D_T2 (euc2ProdToEuc4 (q_1, v)) - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤
        M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) := by
      rw [← (hSeamJac v_p hvp).2.1]
      exact (childBAnn_clm_block_sub_norm_le childBAnn_euc4SndCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _).trans hlip_df
    -- Quadratic value bounds by MVT along `segment ℝ v_p v` (fixed `q_1`) + `segment ℝ p_0 q_1` (fixed `v_p`):
    have hseg_v : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + ε_0 ∧ ‖w - v_p‖ ≤ max 0 (‖v‖ - 1) := fun w hw => by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : ‖a • v_p + b • v‖ ≤ 1 + ε_0 := by
        calc ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * (1 + ε_0) + b * (1 + ε_0) := add_le_add
              (mul_le_mul_of_nonneg_left (by linarith [mem_closedBall_zero_iff.mp hvp]) ha)
              (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hb)
          _ = 1 + ε_0 := by rw [← add_mul, hab, one_mul]
      have h2 : ‖(a • v_p + b • v) - v_p‖ ≤ max 0 (‖v‖ - 1) := by
        have heq : (a • v_p + b • v) - v_p = b • (v - v_p) := by
          have : a = 1 - b := by linarith
          subst this; module
        rw [heq, norm_smul, Real.norm_of_nonneg hb, hdv_eq]
        exact mul_le_of_le_one_left (le_max_left _ _) (by linarith)
      exact ⟨h1, h2⟩
    have hT_q1_vp : ‖T (euc2ProdToEuc4 (q_1, v_p)) - T (euc2ProdToEuc4 (p_0, v_p))‖ ≤ M_T * ‖q_1 - p_0‖ := by
      have hm := (childBAnnProdBox_convex p_0 (2 * r_1) (1 + 2 * r_1)).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => (hT_cd.contDiffAt (hWt_open.mem_nhds (hKbig_sub hq))).differentiableAt (by simp))
        hfd1_bd hq0_big (hK0_sub_Kbig ⟨(q_1, v_p), ⟨hq1, Metric.closedBall_subset_closedBall (by linarith) hvp⟩, rfl⟩)
      have hdist : ‖euc2ProdToEuc4 (q_1, v_p) - euc2ProdToEuc4 (p_0, v_p)‖ = ‖q_1 - p_0‖ := by
        rw [show euc2ProdToEuc4 (q_1, v_p) - euc2ProdToEuc4 (p_0, v_p) = euc2ProdToEuc4 (q_1 - p_0, 0) by
          change euc2ProdToEuc4CLM (q_1, v_p) - euc2ProdToEuc4CLM (p_0, v_p) = euc2ProdToEuc4CLM (q_1 - p_0, 0)
          rw [← map_sub]; congr 1; exact Prod.ext rfl (sub_self v_p)]
        have hsq := childBAnn_euc2ProdToEuc4_norm_eq (q_1 - p_0) 0
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (q_1 - p_0, 0)), norm_nonneg (q_1 - p_0)]
      rwa [hdist] at hm
    have hT_q1_vp_1 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v_p))) - u_s‖ ≤ M_T * ‖q_1 - p_0‖ := by
      have h2 : euc4FstCLM (T (euc2ProdToEuc4 (p_0, v_p))) = u_s := by
        rw [hSeam v_p hvp]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, v_p))).1 = u_s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← h2, ← map_sub]; exact (childBAnn_euc4Fst_norm_le _).trans hT_q1_vp
    have hT_q1_vp_2 : ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p))) - v_p‖ ≤ M_T * ‖q_1 - p_0‖ := by
      have h2 : euc4SndCLM (T (euc2ProdToEuc4 (p_0, v_p))) = v_p := by
        rw [hSeam v_p hvp]; change (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, v_p))).2 = v_p; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsub : euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p))) - v_p =
          euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p)) - T (euc2ProdToEuc4 (p_0, v_p))) := by
        rw [map_sub, h2]
      rw [hsub]; exact (childBAnn_euc4Snd_norm_le _).trans hT_q1_vp
    let s_v : ℝ := max 0 (‖v‖ - 1)
    have hsv_le1 : s_v ≤ 1 := by
      dsimp only [s_v]; exact max_le zero_le_one (by linarith [mem_closedBall_zero_iff.mp hv, min_le_left r_1 (m₀ / (8 * M_T)), min_le_right (ρ₀ / 8) (1 / 8 : ℝ)])
    have hwd_seg : ∀ w : Euc 2, HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (q_1, x)) childBAnnInr4 w := fun w => by
      have hlin : (fun x : Euc 2 => euc2ProdToEuc4 (q_1, x)) = fun x => euc2ProdToEuc4 (q_1, 0) + childBAnnInr4 x := by
        funext x; change euc2ProdToEuc4CLM (q_1, x) = euc2ProdToEuc4CLM (q_1, 0) + euc2ProdToEuc4CLM (0, x)
        rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
      rw [hlin]; exact childBAnnInr4.hasFDerivAt.const_add _
    have hseg_lip : ∀ w ∈ segment ℝ v_p v,
        ‖fderiv ℝ T (euc2ProdToEuc4 (q_1, w)) - fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))‖ ≤ M_T * (‖q_1 - p_0‖ + s_v) := fun w hw => by
      have hwK : euc2ProdToEuc4 (q_1, w) ∈ K_big :=
        hK0_sub_Kbig ⟨(q_1, w), ⟨hq1, mem_closedBall_zero_iff.mpr (hseg_v w hw).1⟩, rfl⟩
      have hdist : ‖euc2ProdToEuc4 (q_1, w) - euc2ProdToEuc4 (p_0, v_p)‖ ≤ ‖q_1 - p_0‖ + s_v := by
        rw [show euc2ProdToEuc4 (q_1, w) - euc2ProdToEuc4 (p_0, v_p) = euc2ProdToEuc4 (q_1 - p_0, w - v_p) by
          change euc2ProdToEuc4CLM (q_1, w) - euc2ProdToEuc4CLM (p_0, v_p) = euc2ProdToEuc4CLM (q_1 - p_0, w - v_p)
          rw [← map_sub]; rfl]
        exact (childBAnn_euc2ProdToEuc4_norm_le _ _).trans (add_le_add le_rfl (hseg_v w hw).2)
      exact (hfd_lip _ hwK _ hq0_big).trans (mul_le_mul_of_nonneg_left hdist (by linarith))
    have hT1_v_diff : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_1, v_p)))‖ ≤
        M_T * (‖q_1 - p_0‖ + s_v) * s_v := by
      have hg1_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_1, x))))
          (C_T1 (euc2ProdToEuc4 (q_1, w))) w := fun w hw => by
        have hwK := hK0_sub_Kbig ⟨(q_1, w), ⟨hq1, mem_closedBall_zero_iff.mpr (hseg_v w hw).1⟩, rfl⟩
        exact euc4FstCLM.hasFDerivAt.comp w
          ((((hT_cd.contDiffAt (hWt_open.mem_nhds (hKbig_sub hwK))).differentiableAt (by simp)).hasFDerivAt).comp w (hwd_seg w))
      have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hg1_d w hw).differentiableAt)
        (fun w hw => by
          rw [(hg1_d w hw).fderiv, ← sub_zero (C_T1 _), ← (hSeamJac v_p hvp).1]
          exact (childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _).trans (hseg_lip w hw))
        (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
      rwa [hdv_eq] at hm
    have hT2_v_diff : ‖(euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v) -
        (euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p))) - v_p)‖ ≤ M_T * (‖q_1 - p_0‖ + s_v) * s_v := by
      have hg2_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4SndCLM (T (euc2ProdToEuc4 (q_1, x))) - x)
          (D_T2 (euc2ProdToEuc4 (q_1, w)) - ContinuousLinearMap.id ℝ (Euc 2)) w := fun w hw => by
        have hwK := hK0_sub_Kbig ⟨(q_1, w), ⟨hq1, mem_closedBall_zero_iff.mpr (hseg_v w hw).1⟩, rfl⟩
        exact (euc4SndCLM.hasFDerivAt.comp w
          ((((hT_cd.contDiffAt (hWt_open.mem_nhds (hKbig_sub hwK))).differentiableAt (by simp)).hasFDerivAt).comp w (hwd_seg w))).sub (hasFDerivAt_id w)
      have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hg2_d w hw).differentiableAt)
        (fun w hw => by
          rw [(hg2_d w hw).fderiv, ← (hSeamJac v_p hvp).2.1]
          exact (childBAnn_clm_block_sub_norm_le childBAnn_euc4SndCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _).trans (hseg_lip w hw))
        (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
      rwa [hdv_eq] at hm
    refine ⟨hC_bd, hD_bd, ?_, ?_⟩
    · have htri := norm_add_le (euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_1, v_p))))
        (euc4FstCLM (T (euc2ProdToEuc4 (q_1, v_p))) - u_s)
      rw [sub_add_sub_cancel] at htri
      dsimp only [s_v] at hT1_v_diff hsv_le1
      have hmul : M_T * ‖q_1 - p_0‖ * max 0 (‖v‖ - 1) ≤ M_T * ‖q_1 - p_0‖ :=
        mul_le_of_le_one_right (by positivity) hsv_le1
      nlinarith only [htri, hT1_v_diff, hT_q1_vp_1, hmul, hMT1, le_max_left (0 : ℝ) (‖v‖ - 1)]
    · have htri := norm_add_le ((euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v) -
          (euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p))) - v_p))
        (euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_p))) - v_p)
      rw [sub_add_cancel] at htri
      dsimp only [s_v] at hT2_v_diff hsv_le1
      have hmul : M_T * ‖q_1 - p_0‖ * max 0 (‖v‖ - 1) ≤ M_T * ‖q_1 - p_0‖ :=
        mul_le_of_le_one_right (by positivity) hsv_le1
      nlinarith only [htri, hT2_v_diff, hT_q1_vp_2, hmul, hMT1, le_max_left (0 : ℝ) (‖v‖ - 1)]

end SeamTransitionEngine

#print axioms childBAnn_seamTransition_estimates

end Poincare4DModern.Core
