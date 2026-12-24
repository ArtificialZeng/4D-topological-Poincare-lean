import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A0_SeamTransition4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A1: Radial Cutoffs, CLM Helpers & Normal-Blend Diffeo
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D`)

Euclidean 4D calculus building blocks on top of `ChildBAnn_02A0_SeamTransition4D`:
1. `childBAnn_norm_euc2_fderiv_bound` & `childBAnn_radialCutoff_props`: smooth `C^∞` radial cutoff
   `v ↦ 1 - smoothTransition ((‖v‖ - r_a) / (r_b - r_a))` on all of `Euc 2` with explicit derivative bound.
2. Reusable 4D block-projection operator-norm bounds, affine product derivative lemmas, and
   `childBAnn_isOpen_bij_fderiv4D` (openness of the `fderiv`-bijective locus of a smooth map on `Euc4`).
3. `childBAnn_seamTransition_normalBlend_diffeo`: constructs the global 2D smooth bi-Lipschitz
   diffeomorphism `ψ(v) = v + χ_B(‖v‖) • (T_2(q_ex, v) - v)` transitioning from `id` near `‖v‖ = r_mid`
   to `T_2(q_ex, ·)` near `‖v‖ = r_lo` with `(3/4) ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBlendHelpers

/-- Explicit `HasFDerivAt` and unit operator-norm bound for `‖·‖` on `Euc 2 \ {0}`. -/
lemma childBAnn_norm_euc2_fderiv_bound {v : Euc 2} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) v ∧ ‖fderiv ℝ (fun x : Euc 2 => ‖x‖) v‖ ≤ 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hpos
  have hcd : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) v := contDiffAt_id.norm ℝ hv
  have hsq_d : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    have h1 : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => inner ℝ x x := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [h1]
    refine ((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).congr_fderiv ?_
    ext h; simp [real_inner_comm, two_smul]
  have hsqrt_d := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hnorm_eq : (fun x : Euc 2 => ‖x‖) = fun x => Real.sqrt (‖x‖ ^ 2) := by
    funext x; exact (Real.sqrt_sq (norm_nonneg x)).symm
  have hd : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
    rw [hnorm_eq]
    refine (hsqrt_d.comp_hasFDerivAt v hsq_d).congr_fderiv ?_
    rw [Real.sqrt_sq hpos.le, smul_smul]; congr 1; field_simp [hpos.ne']
  refine ⟨hcd, ?_⟩
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  rw [one_mul, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    innerSL_apply_apply, Real.norm_eq_abs]
  calc ‖v‖⁻¹ * |inner ℝ v h| ≤ ‖v‖⁻¹ * (‖v‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v h) (inv_nonneg.mpr hpos.le)
    _ = ‖h‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Smooth radial cutoff `v ↦ 1 - smoothTransition ((‖v‖ - r_a) / (r_b - r_a))` on all of `Euc 2`. -/
lemma childBAnn_radialCutoff_props {r_a r_b M_st : ℝ} (hra : 0 < r_a) (hrab : r_a < r_b)
    (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st) (hMst0 : 0 ≤ M_st) :
    let χ : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - r_a) / (r_b - r_a))
    ContDiff ℝ ∞ χ ∧
    (∀ v : Euc 2, 0 ≤ χ v ∧ χ v ≤ 1) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_a → χ v = 1) ∧
    (∀ v : Euc 2, r_b ≤ ‖v‖ → χ v = 0) ∧
    (∀ v : Euc 2, ‖fderiv ℝ χ v‖ ≤ M_st / (r_b - r_a)) := by
  intro χ
  have hΔ : 0 < r_b - r_a := sub_pos.mpr hrab
  have hcd : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < r_a
    · have heq : χ =ᶠ[𝓝 v] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)) fun w hw => by
          dsimp only [χ]
          rw [Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ball_zero_iff.mp hw]) hΔ.le), sub_zero]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; linarith
      exact contDiffAt_const.sub ((Real.smoothTransition.contDiff.contDiffAt).comp v
        (((childBAnn_norm_euc2_fderiv_bound hv0).1.sub contDiffAt_const).div_const (r_b - r_a)))
  refine ⟨hcd, fun v => ⟨by dsimp only [χ]; linarith [Real.smoothTransition.le_one ((‖v‖ - r_a) / (r_b - r_a))],
      by dsimp only [χ]; linarith [Real.smoothTransition.nonneg ((‖v‖ - r_a) / (r_b - r_a))]⟩,
    fun v hv => by
      dsimp only [χ]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le), sub_zero],
    fun v hv => by
      dsimp only [χ]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hΔ).mpr (by linarith)), sub_self],
    fun v => ?_⟩
  by_cases hv : ‖v‖ < r_a
  · have heq : χ =ᶠ[𝓝 v] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)) fun w hw => by
        dsimp only [χ]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ball_zero_iff.mp hw]) hΔ.le), sub_zero]
    rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
    exact div_nonneg hMst0 hΔ.le
  · have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; linarith
    obtain ⟨hnorm_cd, hnorm_bd⟩ := childBAnn_norm_euc2_fderiv_bound hv0
    have hnd := (hnorm_cd.differentiableAt (by simp)).hasFDerivAt
    let t : ℝ := (‖v‖ - r_a) / (r_b - r_a)
    have hlin_d : HasFDerivAt (fun x : Euc 2 => (‖x‖ - r_a) / (r_b - r_a))
        ((r_b - r_a)⁻¹ • fderiv ℝ (fun x : Euc 2 => ‖x‖) v) v := by
      rw [show (fun x : Euc 2 => (‖x‖ - r_a) / (r_b - r_a)) = fun x => (r_b - r_a)⁻¹ * (‖x‖ - r_a) by
        funext x; ring]
      exact (hnd.sub_const r_a).const_mul (r_b - r_a)⁻¹
    have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have hχ_d : HasFDerivAt χ ((-(deriv Real.smoothTransition t * (r_b - r_a)⁻¹)) •
        fderiv ℝ (fun x : Euc 2 => ‖x‖) v) v := by
      refine ((hst_d.comp_hasFDerivAt v hlin_d).const_sub (1 : ℝ)).congr_fderiv ?_
      ext h; simp only [neg_apply, smul_apply, smul_eq_mul]; ring
    rw [hχ_d.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_inv, abs_of_pos hΔ]
    calc |deriv Real.smoothTransition t| * (r_b - r_a)⁻¹ * ‖fderiv ℝ (fun x : Euc 2 => ‖x‖) v‖
        ≤ M_st * (r_b - r_a)⁻¹ * 1 := by gcongr; exact hMst t
      _ = M_st / (r_b - r_a) := by rw [mul_one, div_eq_mul_inv]

lemma childBAnn_opNorm_fst_inl (L : Euc4 →L[ℝ] Euc4) :
    ‖euc4FstCLM.comp (L.comp childBAnnInl4)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
    (childBAnn_euc4Fst_norm_le _).trans ((ContinuousLinearMap.le_opNorm L _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm childBAnnInl4 h).trans
        (by simpa using mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inl4 (norm_nonneg h))) (norm_nonneg L)))

lemma childBAnn_opNorm_fst_inr (L : Euc4 →L[ℝ] Euc4) :
    ‖euc4FstCLM.comp (L.comp childBAnnInr4)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
    (childBAnn_euc4Fst_norm_le _).trans ((ContinuousLinearMap.le_opNorm L _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm childBAnnInr4 h).trans
        (by simpa using mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inr4 (norm_nonneg h))) (norm_nonneg L)))

lemma childBAnn_opNorm_snd_inl (L : Euc4 →L[ℝ] Euc4) :
    ‖euc4SndCLM.comp (L.comp childBAnnInl4)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
    (childBAnn_euc4Snd_norm_le _).trans ((ContinuousLinearMap.le_opNorm L _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm childBAnnInl4 h).trans
        (by simpa using mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inl4 (norm_nonneg h))) (norm_nonneg L)))

lemma childBAnn_opNorm_snd_inr (L : Euc4 →L[ℝ] Euc4) :
    ‖euc4SndCLM.comp (L.comp childBAnnInr4)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h =>
    (childBAnn_euc4Snd_norm_le _).trans ((ContinuousLinearMap.le_opNorm L _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm childBAnnInr4 h).trans
        (by simpa using mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inr4 (norm_nonneg h))) (norm_nonneg L)))

lemma childBAnn_opNorm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] ℝ) (y : F) :
    ‖f.smulRight y‖ ≤ ‖f‖ * ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
    calc |f h| * ‖y‖ ≤ (‖f‖ * ‖h‖) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm f h) (norm_nonneg y)
      _ = (‖f‖ * ‖y‖) * ‖h‖ := by ring

lemma childBAnn_hasFDerivAt_prod_inl (a v ξ : Euc 2) :
    HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (a + x, v)) childBAnnInl4 ξ := by
  have hlin : (fun x : Euc 2 => euc2ProdToEuc4 (a + x, v)) = fun x => euc2ProdToEuc4 (a, v) + childBAnnInl4 x := by
    funext x; change euc2ProdToEuc4CLM (a + x, v) = euc2ProdToEuc4CLM (a, v) + euc2ProdToEuc4CLM (x, 0)
    rw [← map_add]; congr 1; exact Prod.ext rfl (add_zero _).symm
  rw [hlin]; exact childBAnnInl4.hasFDerivAt.const_add _

lemma childBAnn_hasFDerivAt_prod_inr (a v : Euc 2) :
    HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (a, w)) childBAnnInr4 v := by
  have hlin : (fun w : Euc 2 => euc2ProdToEuc4 (a, w)) = fun w => euc2ProdToEuc4 (a, 0) + childBAnnInr4 w := by
    funext w; change euc2ProdToEuc4CLM (a, w) = euc2ProdToEuc4CLM (a, 0) + euc2ProdToEuc4CLM (0, w)
    rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hlin]; exact childBAnnInr4.hasFDerivAt.const_add _

lemma childBAnn_euc4_dist_inl (a ξ v : Euc 2) :
    ‖euc2ProdToEuc4 (a + ξ, v) - euc2ProdToEuc4 (a, v)‖ = ‖ξ‖ := by
  rw [show euc2ProdToEuc4 (a + ξ, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (ξ, 0) by
    change euc2ProdToEuc4CLM (a + ξ, v) - euc2ProdToEuc4CLM (a, v) = euc2ProdToEuc4CLM (ξ, 0)
    rw [← map_sub]; congr 1; exact Prod.ext (add_sub_cancel_left a ξ) (sub_self v)]
  have hsq := childBAnn_euc2ProdToEuc4_norm_eq ξ 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (ξ, 0)), norm_nonneg ξ]

lemma childBAnn_euc4Fst_mk (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma childBAnn_euc4Snd_mk (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Openness of the `fderiv`-bijective locus of a `C^∞` map `f : Euc4 → Euc4` on an open set `U`. -/
lemma childBAnn_isOpen_bij_fderiv4D {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsOpen (U ∩ {z : Euc4 | Function.Bijective (fderiv ℝ f z)}) := by
  have hfd_cont : ContinuousOn (fderiv ℝ f) U := (hf.fderiv_of_isOpen hU (m := 1) (by simp)).continuousOn
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
    have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
        fun L => ∑ perm : Equiv.Perm (Fin 4), ((Equiv.Perm.sign perm : ℤ) : ℝ) *
          ∏ i : Fin 4, (L (b4.toBasis i)) (perm i) := by
      funext L
      rw [← LinearMap.det_toMatrix b4.toBasis, Matrix.det_apply]
      refine Finset.sum_congr rfl fun perm _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply]; rfl
    rw [hEq]
    refine continuous_finsetSum _ fun perm _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (perm i)).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc4 (b4.toBasis i)).continuous
  have hSetEq : U ∩ {z : Euc4 | Function.Bijective (fderiv ℝ f z)} =
      U ∩ (fun z => LinearMap.det (fderiv ℝ f z).toLinearMap) ⁻¹' ({0}ᶜ) := by
    ext z; constructor
    · rintro ⟨hz, hbij⟩
      refine ⟨hz, ?_⟩
      let e : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
      have hcomp : e.symm.toLinearMap.comp (fderiv ℝ f z).toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact e.symm_apply_apply v
      have hdet := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    · rintro ⟨hz, hne⟩
      refine ⟨hz, ?_⟩
      have hu : IsUnit ((fderiv ℝ f z).toLinearMap : Module.End ℝ Euc4) :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
      have hmul : invL.comp (fderiv ℝ f z).toLinearMap = LinearMap.id := hu.unit.inv_mul
      have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
        have h1 := congrArg invL hab
        have ha : invL ((fderiv ℝ f z) a) = a := LinearMap.congr_fun hmul a
        have hb : invL ((fderiv ℝ f z) b) = b := LinearMap.congr_fun hmul b
        exact ha.symm.trans (h1.trans hb)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  rw [hSetEq]
  exact (hdet_cont.comp_continuousOn hfd_cont).isOpen_inter_preimage hU isOpen_compl_singleton

set_option maxHeartbeats 1200000 in
/-- **2D Normal-Blend Global Diffeomorphism (`childBAnn_seamTransition_normalBlend_diffeo`)**:
Given the seam-transition estimates from `childBAnn_seamTransition_estimates`, constructs the
smooth global bi-Lipschitz map `ψ(v) = v + χ_B(‖v‖) • (T_2(q_ex, v) - v)` transitioning from
`id` on `r_mid - Δ/4 ≤ ‖v‖` to `T_2(q_ex, ·)` on `‖v‖ ≤ r_lo + Δ/4`. -/
theorem childBAnn_seamTransition_normalBlend_diffeo
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 M_T M_st r_lo r_mid : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (_hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 δ_0)
    (hrlo : 1 < r_lo) (hrmid_gt : r_lo < r_mid) (hrmid_le : r_mid ≤ 1 + ε_0)
    (hD2_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)))
    (hT2_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ 1 / 8)
    (hSmall2 : (2 * M_st / (r_mid - r_lo)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8) :
    let Δ := r_mid - r_lo
    let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_lo + Δ / 4)) / (Δ / 2))
    let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
    ContDiffOn ℝ ∞ ψ (Metric.ball (0 : Euc 2) (1 + 2 * ε_0)) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖fderiv ℝ (fun w => ψ w - w) v‖ ≤ 1 / 4 ∧
      (∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖) ∧
      Function.Bijective (fderiv ℝ ψ v)) ∧
    (∀ v₁ ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (3 / 4 : ℝ) * ‖v₁ - v₂‖ ≤ ‖ψ v₁ - ψ v₂‖) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_lo + Δ / 4 → ψ v = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) ∧
    (∀ v : Euc 2, r_mid - Δ / 4 ≤ ‖v‖ → ψ v = v) ∧
    (∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ‖ψ v - v‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) := by
  intro Δ χ_B ψ
  have hΔ : 0 < Δ := sub_pos.mpr hrmid_gt
  have hχ := childBAnn_radialCutoff_props (r_a := r_lo + Δ / 4) (r_b := r_mid - Δ / 4) (M_st := M_st)
    (by linarith) (by dsimp only [Δ]; linarith) hMst (by linarith)
  have hsub_eq : (r_mid - Δ / 4) - (r_lo + Δ / 4) = Δ / 2 := by dsimp only [Δ]; ring
  rw [hsub_eq] at hχ
  change ContDiff ℝ ∞ χ_B ∧ (∀ v : Euc 2, 0 ≤ χ_B v ∧ χ_B v ≤ 1) ∧
    (∀ v : Euc 2, ‖v‖ ≤ r_lo + Δ / 4 → χ_B v = 1) ∧
    (∀ v : Euc 2, r_mid - Δ / 4 ≤ ‖v‖ → χ_B v = 0) ∧
    (∀ v : Euc 2, ‖fderiv ℝ χ_B v‖ ≤ M_st / (Δ / 2)) at hχ
  obtain ⟨hχ_cd, hχ_01, hχ_1, hχ_0, hχ_fd⟩ := hχ
  let U_v : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 + 2 * ε_0)
  have hUv_open : IsOpen U_v := Metric.isOpen_ball
  have hUv_sub : ∀ v ∈ U_v, euc2ProdToEuc4 (q_ex, v) ∈ W_t := fun v hv =>
    hBox_sub ⟨(q_ex, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      Metric.ball_subset_closedBall hv⟩, rfl⟩
  let g₂ : Euc 2 → Euc 2 := fun v => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v
  have hg₂_cd : ContDiffOn ℝ ∞ g₂ U_v :=
    (euc4SndCLM.contDiff.comp_contDiffOn (hT_cd.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn hUv_sub)).sub contDiffOn_id
  have hψ_cd : ContDiffOn ℝ ∞ ψ U_v := contDiffOn_id.add (hχ_cd.contDiffOn.smul hg₂_cd)
  have hg₂_d : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      HasFDerivAt g₂ (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)) v := fun v hv => by
    have hvU : v ∈ U_v := by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv]
    have hTd := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hUv_sub v hvU))).differentiableAt (by simp)).hasFDerivAt
    exact (euc4SndCLM.hasFDerivAt.comp v (hTd.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v))).sub (hasFDerivAt_id v)
  have hdiff_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ‖fderiv ℝ (fun w => ψ w - w) v‖ ≤ 1 / 4 := fun v hv => by
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := Metric.closedBall_subset_closedBall hrmid_le hv
    have hsub_fn : (fun w : Euc 2 => ψ w - w) = χ_B • g₂ := by
      funext w; dsimp only [ψ, g₂, Pi.smul_apply]; abel
    have hsmul_d := (hχ_cd.differentiable (by simp) v).hasFDerivAt.smul (hg₂_d v hv)
    rw [hsub_fn, hsmul_d.fderiv]
    have hmax_le : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith [mem_closedBall_zero_iff.mp hv])
    have hmax_sq : (max 0 (‖v‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1)]
    have h1 : ‖χ_B v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2))‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans
        (((hD2_bd v hv_eps).trans (by gcongr)).trans hSmall1)
    have h2 : ‖(fderiv ℝ χ_B v).smulRight (g₂ v)‖ ≤ 1 / 8 := by
      have hχn : ‖fderiv ℝ χ_B v‖ ≤ 2 * M_st / Δ := by
        have := hχ_fd v; rwa [div_div_eq_mul_div, mul_comm M_st 2] at this
      exact (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul hχn ((hT2_bd v hv_eps).trans (by gcongr)) (norm_nonneg _) (by positivity)).trans hSmall2)
    exact (norm_add_le _ _).trans (by linarith)
  have hψ_d : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      (∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖) ∧ Function.Bijective (fderiv ℝ ψ v) := fun v hv => by
    have hvU : v ∈ U_v := by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv]
    have hsub_d : fderiv ℝ (fun w => ψ w - w) v = fderiv ℝ ψ v - ContinuousLinearMap.id ℝ (Euc 2) :=
      (((hψ_cd.contDiffAt (hUv_open.mem_nhds hvU)).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id v)).fderiv
    have hlo : ∀ h : Euc 2, (3 / 4 : ℝ) * ‖h‖ ≤ ‖fderiv ℝ ψ v h‖ := fun h => by
      have h1 : ‖fderiv ℝ ψ v h - h‖ ≤ (1 / 4 : ℝ) * ‖h‖ := by
        have hbd := hdiff_bd v hv
        rw [hsub_d] at hbd
        have := ContinuousLinearMap.le_opNorm (fderiv ℝ ψ v - ContinuousLinearMap.id ℝ (Euc 2)) h
        rw [sub_apply, ContinuousLinearMap.id_apply] at this
        exact this.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg h))
      have htri := norm_add_le (fderiv ℝ ψ v h) (h - fderiv ℝ ψ v h)
      rw [add_sub_cancel, norm_sub_rev] at htri; linarith
    have hinj : Function.Injective (fderiv ℝ ψ v) := by
      rw [injective_iff_map_eq_zero]; intro h hh
      have := hlo h; rw [hh, norm_zero] at this; exact norm_le_zero_iff.mp (by linarith)
    exact ⟨hlo, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨hψ_cd, fun v hv => ⟨hdiff_bd v hv, (hψ_d v hv).1, (hψ_d v hv).2⟩, ?_, ?_, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂
    have hm := (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le
      (f := fun w => ψ w - w)
      (fun v hv => ((hψ_cd.contDiffAt (hUv_open.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [mem_closedBall_zero_iff.mp hv])))).differentiableAt (by simp)).sub differentiableAt_id)
      hdiff_bd hv₂ hv₁
    have htri := norm_add_le (ψ v₁ - ψ v₂) ((v₁ - v₂) - (ψ v₁ - ψ v₂))
    rw [add_sub_cancel, show (v₁ - v₂) - (ψ v₁ - ψ v₂) = -((ψ v₁ - v₁) - (ψ v₂ - v₂)) by abel, norm_neg] at htri
    linarith
  · intro v hv; dsimp only [ψ]; rw [hχ_1 v hv, one_smul, add_sub_cancel]
  · intro v hv; dsimp only [ψ]; rw [hχ_0 v hv, zero_smul, add_zero]
  · intro v hv
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := Metric.closedBall_subset_closedBall hrmid_le hv
    have hmax_le : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith [mem_closedBall_zero_iff.mp hv])
    have hmax_sq : (max 0 (‖v‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v‖ - 1)]
    dsimp only [ψ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hχ_01 v).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_01 v).2).trans ((hT2_bd v hv_eps).trans (by gcongr))

/-- Lipschitz bound for `fderiv ℝ T` on a convex product box `childBAnnProdBox p_0 δ R`. -/
lemma childBAnn_fderiv_lip_on_prodBox
    {T : Euc4 → Euc4} {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 : Euc 2} {δ R M_T : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_in_Wt : childBAnnProdBox p_0 δ R ⊆ W_t)
    (hBox_d2 : ∀ q ∈ childBAnnProdBox p_0 δ R, ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    {a b : Euc4} (ha : a ∈ childBAnnProdBox p_0 δ R) (hb : b ∈ childBAnnProdBox p_0 δ R) :
    ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖ := by
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
  exact (childBAnnProdBox_convex p_0 δ R).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (hTfd_cd.contDiffAt (hWt_open.mem_nhds (hBox_in_Wt hq))).differentiableAt (by simp))
    hBox_d2 hb ha

/-- Abstract two-block `(v, ξ)` contraction lemma yielding `fderiv`-bijectivity and global `InjOn`
for a unified Phase-BC map `Ψ_BC(ξ, v) = (T₁(v) + A_T(v) ξ + χ_C(v) R₁(ξ, v), ψ(v) + χ_C(v) R₂(ξ, v))`. -/
lemma childBAnn_phaseBC_bij_and_inj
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
        have := euc4FstCLM.hasFDerivAt.comp ξ (hdiff_Ψ.hasFDerivAt.comp ξ (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v ξ))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Fst_mk] using this
      have hr : HasFDerivAt (F₁ ξ) (euc4FstCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4)) v := by
        have := euc4FstCLM.hasFDerivAt.comp v (hdiff_Ψ.hasFDerivAt.comp v (childBAnn_hasFDerivAt_prod_inr ξ v))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Fst_mk] using this
      rw [hl.fderiv, hr.fderiv]
      change euc4FstCLM (fderiv ℝ Ψ_BC _ (childBAnnInl4 hξv)) + euc4FstCLM (fderiv ℝ Ψ_BC _ (childBAnnInr4 hv_v)) = 0
      rw [← map_add, ← map_add, ← hsplit, hh, map_zero]
    have hF2_eq0 : fderiv ℝ (fun x => F₂ x v) ξ hξv + fderiv ℝ (F₂ ξ) v hv_v = 0 := by
      have hl : HasFDerivAt (fun x => F₂ x v) (euc4SndCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInl4)) ξ := by
        have := euc4SndCLM.hasFDerivAt.comp ξ (hdiff_Ψ.hasFDerivAt.comp ξ (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v ξ))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Snd_mk] using this
      have hr : HasFDerivAt (F₂ ξ) (euc4SndCLM.comp ((fderiv ℝ Ψ_BC (euc2ProdToEuc4 (ξ, v))).comp childBAnnInr4)) v := by
        have := euc4SndCLM.hasFDerivAt.comp v (hdiff_Ψ.hasFDerivAt.comp v (childBAnn_hasFDerivAt_prod_inr ξ v))
        simpa only [Function.comp_def, hΨ_split, childBAnn_euc4Snd_mk] using this
      rw [hl.fderiv, hr.fderiv]
      change euc4SndCLM (fderiv ℝ Ψ_BC _ (childBAnnInl4 hξv)) + euc4SndCLM (fderiv ℝ Ψ_BC _ (childBAnnInr4 hv_v)) = 0
      rw [← map_add, ← map_add, ← hsplit, hh, map_zero]
    obtain ⟨L₁, hL1_d, hL1_bd⟩ := hR1_dξ v hv ξ hξ
    have hF1_dξ : HasFDerivAt (fun x => F₁ x v) (A_T v + χ_C v • L₁) ξ :=
      ((A_T v).hasFDerivAt.const_add (T₁ v)).add (hL1_d.const_smul (χ_C v))
    have hB1 : (3 / 4 : ℝ) * c_A * ‖hξv‖ ≤ (c_A / (16 * M_T)) * ‖hv_v‖ := by
      have hlo : (3 / 4 : ℝ) * c_A * ‖hξv‖ ≤ ‖fderiv ℝ (fun x => F₁ x v) ξ hξv‖ := by
        rw [hF1_dξ.fderiv, add_apply, smul_apply]
        have ha := hA_lo v hv hξv
        have hb : ‖χ_C v • L₁ hξv‖ ≤ (c_A / 4) * ‖hξv‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
            ((ContinuousLinearMap.le_opNorm L₁ hξv).trans (mul_le_mul_of_nonneg_right hL1_bd (norm_nonneg _)))
        have htri := norm_add_le (A_T v hξv + χ_C v • L₁ hξv) (-(χ_C v • L₁ hξv))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith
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
        have ha := hψ_lo v hv hv_v
        have hb : ‖fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v‖ ≤ (1 / 4 : ℝ) * ‖hv_v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hχR2_dv_bd ξ hξ v hv).2 (norm_nonneg _))
        have htri := norm_add_le (fderiv ℝ ψ v hv_v + fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v)
          (-(fderiv ℝ (fun w => χ_C w • R₂ ξ w) v hv_v))
        rw [add_neg_cancel_right, norm_neg] at htri; linarith
      have hhi : ‖fderiv ℝ (F₂ ξ) v hv_v‖ ≤ M_T * ‖hξv‖ := by
        rw [show fderiv ℝ (F₂ ξ) v hv_v = -(fderiv ℝ (fun x => F₂ x v) ξ hξv) from eq_neg_of_add_eq_zero_right hF2_eq0,
          norm_neg, hF2_dξ.fderiv, smul_apply, norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
          ((ContinuousLinearMap.le_opNorm L₂ hξv).trans (mul_le_mul_of_nonneg_right hL2_bd (norm_nonneg _)))
      exact hlo.trans hhi
    have hB1' : (3 / 4 : ℝ) * c_A * (M_T * ‖hξv‖) ≤ (c_A / 16) * ‖hv_v‖ := by
      have := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ M_T)
      have hrew : M_T * (c_A / (16 * M_T) * ‖hv_v‖) = (c_A / 16) * ‖hv_v‖ := by field_simp [show M_T ≠ 0 by linarith]
      nlinarith only [this, hrew]
    have hv0 : hv_v = 0 := norm_le_zero_iff.mp (by nlinarith only [hB1', hB2, hcA, norm_nonneg hv_v])
    have hξ0 : hξv = 0 := norm_le_zero_iff.mp (by rw [hv0, norm_zero, mul_zero] at hB1; nlinarith only [hB1, hcA, norm_nonneg hξv])
    rw [hsplit, hξ0, hv0, map_zero, map_zero, add_zero]
  · rintro _ ⟨⟨ξ₁, v₁⟩, ⟨hξ₁, hv₁⟩, rfl⟩ _ ⟨⟨ξ₂, v₂⟩, ⟨hξ₂, hv₂⟩, rfl⟩ hEq
    rw [hΨ_split, hΨ_split] at hEq
    have hF1_eq : F₁ ξ₁ v₁ = F₁ ξ₂ v₂ := by simpa only [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq
    have hF2_eq : F₂ ξ₁ v₁ = F₂ ξ₂ v₂ := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have h1_ξ : (3 / 4 : ℝ) * c_A * ‖ξ₁ - ξ₂‖ ≤ ‖F₁ ξ₁ v₁ - F₁ ξ₂ v₁‖ := by
      rw [show F₁ ξ₁ v₁ - F₁ ξ₂ v₁ = A_T v₁ (ξ₁ - ξ₂) + χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁) by dsimp only [F₁]; rw [map_sub, smul_sub]; abel]
      have ha := hA_lo v₁ hv₁ (ξ₁ - ξ₂)
      have hb : ‖χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁)‖ ≤ (c_A / 4) * ‖ξ₁ - ξ₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v₁).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v₁).2).trans (hR1_lip_ξ v₁ hv₁ ξ₁ hξ₁ ξ₂ hξ₂)
      have htri := norm_add_le (A_T v₁ (ξ₁ - ξ₂) + χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁)) (-(χ_C v₁ • (R₁ ξ₁ v₁ - R₁ ξ₂ v₁)))
      rw [add_neg_cancel_right, norm_neg] at htri; linarith
    have h1_v : ‖F₁ ξ₂ v₁ - F₁ ξ₂ v₂‖ ≤ (c_A / (16 * M_T)) * ‖v₁ - v₂‖ :=
      (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hF1_dv_bd ξ₂ hξ₂ w hw).1) (fun w hw => (hF1_dv_bd ξ₂ hξ₂ w hw).2) hv₂ hv₁
    have hB1 : (3 / 4 : ℝ) * c_A * ‖ξ₁ - ξ₂‖ ≤ (c_A / (16 * M_T)) * ‖v₁ - v₂‖ := by
      rw [show F₁ ξ₁ v₁ - F₁ ξ₂ v₁ = -(F₁ ξ₂ v₁ - F₁ ξ₂ v₂) by rw [hF1_eq]; abel, norm_neg] at h1_ξ
      exact h1_ξ.trans h1_v
    have h2_v : (1 / 2 : ℝ) * ‖v₁ - v₂‖ ≤ ‖F₂ ξ₁ v₁ - F₂ ξ₁ v₂‖ := by
      rw [show F₂ ξ₁ v₁ - F₂ ξ₁ v₂ = (ψ v₁ - ψ v₂) + (χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂) by dsimp only [F₂]; abel]
      have ha := hψ_bilip v₁ hv₁ v₂ hv₂
      have hb : ‖χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ :=
        (convex_closedBall (0 : Euc 2) r_mid).norm_image_sub_le_of_norm_fderiv_le
          (f := fun w => χ_C w • R₂ ξ₁ w)
          (fun w hw => (hχR2_dv_bd ξ₁ hξ₁ w hw).1) (fun w hw => (hχR2_dv_bd ξ₁ hξ₁ w hw).2) hv₂ hv₁
      have htri := norm_add_le ((ψ v₁ - ψ v₂) + (χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂)) (-(χ_C v₁ • R₂ ξ₁ v₁ - χ_C v₂ • R₂ ξ₁ v₂))
      rw [add_neg_cancel_right, norm_neg] at htri; linarith
    have h2_ξ : ‖F₂ ξ₁ v₂ - F₂ ξ₂ v₂‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := by
      rw [show F₂ ξ₁ v₂ - F₂ ξ₂ v₂ = χ_C v₂ • (R₂ ξ₁ v₂ - R₂ ξ₂ v₂) by dsimp only [F₂]; rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg (hχC_01 v₂).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v₂).2).trans (hR2_lip_ξ v₂ hv₂ ξ₁ hξ₁ ξ₂ hξ₂)
    have hB2 : (1 / 2 : ℝ) * ‖v₁ - v₂‖ ≤ M_T * ‖ξ₁ - ξ₂‖ := by
      rw [show F₂ ξ₁ v₁ - F₂ ξ₁ v₂ = -(F₂ ξ₁ v₂ - F₂ ξ₂ v₂) by rw [hF2_eq]; abel, norm_neg] at h2_v
      exact h2_v.trans h2_ξ
    have hB1' : (3 / 4 : ℝ) * c_A * (M_T * ‖ξ₁ - ξ₂‖) ≤ (c_A / 16) * ‖v₁ - v₂‖ := by
      have := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ M_T)
      have hrew : M_T * (c_A / (16 * M_T) * ‖v₁ - v₂‖) = (c_A / 16) * ‖v₁ - v₂‖ := by field_simp [show M_T ≠ 0 by linarith]
      nlinarith only [this, hrew]
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith only [hB1', hB2, hcA, norm_nonneg (v₁ - v₂)]))
    have hξ_eq : ξ₁ = ξ₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (by rw [hv_eq, sub_self, norm_zero, mul_zero] at hB1; nlinarith only [hB1, hcA, norm_nonneg (ξ₁ - ξ₂)]))
    rw [hξ_eq, hv_eq]

end SeamBlendHelpers

#print axioms childBAnn_isOpen_bij_fderiv4D
#print axioms childBAnn_seamTransition_normalBlend_diffeo
#print axioms childBAnn_phaseBC_bij_and_inj

end Poincare4DModern.Core
