import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A5_BaseTurnCuspAndFixedClear4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A6: Seam-Bridge Determinant, Cone & Obstacle Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A6_SeamBridgeHelpers4D`)

Modular Euclidean and obstacle-upgrade helpers supporting the Stage-1 base-to-torus seam-crossing
bridge (`ChildBAnn_02A7` & `ChildBAnn_02A`):
1. `childBAnn_pick_flipW_det_pos`: chooses `flipW : Bool` at `p_0` and certifies
   `0 < det (A_T(q_ex, 0) ∘ L_end ∘ tgReflY2D flipW)` uniformly over `closedBall p_0 δ_0` via IVT.
2. `childBAnn_seam_forwardCone_of_T`: second-order Taylor + `v`-drift forward-cone estimate for
   `T_1(q_ex, v)` when `q_ex = p_0 + L • e_0` with `L ≈ h / (512 * M_st * M_T)`.
3. `childBAnn_cone_segment_pert`: convex cone stability under segments `[a, b]` and `η_δ`-balls.
4. `childBAnn_disj_v5cStage1ExtObstacle_of_stage1_local`: upgrades Stage-1 + `cdx25B_allLocalAndCollar`
   clearance to full `v5cStage1ExtObstacle S1 x.1` clearance for any branch `x`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBridgeHelpers

/-- Pick `flipW : Bool` at `p_0` so `det(A_T(q_ex, 0) ∘ L_end ∘ tgReflY2D flipW) > 0` for EVERY
`q_ex ∈ Metric.closedBall p_0 δ_0` via 2×2 determinant continuity and IVT. -/
lemma childBAnn_pick_flipW_det_pos
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 : Euc 2} {δ_0 ε_0 : ℝ} (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0)
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hBox_bij : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)))
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_bij : Function.Bijective L_end) :
    ∃ flipW : Bool,
      ∀ q_ex ∈ Metric.closedBall p_0 δ_0,
        0 < LinearMap.det ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
          (L_end.comp (tgReflY2D flipW))).toLinearMap := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_eq : ∀ L : Euc 2 →L[ℝ] Euc 2,
      LinearMap.det L.toLinearMap = L (b2 0) 0 * L (b2 1) 1 - L (b2 1) 0 * L (b2 0) 1 := fun L => by
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b2, ContinuousLinearMap.coe_coe]
    rfl
  have hdet_ne : ∀ L : Euc 2 →L[ℝ] Euc 2, Function.Bijective L → LinearMap.det L.toLinearMap ≠ 0 := fun L hL h0 => by
    let e := LinearEquiv.ofBijective L.toLinearMap hL
    have h1 : LinearMap.det (L.toLinearMap.comp e.symm.toLinearMap) = 1 := by
      rw [show L.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from LinearMap.ext fun y => e.apply_symm_apply y,
        LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at h1; norm_num at h1
  have hdet_t : LinearMap.det (tgReflY2D true).toLinearMap = 1 := by
    rw [hdet_eq]; simp [b2, tgReflY2D, EuclideanSpace.basisFun_apply]
  have hdet_f : LinearMap.det (tgReflY2D false).toLinearMap = -1 := by
    rw [hdet_eq]; simp [b2, tgReflY2D, EuclideanSpace.basisFun_apply]
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun q =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q, 0))).comp childBAnnInl4)
  have h0_mem : (0 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
    mem_closedBall_self (by linarith only [hε0])
  have hAT_bij : ∀ q ∈ Metric.closedBall p_0 δ_0, Function.Bijective (A_T q) := fun q hq =>
    hBox_bij _ ⟨(q, 0), ⟨hq, h0_mem⟩, rfl⟩
  let M0 : Euc 2 →L[ℝ] Euc 2 := (A_T p_0).comp L_end
  have hM0_ne : LinearMap.det M0.toLinearMap ≠ 0 :=
    hdet_ne M0 ((hAT_bij p_0 (mem_closedBall_self hδ0.le)).comp hLend_bij)
  let flipW : Bool := decide (0 < LinearMap.det M0.toLinearMap)
  have hflip_bij : Function.Bijective (tgReflY2D flipW) :=
    ⟨fun a b h => by
      have h1 : tgReflY2D flipW (tgReflY2D flipW a) = tgReflY2D flipW (tgReflY2D flipW b) := congrArg (tgReflY2D flipW) h
      rwa [tgReflY2D_invol, tgReflY2D_invol] at h1,
     fun y => ⟨tgReflY2D flipW y, tgReflY2D_invol flipW y⟩⟩
  refine ⟨flipW, fun q_ex hqex => ?_⟩
  let γ : ℝ → Euc 2 := fun t => p_0 + t • (q_ex - p_0)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall p_0 δ_0 := fun t ht => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : γ t - p_0 = t • (q_ex - p_0) := by dsimp only [γ]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex)
  let K : ℝ → (Euc 2 →L[ℝ] Euc 2) := fun t => (A_T (γ t)).comp (L_end.comp (tgReflY2D flipW))
  let f : ℝ → ℝ := fun t => LinearMap.det (K t).toLinearMap
  have hK_cont : ContinuousOn K (Set.Icc 0 1) := by
    have hfd_cont : ContinuousOn (fderiv ℝ T) W_t :=
      (hT_cd.fderiv_of_isOpen hWt_open (m := 1) (by simp)).continuousOn
    have hγ4_cont : Continuous (fun t : ℝ => euc2ProdToEuc4 (γ t, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
    have hγ4_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, euc2ProdToEuc4 (γ t, 0) ∈ W_t := fun t ht =>
      hBox_sub ⟨(γ t, 0), ⟨Metric.closedBall_subset_closedBall (by linarith only [hδ0]) (hγ_ball t ht),
        mem_closedBall_self (by linarith only [hε0])⟩, rfl⟩
    have hAT_cont : ContinuousOn (fun t => A_T (γ t)) (Set.Icc 0 1) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)) euc4FstCLM).continuous.comp_continuousOn
        (((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).flip childBAnnInl4).continuous.comp_continuousOn
          (hfd_cont.comp hγ4_cont.continuousOn hγ4_mem))
    exact ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip (L_end.comp (tgReflY2D flipW))).continuous.comp_continuousOn hAT_cont
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hfeq : f = fun t => K t (b2 0) 0 * K t (b2 1) 1 - K t (b2 1) 0 * K t (b2 0) 1 :=
      funext fun t => hdet_eq (K t)
    rw [hfeq]
    have hev : ∀ (i j : Fin 2), ContinuousOn (fun t => K t (b2 i) j) (Set.Icc 0 1) := fun i j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (Euc 2) (b2 i)).continuous.comp_continuousOn hK_cont)
    exact ((hev 0 0).mul (hev 1 1)).sub ((hev 1 0).mul (hev 0 1))
  have hf0 : 0 < f 0 := by
    have hK0 : (K 0).toLinearMap = M0.toLinearMap.comp (tgReflY2D flipW).toLinearMap := by
      ext v i; simp only [K, M0, γ, zero_smul, add_zero]; rfl
    change 0 < LinearMap.det (K 0).toLinearMap
    rw [hK0, LinearMap.det_comp]
    by_cases hpos : 0 < LinearMap.det M0.toLinearMap
    · have hf_t : flipW = true := decide_eq_true hpos
      rw [hf_t, hdet_t, mul_one]; exact hpos
    · have hf_f : flipW = false := decide_eq_false hpos
      have hneg : LinearMap.det M0.toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hpos) hM0_ne
      rw [hf_f, hdet_f]; linarith only [hneg]
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht =>
    hdet_ne (K t) (((hAT_bij (γ t) (hγ_ball t ht)).comp hLend_bij).comp hflip_bij)
  have hf1 : 0 < f 1 := by
    by_contra hle
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont ⟨not_lt.mp hle, hf0.le⟩
    exact hf_ne t ht hft
  have hγ1 : γ 1 = q_ex := by dsimp only [γ]; rw [one_smul, add_sub_cancel]
  simpa only [f, K, hγ1] using hf1

/-- Pure Euclidean forward-cone estimate for `T_1(q_ex, v)` when `q_ex = p_0 + L • e_0` with
`L ≈ h / (512 * M_st * M_T)` and `h ≤ κ_sec / (8192 * M_st * M_T ^ 2)`. -/
lemma childBAnn_seam_forwardCone_of_T
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 u_seam : Euc 2} {z_seam : BoundaryS1} {δ_0 ε_0 M_T M_st κ_sec h L : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hT_seam : ∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hMT1 : 1 ≤ M_T) (hMst1 : 1 ≤ M_st) (hκ0 : 0 < κ_sec)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)))
    (hκ_sec : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1)
    (hh0 : 0 < h) (hh_ε : h ≤ ε_0) (hh_δ : h ≤ δ_0 / 4)
    (hh_κ : h ≤ κ_sec / (8192 * M_st * M_T ^ 2))
    (hL_lo : (3 / 4 : ℝ) * (h / (512 * M_st * M_T)) ≤ L)
    (hL_hi : L ≤ (5 / 4 : ℝ) * (h / (512 * M_st * M_T))) :
    let e_0 : Euc 2 := WithLp.toLp 2 ![1, 0]
    let q_ex : Euc 2 := p_0 + L • e_0
    let θ_sec : ℝ := κ_sec / (8 * M_T)
    ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + h →
      let u_T := euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
      (3 / 4 : ℝ) * κ_sec * L ≤ inner ℝ z_seam.1 (u_T - u_seam) ∧
      ‖u_T - u_seam‖ ≤ 2 * M_T * L ∧
      3 * θ_sec * ‖u_T - u_seam‖ ≤ inner ℝ z_seam.1 (u_T - u_seam) := by
  intro e_0 q_ex θ_sec v hv1 hv2 u_T
  have he0_norm : ‖e_0‖ = 1 := by
    have hsq : ‖e_0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e_0]
    nlinarith only [hsq, norm_nonneg e_0]
  have hL0 : 0 < L := by
    have hpos : 0 < (3 / 4 : ℝ) * (h / (512 * M_st * M_T)) := by positivity
    linarith only [hpos, hL_lo]
  have hL_le_h : L ≤ h := by
    have h1 : h / (512 * M_st * M_T) ≤ h / 2 :=
      div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1, hMT1])
    linarith only [hL_hi, h1, hh0]
  have hqex_dist : ‖q_ex - p_0‖ = L := by
    rw [show q_ex - p_0 = L • e_0 by dsimp only [q_ex]; abel, norm_smul, Real.norm_of_nonneg hL0.le, he0_norm, mul_one]
  have hqex_mem : q_ex ∈ Metric.closedBall p_0 δ_0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]; linarith only [hL_le_h, hh_δ, hδ0]
  have hκ_le_MT : κ_sec ≤ M_T := by
    have h1 := hκ_sec 0 (mem_closedBall_self zero_le_one)
    have hcs := real_inner_le_norm (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, 0))) (childBAnnInl4 e_0))) z_seam.1
    rw [norm_eq_one_of_boundaryS1 z_seam, mul_one] at hcs
    have h0b : euc2ProdToEuc4 (p_0, 0) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(p_0, 0), ⟨mem_closedBall_self hδ0.le, mem_closedBall_self (by linarith only [hε0])⟩, rfl⟩
    have h2 : ‖euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, 0))) (childBAnnInl4 e_0))‖ ≤ M_T :=
      (ContinuousLinearMap.le_opNorm (euc4FstCLM.comp ((fderiv ℝ T _).comp childBAnnInl4)) e_0).trans
        ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h0b).1) he0_norm.le (norm_nonneg _) (by linarith only [hMT1])).trans_eq (mul_one _))
    linarith only [h1, hcs, h2]
  let v_p : Euc 2 := ‖v‖⁻¹ • v
  have hvp_norm : ‖v_p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hv1])), inv_mul_cancel₀ (by linarith only [hv1])]
  have hvp_mem : v_p ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hvp_norm.le
  have hdv_p : ‖v - v_p‖ = ‖v‖ - 1 := by
    have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
      sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hv1])]
  have hbox_sub1 : childBAnnProdBox p_0 δ_0 (1 + ε_0) ⊆ W_t := fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ =>
    hBox_sub ⟨(a, b), ⟨Metric.closedBall_subset_closedBall (by linarith only [hδ0]) ha,
      Metric.closedBall_subset_closedBall (by linarith only [hε0]) hb⟩, h⟩
  have hfd_lip : ∀ a ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0), ∀ b ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ M_T * ‖a - b‖ := fun _ ha _ hb =>
    childBAnn_fderiv_lip_on_prodBox hWt_open hT_cd hbox_sub1 (fun q hq => (hBox_est q hq).2) ha hb
  have hErr_q : ‖(euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p))) - u_seam) -
      L • euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e_0))‖ ≤ M_T * L ^ 2 := by
    let g : Euc 2 → Euc 2 := fun x =>
      euc4FstCLM (T (euc2ProdToEuc4 (x, v_p))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 (x - p_0)))
    have hbox_x : ∀ x ∈ segment ℝ p_0 q_ex, euc2ProdToEuc4 (x, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := fun x hx =>
      ⟨(x, v_p), ⟨(convex_closedBall p_0 δ_0).segment_subset (mem_closedBall_self hδ0.le) hqex_mem hx,
        Metric.closedBall_subset_closedBall (by linarith only [hε0]) hvp_mem⟩, rfl⟩
    have hg_d : ∀ x ∈ segment ℝ p_0 q_ex, HasFDerivAt g
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (x, v_p)) - fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))).comp childBAnnInl4)) x := fun x hx => by
      have hTd := ((hT_cd.contDiffAt (hWt_open.mem_nhds (hbox_sub1 (hbox_x x hx)))).differentiableAt (by simp)).hasFDerivAt
      have h1 := euc4FstCLM.hasFDerivAt.comp x (hTd.comp x (by simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl 0 v_p x))
      have h2 := (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))).comp childBAnnInl4)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p_0)
      exact (h1.sub h2).congr_fderiv (by ext h; simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub])
    have hm := (convex_segment p_0 q_ex).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M_T * L)
      (fun x hx => (hg_d x hx).differentiableAt)
      (fun x hx => by
        rw [(hg_d x hx).fderiv]
        have h0b := hbox_x p_0 (left_mem_segment ℝ p_0 q_ex)
        refine (childBAnn_opNorm_fst_inl _).trans ((hfd_lip _ (hbox_x x hx) _ h0b).trans ?_)
        have hd_x : ‖euc2ProdToEuc4 (x, v_p) - euc2ProdToEuc4 (p_0, v_p)‖ = ‖x - p_0‖ := by
          have := childBAnn_euc4_dist_inl p_0 (x - p_0) v_p; rwa [add_sub_cancel] at this
        have hx_le : ‖x - p_0‖ ≤ L := by
          rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
          have : a • p_0 + b • q_ex - p_0 = b • (q_ex - p_0) := by rw [show a = 1 - b by linarith only [hab]]; module
          rw [this, norm_smul, Real.norm_of_nonneg hb, hqex_dist]; exact mul_le_of_le_one_left hL0.le (by linarith only [ha, hab])
        rw [hd_x]; exact mul_le_mul_of_nonneg_left hx_le (by linarith only [hMT1]))
      (left_mem_segment ℝ p_0 q_ex) (right_mem_segment ℝ p_0 q_ex)
    have hg0 : g p_0 = u_seam := by
      dsimp only [g]; rw [sub_self, map_zero, map_zero, map_zero, sub_zero, hT_seam v_p hvp_mem, childBAnn_euc4Fst_mk]
    rw [hg0] at hm; dsimp only [g] at hm; rw [hqex_dist, show q_ex - p_0 = L • e_0 by dsimp only [q_ex]; abel,
      map_smul, map_smul, map_smul] at hm
    have hrew : (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p))) - L • euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e_0))) - u_seam =
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p))) - u_seam) - L • euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e_0)) := by abel
    rw [hrew] at hm; nlinarith only [hm]
  have hErr_v : ‖u_T - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p)))‖ ≤ M_T * (L + h) * h := by
    have hseg_w : ∀ w ∈ segment ℝ v_p v, ‖w‖ ≤ 1 + h ∧ max 0 (‖w‖ - 1) ≤ h := fun w hw => by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : ‖a • v_p + b • v‖ ≤ 1 + h := by
        calc ‖a • v_p + b • v‖ ≤ a * ‖v_p‖ + b * ‖v‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_smul a v_p, norm_smul b v, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * (1 + h) + b * (1 + h) := add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hvp_norm, hh0]) ha)
              (mul_le_mul_of_nonneg_left hv2 hb)
          _ = 1 + h := by rw [← add_mul, hab, one_mul]
      exact ⟨h1, max_le hh0.le (by linarith only [h1])⟩
    have hg_d : ∀ w ∈ segment ℝ v_p v, HasFDerivAt (fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, x))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))).comp childBAnnInr4)) w := fun w hw => by
      have hmem : euc2ProdToEuc4 (q_ex, w) ∈ W_t :=
        hBox_sub ⟨(q_ex, w), ⟨Metric.closedBall_subset_closedBall (by linarith only [hδ0]) hqex_mem,
          mem_closedBall_zero_iff.mpr (by linarith only [(hseg_w w hw).1, hh_ε, hε0])⟩, rfl⟩
      exact euc4FstCLM.hasFDerivAt.comp w
        ((((hT_cd.contDiffAt (hWt_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp w (childBAnn_hasFDerivAt_prod_inr q_ex w))
    have hm := (convex_segment v_p v).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, x))))
      (fun w hw => (hg_d w hw).differentiableAt)
      (fun w hw => by
        rw [(hg_d w hw).fderiv]
        have h1 := hDeriv_bd q_ex hqex_mem w (mem_closedBall_zero_iff.mpr ((hseg_w w hw).1.trans (by linarith only [hh_ε])))
        rw [hqex_dist] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hseg_w w hw).2) (by linarith only [hMT1])))
      (left_mem_segment ℝ v_p v) (right_mem_segment ℝ v_p v)
    rw [hdv_p] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith only [hv2]) (by positivity))
  let main_vec : Euc 2 := L • euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e_0))
  let err : Euc 2 := (u_T - u_seam) - main_vec
  have herr_bd : ‖err‖ ≤ (1 / 4 : ℝ) * κ_sec * L := by
    have htri : ‖err‖ ≤ M_T * L ^ 2 + M_T * (L + h) * h := by
      have hrew : err = (u_T - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p)))) +
          ((euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_p))) - u_seam) - main_vec) := by dsimp only [err]; abel
      rw [hrew]; exact (norm_add_le _ _).trans (by linarith only [hErr_q, hErr_v])
    have hMTh : M_T * h ≤ κ_sec / (8192 * M_st * M_T) := by
      have h1 := mul_le_mul_of_nonneg_left hh_κ (by linarith only [hMT1] : (0 : ℝ) ≤ M_T)
      have h2 : M_T * (κ_sec / (8192 * M_st * M_T ^ 2)) = κ_sec / (8192 * M_st * M_T) := by
        rw [show 8192 * M_st * M_T ^ 2 = (8192 * M_st * M_T) * M_T by ring, ← mul_div_assoc, mul_comm M_T κ_sec,
          mul_div_mul_right _ _ (show M_T ≠ 0 by linarith only [hMT1])]
      linarith only [h1, h2]
    have hMTh_16 : M_T * h ≤ κ_sec / 16 := by
      have hden : (16 : ℝ) ≤ 8192 * M_st * M_T := by nlinarith only [hMst1, hMT1]
      exact hMTh.trans (div_le_div_of_nonneg_left hκ0.le (by norm_num) hden)
    have hMTL : M_T * L ≤ κ_sec / 16 := (mul_le_mul_of_nonneg_left hL_le_h (by linarith only [hMT1])).trans hMTh_16
    have ht1 : M_T * L ^ 2 ≤ (κ_sec / 16) * L := by nlinarith only [hMTL, hL0]
    have ht2 : M_T * L * h ≤ (κ_sec / 16) * L := by nlinarith only [hMTh_16, hL0]
    have ht3 : M_T * h ^ 2 ≤ (κ_sec / 12) * L := by
      have h1 : M_T * h ^ 2 ≤ (κ_sec / (8192 * M_st * M_T)) * h := by nlinarith only [hMTh, hh0]
      have h2 : (κ_sec / (8192 * M_st * M_T)) * h = (κ_sec / 12) * ((3 / 4 : ℝ) * (h / (512 * M_st * M_T))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hL_lo (by positivity))
    nlinarith only [htri, ht1, ht2, ht3, hκ0, hL0]
  have hmain_inner : κ_sec * L ≤ inner ℝ z_seam.1 main_vec := by
    dsimp only [main_vec]; rw [inner_smul_right, real_inner_comm]
    have := mul_le_mul_of_nonneg_left (hκ_sec v_p hvp_mem) hL0.le
    linarith only [this]
  have herr_inner : |inner ℝ z_seam.1 err| ≤ (1 / 4 : ℝ) * κ_sec * L := by
    have hcs := abs_real_inner_le_norm z_seam.1 err
    rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs
    exact hcs.trans herr_bd
  have hinner_lo : (3 / 4 : ℝ) * κ_sec * L ≤ inner ℝ z_seam.1 (u_T - u_seam) := by
    rw [show u_T - u_seam = main_vec + err by dsimp only [err]; abel, inner_add_right]
    linarith only [hmain_inner, (abs_le.mp herr_inner).1]
  have hmain_norm : ‖main_vec‖ ≤ M_T * L := by
    dsimp only [main_vec]; rw [norm_smul, Real.norm_of_nonneg hL0.le]
    have h0b : euc2ProdToEuc4 (p_0, v_p) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(p_0, v_p), ⟨mem_closedBall_self hδ0.le, Metric.closedBall_subset_closedBall (by linarith only [hε0]) hvp_mem⟩, rfl⟩
    have h1 : ‖euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v_p))) (childBAnnInl4 e_0))‖ ≤ M_T :=
      (ContinuousLinearMap.le_opNorm (euc4FstCLM.comp ((fderiv ℝ T _).comp childBAnnInl4)) e_0).trans
        ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h0b).1) he0_norm.le (norm_nonneg _) (by linarith only [hMT1])).trans_eq (mul_one _))
    nlinarith only [h1, hL0]
  have hnorm_hi : ‖u_T - u_seam‖ ≤ 2 * M_T * L := by
    rw [show u_T - u_seam = main_vec + err by dsimp only [err]; abel]
    have htri := norm_add_le main_vec err
    nlinarith only [htri, hmain_norm, herr_bd, hκ_le_MT, hL0]
  have hcone : 3 * θ_sec * ‖u_T - u_seam‖ ≤ inner ℝ z_seam.1 (u_T - u_seam) := by
    have h1 : 3 * θ_sec * (2 * M_T * L) = (3 / 4 : ℝ) * κ_sec * L := by
      have hM : M_T ≠ 0 := by linarith only [hMT1]
      dsimp only [θ_sec]
      rw [show 3 * (κ_sec / (8 * M_T)) * (2 * M_T * L) = (3 / 4 : ℝ) * κ_sec * L * (M_T / M_T) by
        simp only [div_eq_mul_inv, mul_inv]; ring, div_self hM, mul_one]
    have h2 : 3 * θ_sec * ‖u_T - u_seam‖ ≤ 3 * θ_sec * (2 * M_T * L) :=
      mul_le_mul_of_nonneg_left hnorm_hi (by dsimp only [θ_sec]; positivity)
    linarith only [h1, h2, hinner_lo]
  exact ⟨hinner_lo, hnorm_hi, hcone⟩

/-- Convex forward-cone stability under segments and `η_δ`-perturbations. -/
lemma childBAnn_cone_segment_pert
    {u_seam a b c p : Euc 2} {z_seam : BoundaryS1} {θ_sec r_lim r_min η_δ : ℝ}
    (hθ0 : 0 < θ_sec) (hθ_le : θ_sec ≤ 1 / 8) (hrlim0 : 0 < r_lim) (hrmin0 : 0 < r_min)
    (hη_lim : η_δ ≤ r_lim / 4) (hη_cone : η_δ ≤ (θ_sec / 2) * r_min)
    (ha_r : ‖a - u_seam‖ ≤ r_lim / 2) (ha_m : r_min ≤ inner ℝ z_seam.1 (a - u_seam))
    (ha_c : 3 * θ_sec * ‖a - u_seam‖ ≤ inner ℝ z_seam.1 (a - u_seam))
    (hb_r : ‖b - u_seam‖ ≤ r_lim / 2) (hb_m : r_min ≤ inner ℝ z_seam.1 (b - u_seam))
    (hb_c : 3 * θ_sec * ‖b - u_seam‖ ≤ inner ℝ z_seam.1 (b - u_seam))
    (hc : c ∈ segment ℝ a b) (hp : ‖p - c‖ ≤ η_δ) :
    r_min / 2 < ‖p - u_seam‖ ∧ ‖p - u_seam‖ < r_lim ∧
      θ_sec * ‖p - u_seam‖ < inner ℝ z_seam.1 (p - u_seam) := by
  rcases hc with ⟨s, t, hs, ht, hst, rfl⟩
  have hcu : s • a + t • b - u_seam = s • (a - u_seam) + t • (b - u_seam) := by
    rw [show s = 1 - t by linarith only [hst]]; module
  have hc_norm_le : ‖s • a + t • b - u_seam‖ ≤ s * ‖a - u_seam‖ + t * ‖b - u_seam‖ := by
    rw [hcu]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have hc_r : ‖s • a + t • b - u_seam‖ ≤ r_lim / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ha_r hs; have h2 := mul_le_mul_of_nonneg_left hb_r ht
    have hsum : s * (r_lim / 2) + t * (r_lim / 2) = r_lim / 2 := by rw [← add_mul, hst, one_mul]
    linarith only [hc_norm_le, h1, h2, hsum]
  have hc_inner : inner ℝ z_seam.1 (s • a + t • b - u_seam) =
      s * inner ℝ z_seam.1 (a - u_seam) + t * inner ℝ z_seam.1 (b - u_seam) := by
    rw [hcu, inner_add_right, inner_smul_right, inner_smul_right]
  have hc_m : r_min ≤ inner ℝ z_seam.1 (s • a + t • b - u_seam) := by
    have h1 := mul_le_mul_of_nonneg_left ha_m hs; have h2 := mul_le_mul_of_nonneg_left hb_m ht
    have hsum : s * r_min + t * r_min = r_min := by rw [← add_mul, hst, one_mul]
    linarith only [hc_inner, h1, h2, hsum]
  have hc_c : 3 * θ_sec * ‖s • a + t • b - u_seam‖ ≤ inner ℝ z_seam.1 (s • a + t • b - u_seam) := by
    nlinarith only [hc_inner, hc_norm_le, ha_c, hb_c, hs, ht, hθ0]
  have hc_ge_m : r_min ≤ ‖s • a + t • b - u_seam‖ := by
    have hcs := real_inner_le_norm z_seam.1 (s • a + t • b - u_seam)
    rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs; linarith only [hc_m, hcs]
  have hp_hi : ‖p - u_seam‖ ≤ ‖s • a + t • b - u_seam‖ + η_δ := by
    rw [show p - u_seam = (s • a + t • b - u_seam) + (p - (s • a + t • b)) by abel]
    exact (norm_add_le _ _).trans (by linarith only [hp])
  have hp_lo : ‖s • a + t • b - u_seam‖ - η_δ ≤ ‖p - u_seam‖ := by
    have htri := norm_add_le (p - u_seam) ((s • a + t • b) - p)
    rw [show (p - u_seam) + ((s • a + t • b) - p) = s • a + t • b - u_seam by abel, norm_sub_rev (s • a + t • b) p] at htri
    linarith only [htri, hp]
  have hp_inner_lo : inner ℝ z_seam.1 (s • a + t • b - u_seam) - η_δ ≤ inner ℝ z_seam.1 (p - u_seam) := by
    rw [show p - u_seam = (s • a + t • b - u_seam) + (p - (s • a + t • b)) by abel, inner_add_right]
    have hcs := abs_real_inner_le_norm z_seam.1 (p - (s • a + t • b))
    rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs
    linarith only [(abs_le.mp hcs).1, hp]
  refine ⟨by nlinarith only [hp_lo, hc_ge_m, hη_cone, hθ_le, hrmin0],
    by nlinarith only [hp_hi, hc_r, hη_lim, hrlim0], ?_⟩
  have hθp : θ_sec * ‖p - u_seam‖ ≤ θ_sec * ‖s • a + t • b - u_seam‖ + θ_sec * η_δ := by nlinarith only [hp_hi, hθ0]
  have hθm : θ_sec * r_min ≤ θ_sec * ‖s • a + t • b - u_seam‖ := mul_le_mul_of_nonneg_left hc_ge_m hθ0.le
  have hη0 : 0 ≤ η_δ := (norm_nonneg _).trans hp
  have hθη : θ_sec * η_δ ≤ (θ_sec / 2) * r_min := by nlinarith only [hη_cone, hθ_le, hη0]
  have hθr0 : 0 < θ_sec * r_min := mul_pos hθ0 hrmin0
  linarith only [hp_inner_lo, hc_c, hθp, hθm, hη_cone, hθη, hθr0]

/-- Compactness of `cdx25B_annulus` (`1 ≤ ‖u‖ ≤ 3/2`, `‖w‖ ≤ 1`). -/
lemma childBAnn_isCompact_cdx25B_annulus : IsCompact cdx25B_annulus := by
  have hEq : cdx25B_annulus = euc2ProdToEuc4 '' ({u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ×ˢ ClosedD2) := by
    ext z; constructor
    · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.mpr hz.2.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; simp only [cdx25B_annulus, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨hu.1, hu.2, mem_closedBall_zero_iff.mp hw⟩
  rw [hEq]
  exact (((isCompact_closedBall (0 : Euc 2) (3 / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun u hu => mem_closedBall_zero_iff.mpr hu.2).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous

/-- Tube lemma in the second coordinate: compact `A × ClosedD2 ⊆ V` (open) thickens to `A × closedBall 0 (1 + ε)`. -/
lemma childBAnn_tube_thickening_snd {A : Set (Euc 2)} {V : Set Euc4}
    (hA : IsCompact A) (hV : IsOpen V) (hSub : euc2ProdToEuc4 '' (A ×ˢ ClosedD2) ⊆ V) :
    ∃ ε > 0, euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)) ⊆ V := by
  obtain ⟨δ, hδ0, hth⟩ := ((hA.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open hV hSub
  refine ⟨δ / 2, half_pos hδ0, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  by_cases hv1 : ‖v‖ ≤ 1
  · exact hSub ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
  · have hv_gt : 1 < ‖v‖ := not_le.mp hv1
    let v_p : Euc 2 := ‖v‖⁻¹ • v
    have hvp_norm : ‖v_p‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hv_gt])), inv_mul_cancel₀ (by linarith only [hv_gt])]
    have hdv : ‖v - v_p‖ = ‖v‖ - 1 := by
      have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv_gt.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hv_gt])]
    refine hth (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v_p), ⟨(u, v_p), ⟨hu, mem_closedBall_zero_iff.mpr hvp_norm.le⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v_p) = euc2ProdToEuc4 (0, v - v_p) by
      change euc2ProdToEuc4CLM (u, v) - euc2ProdToEuc4CLM (u, v_p) = euc2ProdToEuc4CLM (0, v - v_p)
      rw [← map_sub]; congr 1; exact Prod.ext (sub_self u) rfl]
    have hle := (childBAnn_euc2ProdToEuc4_norm_le 0 (v - v_p)).trans (by rw [norm_zero, zero_add, hdv])
    linarith only [hle, mem_closedBall_zero_iff.mp hv, hδ0]

/-- Tube lemma in the first coordinate: `{u₀} × closedBall 0 R ⊆ V` (open) thickens to `childBAnnProdBox u₀ r R`. -/
lemma childBAnn_tube_thickening_fst {u₀ : Euc 2} {R : ℝ} {V : Set Euc4}
    (hV : IsOpen V) (hSub : euc2ProdToEuc4 '' ({u₀} ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ V) :
    ∃ r > 0, childBAnnProdBox u₀ r R ⊆ V := by
  obtain ⟨δ, hδ0, hth⟩ := ((isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) R)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open hV hSub
  refine ⟨δ / 2, half_pos hδ0, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  refine hth (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, v), ⟨(u₀, v), ⟨rfl, hv⟩, rfl⟩, ?_⟩)
  rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u₀, v) =
      euc2ProdToEuc4 (u₀ + (u - u₀), v) - euc2ProdToEuc4 (u₀, v) by rw [add_sub_cancel], childBAnn_euc4_dist_inl]
  linarith only [show ‖u - u₀‖ ≤ δ / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hu, hδ0]

end SeamBridgeHelpers

section ObstacleUpgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Upgrade `Stage-1` + `cdx25B_allLocalAndCollar` disjointness to full `v5cStage1ExtObstacle S1 x.1`
disjointness for any `x` (using `cdx25B_clear_all_collars_of_stage1`). -/
lemma childBAnn_disj_v5cStage1ExtObstacle_of_stage1_local
    {A : Set M} (k : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hStage : Disjoint A (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening))
    (hLocal : Disjoint A (cdx25B_allLocalAndCollar S1 k)) :
    Disjoint A (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
  have hColl := cdx25B_clear_all_collars_of_stage1 (S1 := S1) k hStage hLocal
  refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
  · exact disjoint_iUnion_right.mpr fun m =>
      hStage.mono_right (Set.subset_iUnion (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) m.1)
  · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => ?_
    cases hk : S1.kind l j with
    | parallelTorus => exact Set.disjoint_empty _
    | localFill =>
      have hnp : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      exact hLocal.mono_right ((Set.subset_iUnion (fun j' : {j' : Fin (S1.C l).g // ¬ S1.isParTorus l j'} =>
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j'.1‖ ≤ (S1.δ l).1 j'.1})) ⟨j, hnp⟩).trans
        ((Set.subset_iUnion (fun l' : Qv.Q.S.κ => ⋃ j' : {j' : Fin (S1.C l').g // ¬ S1.isParTorus l' j'},
          (S1.B.base l').F (S1.ρ l') '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l').u j'.1‖ ≤ (S1.δ l').1 j'.1})) l).trans subset_union_left))
  · exact Disjoint.union_right
      ((hColl.mono_right (Set.subset_iUnion (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l).collarMap) x.1)).mono_right
        (Set.image_subset_range _ _))
      (disjoint_iUnion_right.mpr fun m =>
        hColl.mono_right (Set.subset_iUnion (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar l).collarMap) m.1))

end ObstacleUpgrade

#print axioms childBAnn_pick_flipW_det_pos
#print axioms childBAnn_seam_forwardCone_of_T
#print axioms childBAnn_cone_segment_pert
#print axioms childBAnn_disj_v5cStage1ExtObstacle_of_stage1_local

end Poincare4DModern.Core
