import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_72_GuardedFig159Homotopy4D
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology Metric
open Poincare4DModern.DiffTop Poincare4DModern.Outer
namespace Poincare4DModern.Core
set_option maxHeartbeats 1600000 in
/-- The original paired filled Fig. 15.9 conclusion, from a path-local arc certificate. -/
theorem cdx24_exists_fig159_lower_diffeo_with_fill_of_arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    (φ_F : Euc 2 ≃ₜ Euc 2) {f_bot : Euc 2 → M} (hfbot_cont : Continuous f_bot)
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip)
    (hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_strip → |q 1| ≤ δ_strip →
      f_bot (φ_F q) = Φ_col (parabSheetF q))
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hArc : Cdx24Fig159Arc W p_q K_avoid U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0)
    (hSrcClean : ∀ u ∈ Metric.closedBall u_q r_u0, ∀ p ∈ parabLens2D,
      f_S u = W.wCore p → u = u_q) :
    ∃ (r_u r_f : ℝ) (Ψ_q : M ≃ₜ M) (H_q : C(unitInterval × M, M))
      (K_supp V_fill : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧ 0 < r_f ∧ r_f ≤ r_u / 2 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      (∀ y : M, H_q (0, y) = y) ∧
      (∀ y : M, H_q (1, y) = Ψ_q y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∉ K_supp → H_q (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∈ K_supp → H_q (t, y) ∈ K_supp) ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      K_supp ⊆ V_fill ∧ V_fill ⊆ U_nbhd ∧ Disjoint V_fill K_avoid ∧
      V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y ∈ V_fill, Ψ_q y ∈ V_fill) ∧
      (∀ y : M, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u0, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q r_f ∧ u_neg ∈ Metric.ball u_q r_f ∧ u_pos ≠ u_neg ∧
      (∀ u ∈ Metric.ball u_q r_f, f_S u ∈ V_fill) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill) ∧
      (∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
        ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
          Set.range D_fill ⊆ V_fill) ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧
      |q_pos 1| < δ_strip ∧ |q_neg 1| < δ_strip ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (f_S u_neg) = Φ_col (parabSheetF q_neg) ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  classical
  obtain ⟨S⟩ := cdx24_exists_fig159_filled_setup_of_arc W hρc0 hρc1 hΦ_inj hpq hpq_nodp hfS_sm
    hEq htr φ_F hfbot_cont hδs0 hfbot_eq hK_cl hU_open hArc hru0 hSrcClean
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) S.c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) S.c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let S_loc : Euc 2 → Euc4 := S.e_arc ∘ f_S
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D S.gt₀ S.gt₂
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D S.σ S.s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  let V_fill : Set M := E_raw '' Metric.thickening S.ρ_good K_seg
  have hfS_on_Ksupp : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ z ∈ Metric.closedBall (0 : Euc4) 36,
      f_S u = E_q z → z 0 = 0 ∧ z 2 = 1 ∧ u = S.u_inv (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
    intro u hu z hz hfeq
    have hz40 : z ∈ Metric.closedBall (0 : Euc4) 40 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hEm_inj : E_model z ∈ Metric.thickening S.ρ_inj K_seg :=
      Metric.thickening_mono S.hρgood_le_inj K_seg (S.hEmodel_maps z hz40)
    have hSloc_eq : S_loc u = E_model z := by
      change S.e_arc (f_S u) = E_model z; rw [hfeq]; exact S.hearc_apply (E_model z) hEm_inj
    have hv13_norm : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ≤ 40 * S.σ := by
      have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz40
      have hsq : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ S.σ ^ 2 * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 : (S.σ * z 1) ^ 2 + (S.σ * z 3) ^ 2 = S.σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
        rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg S.σ]
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      have hsq2 : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ (40 * S.σ) ^ 2 :=
        calc ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ S.σ ^ 2 * ‖z‖ ^ 2 := hsq
          _ ≤ S.σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg S.σ)
          _ = (40 * S.σ) ^ 2 := by ring
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]), S.hσ_pos, hsq2]
    have hv13_ball : WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] ∈ Metric.ball (0 : Euc 2) S.r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv13_norm, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
    have hπu_eq : π₁₃ u = WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] := by
      ext i; fin_cases i <;> simp [π₁₃, hSloc_eq, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
    have hu_eq : u = S.u_inv (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
      have hπ_eq' : WithLp.toLp 2 ![S.e_arc (f_S u) 1, S.e_arc (f_S u) 3] = WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] := hπu_eq
      rw [← hπ_eq']; exact (S.huinv_left u hu (hπ_eq' ▸ hv13_ball)).symm
    have h2_eq : 1 + S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) =
        fig15_9Stretch S.s_len (z 2) + fig15_9CutZ2 (fig15_9Stretch S.s_len (z 2)) *
          S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
      have h := congrArg (fun w : Euc4 => w 2) hSloc_eq
      have hL : S_loc u 2 = 1 + S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
        rw [hu_eq, S.hgt₂_eq _ (hv13_norm.trans S.h40σ_str)]; change _ = 1 + (S_loc _ 2 - 1); ring
      simpa [hL, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
    have hstr_one : fig15_9Stretch S.s_len (z 2) = 1 := by
      have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3])) := by
        refine strictMono_of_deriv_pos fun t => ?_
        have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]))
            (1 + deriv fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3])) t :=
          (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
        rw [hd.deriv]; linarith only [(abs_le.mp (S.hderiv_small t (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]))).1]
      apply hmono.injective; dsimp only
      rw [fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]; exact h2_eq.symm
    have hz2_eq : z 2 = 1 := (fig15_9Stretch_strictMono S.hslen_pos).injective (hstr_one.trans (fig15_9Stretch_one S.hslen_pos).symm)
    have hz0_eq : z 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hSloc_eq
      have hL : S_loc u 0 = S.gt₀ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
        rw [hu_eq, S.hgt₀_eq _ (hv13_norm.trans S.h40σ_str)]; rfl
      simp only [hL, E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2_eq, fig15_9Stretch_one S.hslen_pos,
        fig15_9CutZ2_one (t := 1) (by norm_num), one_mul] at h
      have : S.σ * z 0 = 0 := by linarith only [h]
      exact (mul_eq_zero.mp this).resolve_left S.hσ_pos.ne'
    exact ⟨hz0_eq, hz2_eq, hu_eq⟩
  have hdisj_W : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ p ∈ parabLens2D, S.Ψ_q (f_S u) ≠ W.wCore p := by
    intro u hu p hpL hWeq
    by_cases hfuK : f_S u ∈ K_supp
    · rcases hfuK with ⟨z, hz, hfeq⟩
      obtain ⟨hz0, hz2, _⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
      have hΨ_val : S.Ψ_q (f_S u) = E_q (S.Φ15 z) := by
        rw [← hfeq]; exact S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have hΦz_36 : S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
        by_contra hnot
        have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
      have hWp_in_K : W.wCore p ∈ K_supp := by rw [← hWeq, hΨ_val]; exact ⟨S.Φ15 z, hΦz_36, rfl⟩
      rcases S.hKsupp_no_Wfar (W.wCore p) hWp_in_K p hpL rfl with ⟨w, hw_th, hw_eq⟩
      have hw_Eraw : W.wCore p = E_raw w := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
          W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) S.c w)
        rw [hw_eq]
      have hEm_eq_w : E_model (S.Φ15 z) = w :=
        S.hρinj_inj (Metric.thickening_mono S.hρgood_le_inj K_seg
          (S.hEmodel_maps (S.Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
          (hΨ_val.symm.trans (hWeq.trans hw_Eraw))
      have hw1 : w 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hw3 : w 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hΦ1 : (S.Φ15 z) 1 = 0 := by
        have h := congrArg (fun x : Euc4 => x 1) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_one, hw1] at h
        exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
      have hΦ3 : (S.Φ15 z) 3 = 0 := by
        have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
        exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
      have hw2_nonneg : 0 ≤ w 2 := by
        have hinv := congrArg T_arc4Inv hw_eq
        dsimp only [T_arc4Inv, T_arc4] at hinv
        rw [fig15_9ArcMap4D_left_inv hL_pos S.c] at hinv
        have h2 := congrArg (fun x : Euc4 => x 2) hinv
        simp only [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        rw [h2]; exact div_nonneg (by linarith only [hpL.2.1]) hL_pos.le
      have hΦ2_nonneg : 0 ≤ (S.Φ15 z) 2 := by
        have h2 := congrArg (fun x : Euc4 => x 2) hEm_eq_w
        have hg2_0 : S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]) = 0 := by
          rw [hΦ1, hΦ3, mul_zero]; exact S.hgt₂_zero
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Matrix.head_cons] at h2
        rw [hg2_0, mul_zero, add_zero] at h2
        rw [← h2] at hw2_nonneg
        exact (fig15_9Stretch_nonneg_iff S.hslen_pos _).mp hw2_nonneg
      exact Set.disjoint_left.mp S.hΦ15_disj ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hΦ1, hΦ2_nonneg, hΦ3⟩
    · rw [(S.hΨq_out (f_S u) hfuK).1] at hWeq
      have hu_eq : u = u_q := S.hfu_hits_W_only_uq u hu p hpL hWeq
      subst hu_eq
      apply hfuK
      refine ⟨z_top, by rw [mem_closedBall_zero_iff]; norm_num [z_top, EuclideanSpace.norm_eq, Fin.sum_univ_four], ?_⟩
      rw [← hEq, ← S.hEraw_ztop]
      change E_raw (E_model z_top) = E_raw z_top
      congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        fig15_9Stretch_one S.hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), z_top, S.hgt₀_zero, S.hgt₂_zero]
  let u_pos : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])
  let u_neg : Euc 2 := S.u_inv (WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)])
  let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, -(S.σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  have hfS_u_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let z_s : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 1, 0]
      let u_s : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (sgn * fingerRoot)]
      u_s ∈ Metric.ball u_q S.r_f ∧
      z_s ∈ Metric.closedBall (0 : Euc4) 36 ∧
      f_S u_s = E_q z_s ∧
      S.Ψ_q (f_S u_s) = Φ_col (parabSheetF q_s) ∧
      S.Ψ_q (f_S u_s) ∈ K_supp := by
    intro sgn hsgn z_s u_s q_s
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hvs_norm : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * S.σ := by
      have hsq : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
      have hsq2 : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * S.σ) ^ 2 := by
        rw [hsq]
        exact sq_le_sq' (by nlinarith only [S.hσ_pos, fingerRoot_pos]) (by nlinarith only [S.hσ_pos, hfr_lt1])
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]), S.hσ_pos, hsq2]
    have hus_ball : u_s ∈ Metric.ball u_q S.r_f :=
      S.hrh_maps _ (mem_closedBall_zero_iff.mpr (hvs_norm.trans S.h40σ_rh))
    have hzs_36 : z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z_s‖ ^ 2 = 3 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg z_s, hsq]
    have hvs_rv : WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) S.r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hvs_norm, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
    have hEm_zs : E_model z_s = S_loc u_s := by
      have hgt0_s := S.hgt₀_eq _ (hvs_norm.trans S.h40σ_str)
      have hgt2_s := S.hgt₂_eq _ (hvs_norm.trans S.h40σ_str)
      have hright := S.huinv_right _ hvs_rv
      have h1_eq : S_loc u_s 1 = S.σ * (sgn * fingerRoot) := congrArg (fun w : Euc 2 => w 0) hright
      have h3_eq : S_loc u_s 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
      ext k; fin_cases k
      · change (E_model z_s) 0 = S_loc u_s 0
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one S.hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt0_s]; rfl
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h1_eq]
      · change (E_model z_s) 2 = S_loc u_s 2
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, fig15_9Stretch_one S.hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt2_s]; change 1 + (S_loc u_s 2 - 1) = S_loc u_s 2; ring
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h3_eq]
    have hfS_eq : f_S u_s = E_q z_s := by
      have hus_cl : u_s ∈ Metric.closedBall u_q S.r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [S.hrf_le, S.hru_pos]) hus_ball)
      calc f_S u_s = S.e_arc.symm (S_loc u_s) := (S.e_arc.left_inv (S.hfu_cl_src u_s hus_cl)).symm
        _ = S.e_arc.symm (E_model z_s) := by rw [hEm_zs]
        _ = E_raw (E_model z_s) := S.hearc_symm _ (Metric.thickening_mono S.hρgood_le_inj K_seg
            (S.hEmodel_maps z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)))
    have hΦzs : S.Φ15 z_s = WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0] := by
      rw [S.hΦ15_sheet (sgn * fingerRoot) 0]
      ext k; fin_cases k
      · rfl
      · rfl
      · have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have harg : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, harg,
          smoothTransition_half]; norm_num
      · rfl
    have hΦzs_36 : S.Φ15 z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [hΦzs, mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]), hsq]
    have hEq_Φzs : E_q (S.Φ15 z_s) = Φ_col (parabSheetF q_s) := by
      rw [hΦzs]
      have hT_eq : T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0])) = parabSheetF q_s := by
        ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, q_s]
      change W.Ψ_W (T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]))) = Φ_col (parabSheetF q_s)
      rw [hT_eq]
      have hqs0 : |q_s 0| ≤ 1 + W.r_top / 8 := by change |p_q 0 + S.c| ≤ 1 + W.r_top / 8; linarith only [S.hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| ≤ W.r_top / 8 := by
        change |S.σ * (sgn * fingerRoot)| ≤ W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos S.hσ_pos, hsgn_abs, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos, W.hrtop_pos]
      exact (S.hF_eq_Ψ q_s hqs0 hqs1).symm
    have hΨ_eq : S.Ψ_q (f_S u_s) = E_q (S.Φ15 z_s) := by
      rw [hfS_eq]; exact S.hΨq_on z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)
    exact ⟨hus_ball, hzs_36, hfS_eq, hΨ_eq.trans hEq_Φzs, hΨ_eq ▸ ⟨S.Φ15 z_s, hΦzs_36, rfl⟩⟩
  have hpos_d := hfS_u_sgn 1 (Or.inl rfl)
  have hneg_d := hfS_u_sgn (-1) (Or.inr rfl)
  have hu_pos_eq : S.u_inv (WithLp.toLp 2 ![S.σ * (1 * fingerRoot), (0 : ℝ)]) = u_pos := by simp [u_pos]
  have hu_neg_eq : S.u_inv (WithLp.toLp 2 ![S.σ * (-1 * fingerRoot), (0 : ℝ)]) = u_neg := by simp [u_neg]
  have hq_pos_eq : WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (1 * fingerRoot)] = q_pos := by simp [q_pos]
  have hq_neg_eq : WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (-1 * fingerRoot)] = q_neg := by simp [q_neg]
  rw [hu_pos_eq, hq_pos_eq] at hpos_d
  rw [hu_neg_eq, hq_neg_eq] at hneg_d
  have hv_in_rv : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) S.r_v := fun sgn hsgn => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
    have hsq2 : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * S.σ) ^ 2 := by
      rw [hsq]; exact sq_le_sq' (by nlinarith only [S.hσ_pos, fingerRoot_pos]) (by nlinarith only [S.hσ_pos, hfr_lt1])
    have hn : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * S.σ := by
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]), S.hσ_pos, hsq2]
    linarith only [hn, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
  have hvp_arg : WithLp.toLp 2 ![S.σ * (1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hvn_arg : WithLp.toLp 2 ![S.σ * (-1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hupos_ne : u_pos ≠ u_neg := fun hEq_u => by
    have h1 := congrArg π₁₃ hEq_u
    change WithLp.toLp 2 ![S.e_arc (f_S u_pos) 1, S.e_arc (f_S u_pos) 3] =
      WithLp.toLp 2 ![S.e_arc (f_S u_neg) 1, S.e_arc (f_S u_neg) 3] at h1
    rw [S.huinv_right _ (hvp_arg ▸ hv_in_rv 1 (Or.inl rfl)),
        S.huinv_right _ (hvn_arg ▸ hv_in_rv (-1) (Or.inr rfl))] at h1
    have h0 := congrArg (fun w : Euc 2 => w 0) h1
    change S.σ * fingerRoot = -(S.σ * fingerRoot) at h0
    linarith only [h0, mul_pos S.hσ_pos fingerRoot_pos]
  have hqpos_ne : q_pos ≠ q_neg := fun h => by
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change S.σ * fingerRoot = -(S.σ * fingerRoot) at h1
    linarith only [h1, mul_pos S.hσ_pos fingerRoot_pos]
  obtain ⟨e_Eq, heEq_max, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball S.hEq_sm S.hEq_inj S.hEq_bij
  have hcs_eq : orient.chartSign e_Eq (S.Ψ_q (f_S u_pos)) = orient.chartSign e_Eq (S.Ψ_q (f_S u_neg)) := by
    have hS_conn : IsPreconnected (E_q '' Metric.ball (0 : Euc4) 40) :=
      (convex_ball (0 : Euc4) 40).isPreconnected.image E_q S.hEq_sm.continuousOn
    have hsub_src : K_supp ⊆ E_q '' Metric.ball (0 : Euc4) 40 :=
      Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
    exact orient_chartSign_const_of_isPreconnected orient heEq_max hS_conn (by rw [heEq_src])
      (hsub_src hpos_d.2.2.2.2) (hsub_src hneg_d.2.2.2.2)
  have hsign_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let u_s : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (sgn * fingerRoot)]
      manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s =
        orient.chartSign e_Eq (S.Ψ_q (f_S u_s)) *
        (if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) *
        (if sgn = 1 then (1 : ℤ) else -1) := by
    intro sgn hsgn u_s q_s
    have hsd := hfS_u_sgn sgn hsgn
    have hu_in_src : S.Ψ_q (f_S u_s) ∈ e_Eq.source := by
      rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hsd.2.2.2.2
    have hF_sm_qs : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ parabSheetF) q_s := by
      have hqs0 : |q_s 0| < 1 + W.r_top / 8 := by change |p_q 0 + S.c| < 1 + W.r_top / 8; linarith only [S.hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| < W.r_top / 8 := by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        change |S.σ * (sgn * fingerRoot)| < W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos S.hσ_pos, hs1, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos, W.hrtop_pos]
      have hopenF : IsOpen {q : Euc 2 | |q 0| < 1 + W.r_top / 8 ∧ |q 1| < W.r_top / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hΨF_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W.Ψ_W ∘ parabSheetF) q_s :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (S.hF_in_thW q_s hqs0.le hqs1.le))).comp q_s parabSheetF_contDiff.contMDiff.contMDiffAt
      exact hΨF_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hopenF.mem_nhds ⟨hqs0, hqs1⟩)
        fun q hq => S.hF_eq_Ψ q hq.1.le hq.2.le)
    rw [manifoldTransverseSign4D_eq_of_chart orient (S.hΨq_sm.comp hfS_sm).contMDiffAt hF_sm_qs hsd.2.2.2.1 heEq_max hu_in_src]
    let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
    let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
    let T_L : Euc 2 → Euc 2 := fun p => S.u_inv (S.σ • p)
    let T_R : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![p_q 0 + S.c + S.σ * q 0, S.σ * q 1]
    have hTL_pS : T_L pS = u_s := by dsimp only [T_L, u_s, pS]; congr 1; ext i; fin_cases i <;> simp
    have hTR_pF : T_R pF = q_s := by ext i; fin_cases i <;> simp [T_R, pF, q_s]
    have hσpS_eq : S.σ • pS = WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] := by
      ext i; fin_cases i <;> simp [pS]
    have hσpS_ball : S.σ • pS ∈ Metric.ball (0 : Euc 2) S.r_v := hσpS_eq ▸ hv_in_rv sgn hsgn
    have hTL_diff : DifferentiableAt ℝ T_L pS :=
      ((S.huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).comp pS
        (differentiableAt_id.const_smul S.σ)
    have hdet_TL : LinearMap.det (fderiv ℝ T_L pS).toLinearMap =
        S.σ ^ 2 * LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap := by
      have hfd : fderiv ℝ T_L pS = (fderiv ℝ S.u_inv (S.σ • pS)).comp (S.σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have h1 := ((S.huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun p : Euc 2 => S.σ • p) (S.σ • ContinuousLinearMap.id ℝ (Euc 2)) pS :=
          (hasFDerivAt_id pS).const_smul S.σ
        exact (h1.comp pS h2).fderiv
      rw [hfd]
      change LinearMap.det ((fderiv ℝ S.u_inv (S.σ • pS)).toLinearMap.comp (S.σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap) = _
      rw [LinearMap.det_comp, hσpS_eq]
      have hdet_smul : LinearMap.det (S.σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = S.σ ^ 2 := by
        change LinearMap.det (S.σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = S.σ ^ 2
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
      rw [hdet_smul, mul_comm]
    have hdet_TL_ne : LinearMap.det (fderiv ℝ T_L pS).toLinearMap ≠ 0 := by
      rw [hdet_TL]; exact mul_ne_zero (pow_ne_zero 2 S.hσ_pos.ne') (S.hdet_ne _ (hσpS_eq ▸ hσpS_ball))
    have hdet_TL_pos_iff : (0 < LinearMap.det (fderiv ℝ T_L pS).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap) := by
      rw [hdet_TL, mul_pos_iff_of_pos_left (sq_pos_of_pos S.hσ_pos)]
    have hTR_cd : ContDiff ℝ ∞ T_R := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hdet_TR : LinearMap.det (fderiv ℝ T_R pF).toLinearMap = S.σ ^ 2 := by
      have hfd : fderiv ℝ T_R pF = S.σ • ContinuousLinearMap.id ℝ (Euc 2) := by
        have hEq_TR : T_R = fun q => WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] + S.σ • q := by
          funext q; ext k; fin_cases k <;> simp [T_R]
        rw [hEq_TR]
        have h1 : HasFDerivAt (fun q : Euc 2 => WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] + S.σ • q)
            (0 + S.σ • ContinuousLinearMap.id ℝ (Euc 2)) pF :=
          (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) pF).fun_add
            ((hasFDerivAt_id (𝕜 := ℝ) pF).const_smul S.σ)
        rw [h1.fderiv, zero_add]
      rw [hfd]; change LinearMap.det (S.σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = S.σ ^ 2
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
    have hdet_TR_pos : 0 < LinearMap.det (fderiv ℝ T_R pF).toLinearMap := by
      rw [hdet_TR]; exact sq_pos_of_pos S.hσ_pos
    have hL_diff : DifferentiableAt ℝ (e_Eq ∘ (S.Ψ_q ∘ f_S)) (T_L pS) := by
      rw [hTL_pS]
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hu_in_src)).comp u_s (S.hΨq_sm.comp hfS_sm).contMDiffAt)).differentiableAt (by simp)
    have hR_diff : DifferentiableAt ℝ (e_Eq ∘ (Φ_col ∘ parabSheetF)) (T_R pF) := by
      rw [hTR_pF]
      have hqs_src : (Φ_col ∘ parabSheetF) q_s ∈ e_Eq.source := by
        change Φ_col (parabSheetF q_s) ∈ e_Eq.source; rw [← hsd.2.2.2.1]; exact hu_in_src
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hqs_src)).comp q_s hF_sm_qs)).differentiableAt (by simp)
    let sheetS : Euc 2 → Euc4 := fun p =>
      WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
    let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
    have hL_ev : ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) =ᶠ[𝓝 pS] sheetS := by
      have hpS_lt2 : ‖pS‖ < 2 := by
        have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pS, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpS_lt2))] with p hp
      have hpn : ‖p‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hp
      have hσp_le : ‖S.σ • p‖ ≤ 40 * S.σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos S.hσ_pos]; nlinarith only [S.hσ_pos, hpn]
      have hσp_rv : S.σ • p ∈ Metric.ball (0 : Euc 2) S.r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [hσp_le, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
      have hzp_38 : WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1] ∈ Metric.closedBall (0 : Euc4) 38 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]), norm_nonneg p, hpn, hsq]
      have hEm_p : E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) = S_loc (T_L p) := by
        have hgt0_p := S.hgt₀_eq (S.σ • p) (hσp_le.trans S.h40σ_str)
        have hgt2_p := S.hgt₂_eq (S.σ • p) (hσp_le.trans S.h40σ_str)
        have hright := S.huinv_right (S.σ • p) hσp_rv
        have h1_eq : S_loc (T_L p) 1 = S.σ * p 0 := congrArg (fun w : Euc 2 => w 0) hright
        have h3_eq : S_loc (T_L p) 3 = S.σ * p 1 := congrArg (fun w : Euc 2 => w 1) hright
        have hv13_eq : WithLp.toLp 2 ![S.σ * p 0, S.σ * p 1] = S.σ • p := by ext i; fin_cases i <;> simp
        ext k; fin_cases k
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 0 = S_loc (T_L p) 0
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one S.hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt0_p]; rfl
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h1_eq]
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 2 = S_loc (T_L p) 2
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, fig15_9Stretch_one S.hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt2_p]; change 1 + (S_loc (T_L p) 2 - 1) = S_loc (T_L p) 2; ring
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h3_eq]
      have hTL_in_cl : T_L p ∈ Metric.closedBall u_q S.r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [S.hrf_le, S.hru_pos])
          (S.hrh_maps (S.σ • p) (mem_closedBall_zero_iff.mpr (hσp_le.trans S.h40σ_rh))))
      have hfS_p : f_S (T_L p) = E_q (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) := by
        calc f_S (T_L p) = S.e_arc.symm (S_loc (T_L p)) := (S.e_arc.left_inv (S.hfu_cl_src (T_L p) hTL_in_cl)).symm
          _ = S.e_arc.symm (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) := by rw [hEm_p]
          _ = E_raw (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) :=
              S.hearc_symm _ (Metric.thickening_mono S.hρgood_le_inj K_seg
                (S.hEmodel_maps _ (Metric.closedBall_subset_closedBall (by norm_num) hzp_38)))
      have hΦp_ball40 : sheetS p ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hst : |1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))| ≤ 1 := abs_le.mpr
          ⟨by linarith only [Real.smoothTransition.le_one (1 - (p 0 ^ 2 + p 1 ^ 2))],
           by linarith only [Real.smoothTransition.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))]⟩
        have hsq : ‖sheetS p‖ ^ 2 = ‖p‖ ^ 2 + (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetS, Real.norm_eq_abs, sq_abs]; ring
        have hst2 : (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))), hst]
        nlinarith only [norm_nonneg (sheetS p), norm_nonneg p, hpn, hsq, hst2]
      change e_Eq (S.Ψ_q (f_S (T_L p))) = sheetS p
      rw [hfS_p, S.hΨq_on _ hzp_38, S.hΦ15_sheet (p 0) (p 1)]
      exact heEq_apply (sheetS p) hΦp_ball40
    have hR_ev : ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) =ᶠ[𝓝 pF] sheetF := by
      have hpF_lt2 : ‖pF‖ < 2 := by
        have hsq : ‖pF‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pF, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pF, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpF_lt2))] with q hq
      have hqn : ‖q‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hq
      have hq0 : |q 0| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 0).trans_lt hqn
      have hq1 : |q 1| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 1).trans_lt hqn
      have hTR0 : |(T_R q) 0| ≤ 1 + W.r_top / 8 := by
        change |p_q 0 + S.c + S.σ * q 0| ≤ 1 + W.r_top / 8
        calc |p_q 0 + S.c + S.σ * q 0| ≤ |p_q 0 + S.c| + |S.σ * q 0| := abs_add_le _ _
          _ = |p_q 0 + S.c| + S.σ * |q 0| := by rw [abs_mul, abs_of_pos S.hσ_pos]
          _ ≤ |p_q 0 + S.c| + 2 * S.σ := by nlinarith only [S.hσ_pos, hq0]
          _ ≤ 1 + W.r_top / 8 := by linarith only [S.h40σ_s, S.hσ_pos, W.hrtop_pos]
      have hTR1 : |(T_R q) 1| ≤ W.r_top / 8 := by
        change |S.σ * q 1| ≤ W.r_top / 8
        rw [abs_mul, abs_of_pos S.hσ_pos]; nlinarith only [S.h40σ_rtop, hq1, S.hσ_pos, W.hrtop_pos]
      have hEq_q : Φ_col (parabSheetF (T_R q)) = E_q (sheetF q) := by
        rw [S.hF_eq_Ψ (T_R q) hTR0 hTR1]
        change W.Ψ_W (parabSheetF (T_R q)) = W.Ψ_W (T_arc4 (E_model (sheetF q)))
        congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, T_R, sheetF]
      have hshF_40 : sheetF q ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖sheetF q‖ ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetF, Real.norm_eq_abs, sq_abs]
        nlinarith only [norm_nonneg (sheetF q), norm_nonneg q, hqn, hsq]
      change e_Eq (Φ_col (parabSheetF (T_R q))) = sheetF q
      rw [hEq_q]; exact heEq_apply (sheetF q) hshF_40
    have hts_sheet : transverseSign (show 2 + 2 = 4 by norm_num)
        ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
        if sgn = 1 then (1 : ℤ) else -1 := by
      have hcongr : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
      have hEq_ts : transverseSign (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseSign (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        unfold transverseSign; rw [hcongr]
      rw [hEq_ts]; exact transverseSign_fig15_9_sheets sgn hsgn
    have h1 := transverseSign_comp_left_eq (f₁ := e_Eq ∘ (S.Ψ_q ∘ f_S))
      (f₂ := (e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) (T := T_L) (x₁ := pS) (x₂ := pF) hL_diff hTL_diff hdet_TL_ne
    have h2 := transverseSign_comp_right_eq (f₁ := e_Eq ∘ (S.Ψ_q ∘ f_S))
      (f₂ := e_Eq ∘ (Φ_col ∘ parabSheetF)) (T := T_R) (x₁ := T_L pS) (x₂ := pF) hR_diff
      (hTR_cd.differentiable (by simp) pF) hdet_TR_pos.ne'
    rw [h1, h2, if_pos hdet_TR_pos, one_mul, hTL_pS, hTR_pF] at hts_sheet
    simp only [hdet_TL_pos_iff] at hts_sheet
    set eps : ℤ := if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then 1 else -1
    have heps_sq : eps * eps = 1 := by dsimp [eps]; split_ifs <;> norm_num
    have hts_solve : transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s =
        eps * (if sgn = 1 then (1 : ℤ) else -1) := by
      calc _ = (eps * eps) * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s := by rw [heps_sq, one_mul]
        _ = eps * (eps * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s) := by ring
        _ = eps * (if sgn = 1 then (1 : ℤ) else -1) := by rw [hts_sheet]
    rw [hts_solve]; dsimp only [eps, u_s, Function.comp_apply]; ring
  have hsign_pos := hsign_sgn 1 (Or.inl rfl)
  have hsign_neg := hsign_sgn (-1) (Or.inr rfl)
  dsimp only at hsign_pos hsign_neg
  rw [hu_pos_eq, hq_pos_eq, hvp_arg, if_pos rfl] at hsign_pos
  rw [hu_neg_eq, hq_neg_eq, hvn_arg] at hsign_neg
  have hdet_same : (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)])).toLinearMap) :=
    S.hdet_const _ (hvp_arg ▸ hv_in_rv 1 (Or.inl rfl)) _ (hvn_arg ▸ hv_in_rv (-1) (Or.inr rfl))
  have hsign_pos_ne : manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 := by
    rw [hsign_pos]
    have hcs_ne : orient.chartSign e_Eq (S.Ψ_q (f_S u_pos)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one e_Eq heEq_max _
        (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hpos_d.2.2.2.2) with h | h <;> simp [h]
    have he_ne : (if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hcs_ne he_ne) one_ne_zero
  have hsign_opp : manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
      -manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg := by
    rw [hsign_pos, hsign_neg, ← hcs_eq]
    simp only [← hdet_same]
    rw [if_neg (by norm_num : ¬ ((-1 : ℝ) = 1))]; ring
  have huniq_F : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      S.Ψ_q (f_S u) = Φ_col (parabSheetF q) → S.Ψ_q (f_S u) ∈ K_supp →
      (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg) := by
    intro u hu q hq0 hq1 hFeq hInK
    have hfu_in_K : f_S u ∈ K_supp := by
      by_contra hnot; rw [(S.hΨq_out (f_S u) hnot).1] at hInK; exact hnot hInK
    rcases hfu_in_K with ⟨z, hz, hfeq⟩
    obtain ⟨hz0, hz2, hu_eq⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    have hΨ_val : S.Ψ_q (f_S u) = E_q (S.Φ15 z) := by
      rw [← hfeq]; exact S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have hΦz_36 : S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
      by_contra hnot
      have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
    rcases S.hKsupp_no_Ffar _ (hFeq ▸ hInK) q hq0 hq1 rfl with ⟨w, hw_th, hw_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw w := by
      rw [S.hF_eq_Ψ q hq0 hq1]
      change W.Ψ_W (parabSheetF q) = W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) S.c w)
      rw [hw_eq]
    have hEm_eq_w : E_model (S.Φ15 z) = w :=
      S.hρinj_inj (Metric.thickening_mono S.hρgood_le_inj K_seg
        (S.hEmodel_maps (S.Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
        (hΨ_val.symm.trans (hFeq.trans hF_Eraw))
    have hw_inv : w = T_arc4Inv (parabSheetF q) := by
      have := congrArg T_arc4Inv hw_eq; dsimp only [T_arc4Inv, T_arc4] at this
      rw [fig15_9ArcMap4D_left_inv hL_pos S.c] at this; exact this
    have hw2 : w 2 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF]
    have hw3 : w 3 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabSheetF]
    have hΦ3 : (S.Φ15 z) 3 = 0 := by
      have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
      exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
    have hΦ2 : (S.Φ15 z) 2 = 0 := by
      have h := congrArg (fun x : Euc4 => x 2) hEm_eq_w
      have hstr0 : fig15_9Stretch S.s_len ((S.Φ15 z) 2) = 0 := by
        have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t *
            S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3])) := by
          refine strictMono_of_deriv_pos fun t => ?_
          have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ *
              S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]))
              (1 + deriv fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3])) t :=
            (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
          rw [hd.deriv]; linarith only [(abs_le.mp (S.hderiv_small t (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]))).1]
        apply hmono.injective; dsimp only
        rw [fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero, ← hw2]
        simpa [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
      exact (fig15_9Stretch_strictMono S.hslen_pos).injective (hstr0.trans (fig15_9Stretch_zero S.hslen_pos).symm)
    have hΦz_mem : S.Φ15 z ∈ ({WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0],
        WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} : Set Euc4) := by
      rw [← S.hΦ15_inter]; exact ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, ⟨hΦ2, hΦ3⟩⟩
    have hz_coord1 : z 1 = (S.Φ15 z) 1 ∧ z 3 = (S.Φ15 z) 3 := by
      have h := S.hΦ15_sheet (z 1) (z 3)
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, h]; simp
    have hq_from_Φ : q = WithLp.toLp 2 ![p_q 0 + S.c + S.σ * (S.Φ15 z) 0, S.σ * (S.Φ15 z) 1] := by
      have h0 := congrArg (fun x : Euc4 => x 0) hEm_eq_w
      have h1 := congrArg (fun x : Euc4 => x 1) hEm_eq_w
      rw [hw_inv] at h0 h1
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        hΦ2, fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero,
        T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, sub_self, zero_div, sub_zero, mul_one] at h0 h1
      ext k; fin_cases k
      · change q 0 = p_q 0 + S.c + S.σ * (S.Φ15 z) 0; linarith only [h0]
      · change q 1 = S.σ * (S.Φ15 z) 1; linarith only [h1]
    rcases hΦz_mem with hpos_eq | hneg_eq
    · left
      have hz1 : z 1 = fingerRoot := by rw [hz_coord1.1, hpos_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hpos_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero], by rw [hq_from_Φ, hpos_eq]; ext k; fin_cases k <;> simp [q_pos]⟩
    · right
      have hz1 : z 1 = -fingerRoot := by rw [hz_coord1.1, hneg_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hneg_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero, mul_neg], by rw [hq_from_Φ, hneg_eq]; ext k; fin_cases k <;> simp [q_neg]⟩
  obtain ⟨H_q,hHq_0,hHq_1,hH_out,hHq_K,hKsupp_Vfill,hVfill_U,hVfill_avoid,hVfill_W,hΨq_Vfill,
    hfbot_seg_Vfill,hCone_fill⟩ := cdx24_fig159_homotopy_fills_of_setup S
  have hqp1_rtop : |q_pos 1| < W.r_top / 16 := by
    change |S.σ * fingerRoot| < W.r_top / 16
    rw [abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos]
  have hqn1_rtop : |q_neg 1| < W.r_top / 16 := by
    change |-(S.σ * fingerRoot)| < W.r_top / 16
    rw [abs_neg, abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos]
  have hqp1_strip : |q_pos 1| < δ_strip := by
    change |S.σ * fingerRoot| < δ_strip
    rw [abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_strip, hfr_lt1, S.hσ_pos]
  have hqn1_strip : |q_neg 1| < δ_strip := by
    change |-(S.σ * fingerRoot)| < δ_strip
    rw [abs_neg, abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_strip, hfr_lt1, S.hσ_pos]
  exact ⟨S.r_u, S.r_f, S.Ψ_q, H_q, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    S.hru_pos, S.hru_le, S.hrf_pos, S.hrf_le, S.hΨq_sm, S.hΨq_symm_sm,
    hHq_0, hHq_1, hH_out, hHq_K,
    S.hKsupp_cpt, S.hKsupp_U, S.hKsupp_disj_avoid, S.hKsupp_sub_W,
    hKsupp_Vfill, hVfill_U, hVfill_avoid, hVfill_W, hΨq_Vfill,
    S.hΨq_out, S.hKsupp_clean_source, hdisj_W,
    hpos_d.1, hneg_d.1, hupos_ne, S.hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
    S.hsc_lt1, S.hsc_lt1, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqpos_ne,
    hpos_d.2.2.2.1, hneg_d.2.2.2.1, hpos_d.2.2.2.2, hneg_d.2.2.2.2,
    hsign_pos_ne, hsign_opp, huniq_F⟩
#print axioms cdx24_exists_fig159_lower_diffeo_with_fill_of_arc
end Poincare4DModern.Core
