import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_71_GuardedArcCertificate4D
import Batteries.Tactic.OpenPrivate
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology Metric
open Poincare4DModern.DiffTop Poincare4DModern.Outer
namespace Poincare4DModern.Core
open private s24c_star_cone_fill_in_thickening from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_05A2_FilledFig159Diffeo4D
set_option maxHeartbeats 1600000 in
/-- The homotopy and both filling halves are derived from the selected setup;
no further global Whitney-lens clearance is needed. -/
theorem cdx24_fig159_homotopy_fills_of_setup
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    {W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col}
    {p_q : Euc 2} {f_S : Euc 2 → M} {u_q : Euc 2} {φ_F : Euc 2 ≃ₜ Euc 2} {f_bot : Euc 2 → M}
    {δ_strip : ℝ} {K_avoid U_nbhd : Set M} {r_u0 : ℝ}
    (S : S24CFig159FilledModelSetup W p_q f_S u_q φ_F f_bot δ_strip K_avoid U_nbhd r_u0) :
    let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
    let T_arc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) S.c
    let E_raw := W.Ψ_W ∘ T_arc4
    let E_q := E_raw ∘ (fig15_9Straighten4D S.gt₀ S.gt₂ ∘ fig15_9Scale4D S.σ S.s_len)
    let K_supp := E_q '' Metric.closedBall (0 : Euc4) 36
    let V_fill := E_raw '' Metric.thickening S.ρ_good K_seg
    let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * fingerRoot]
    let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, -(S.σ * fingerRoot)]
    ∃ H_q : C(unitInterval × M, M),
      (∀ y : M, H_q (0, y) = y) ∧
      (∀ y : M, H_q (1, y) = S.Ψ_q y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∉ K_supp → H_q (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∈ K_supp → H_q (t, y) ∈ K_supp) ∧
      K_supp ⊆ V_fill ∧ V_fill ⊆ U_nbhd ∧ Disjoint V_fill K_avoid ∧
      V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y ∈ V_fill, S.Ψ_q y ∈ V_fill) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill) ∧
      (∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
        ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧ Set.range D_fill ⊆ V_fill) := by
  dsimp only
  classical
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) S.c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D S.gt₀ S.gt₂
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D S.σ S.s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  let V_fill : Set M := E_raw '' Metric.thickening S.ρ_good K_seg
  -- Step 7: Characterize `f_S u ∈ K_supp` for `u ∈ closedBall u_q S.r_u`
  let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, -(S.σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  obtain ⟨e_Eq, _, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball S.hEq_sm S.hEq_inj S.hEq_bij
  have hΦ_36_closed : ∀ z ∈ Metric.closedBall (0 : Euc4) 36, S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
    intro z hz; by_contra hnot
    have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
  have hlin_ball40 : ∀ (t : unitInterval) (z : Euc4), z ∈ Metric.ball (0 : Euc4) 40 →
      (1 - (t : ℝ)) • z + (t : ℝ) • S.Φ15 z ∈ Metric.ball (0 : Euc4) 40 := by
    intro t z hz
    by_cases hz36 : z ∈ Metric.closedBall (0 : Euc4) 36
    · have hcomb : (1 - (t : ℝ)) • z + (t : ℝ) • S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 :=
        convex_closedBall (0 : Euc4) 36 hz36 (hΦ_36_closed z hz36) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      exact Metric.closedBall_subset_ball (by norm_num) hcomb
    · rw [(S.hΦ15_supp z hz36).1, ← add_smul, sub_add_cancel, one_smul]; exact hz
  let H_fun : unitInterval × M → M := fun p =>
    if p.2 ∈ e_Eq.source then E_q ((1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2)) else p.2
  have hH_out : ∀ t : unitInterval, ∀ y : M, y ∉ K_supp → H_fun (t, y) = y := by
    intro t y hy
    dsimp only [H_fun]
    split_ifs with hsrc
    · have hz_ball : e_Eq y ∈ Metric.ball (0 : Euc4) 40 := by rw [← heEq_tgt]; exact e_Eq.map_source hsrc
      have hEq_inv : E_q (e_Eq y) = y := (heEq_symm (e_Eq y) hz_ball).symm.trans (e_Eq.left_inv hsrc)
      have hz_n36 : e_Eq y ∉ Metric.closedBall (0 : Euc4) 36 := fun h36 =>
        hy ⟨e_Eq y, h36, hEq_inv⟩
      rw [(S.hΦ15_supp (e_Eq y) hz_n36).1, ← add_smul, sub_add_cancel, one_smul, hEq_inv]
    · rfl
  have hH_cont : Continuous H_fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hsrc : y ∈ e_Eq.source
    · have hU_open : IsOpen (Set.univ ×ˢ e_Eq.source : Set (unitInterval × M)) :=
        isOpen_univ.prod e_Eq.open_source
      have hU_mem : (t, y) ∈ (Set.univ ×ˢ e_Eq.source : Set (unitInterval × M)) := ⟨trivial, hsrc⟩
      have hEv : H_fun =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × M => E_q ((1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2))) := by
        filter_upwards [hU_open.mem_nhds hU_mem] with p hp; simp [H_fun, hp.2]
      refine (ContinuousOn.continuousAt ?_ (hU_open.mem_nhds hU_mem)).congr hEv.symm
      have he_cont : ContinuousOn (fun p : unitInterval × M => e_Eq p.2) (Set.univ ×ˢ e_Eq.source) :=
        e_Eq.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have hcomb_cont : ContinuousOn
          (fun p : unitInterval × M => (1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2))
          (Set.univ ×ˢ e_Eq.source) :=
        ((continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn).smul he_cont).add
          ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
            (S.hΦ15_cd.continuous.comp_continuousOn he_cont))
      exact S.hEq_sm.continuousOn.comp hcomb_cont fun p hp =>
        hlin_ball40 p.1 (e_Eq p.2) (by rw [← heEq_tgt]; exact e_Eq.map_source hp.2)
    · have hy_nK : y ∉ K_supp := fun hK =>
        hsrc (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hK)
      have hU_open : IsOpen (Set.univ ×ˢ K_suppᶜ : Set (unitInterval × M)) :=
        isOpen_univ.prod S.hKsupp_cpt.isClosed.isOpen_compl
      have hEv : H_fun =ᶠ[𝓝 (t, y)] Prod.snd := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hy_nK⟩] with p hp
        exact hH_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr hEv.symm
  let H_q : C(unitInterval × M, M) := ⟨H_fun, hH_cont⟩
  have hHq_0 : ∀ y : M, H_q (0, y) = y := fun y => by
    change H_fun (0, y) = y; dsimp only [H_fun]
    split_ifs with hsrc
    · have hz_ball : e_Eq y ∈ Metric.ball (0 : Euc4) 40 := by rw [← heEq_tgt]; exact e_Eq.map_source hsrc
      have hEq_inv : E_q (e_Eq y) = y := (heEq_symm (e_Eq y) hz_ball).symm.trans (e_Eq.left_inv hsrc)
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hEq_inv
    · rfl
  have hHq_1 : ∀ y : M, H_q (1, y) = S.Ψ_q y := fun y => by
    change H_fun (1, y) = S.Ψ_q y
    by_cases hyK : y ∈ K_supp
    · rcases hyK with ⟨z, hz, rfl⟩
      have hz40 : z ∈ Metric.ball (0 : Euc4) 40 := Metric.closedBall_subset_ball (by norm_num) hz
      have hsrc : E_q z ∈ e_Eq.source := by rw [heEq_src]; exact ⟨z, hz40, rfl⟩
      have h1 : (1 - ((1 : unitInterval) : ℝ)) • z + ((1 : unitInterval) : ℝ) • S.Φ15 z = S.Φ15 z := by simp
      rw [S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)]
      dsimp only [H_fun]; rw [ite_eq_left hsrc, heEq_apply z hz40, h1]
    · rw [hH_out 1 y hyK, (S.hΨq_out y hyK).1]
  have hHq_K : ∀ t : unitInterval, ∀ y : M, y ∈ K_supp → H_q (t, y) ∈ K_supp := by
    rintro t _ ⟨z, hz, rfl⟩
    have hz40 : z ∈ Metric.ball (0 : Euc4) 40 := Metric.closedBall_subset_ball (by norm_num) hz
    have hsrc : E_q z ∈ e_Eq.source := by rw [heEq_src]; exact ⟨z, hz40, rfl⟩
    change H_fun (t, E_q z) ∈ K_supp
    dsimp only [H_fun]; rw [ite_eq_left hsrc, heEq_apply z hz40]
    exact ⟨_, convex_closedBall (0 : Euc4) 36 hz (hΦ_36_closed z hz) (sub_nonneg.mpr t.2.2) t.2.1 (by ring), rfl⟩
  -- Step 13: `V_fill` properties + star-convex cone filler!
  have hKsupp_Vfill : K_supp ⊆ V_fill := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨E_model z, S.hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz), rfl⟩
  have hVfill_U : V_fill ⊆ U_nbhd := by rintro _ ⟨w, hw, rfl⟩; exact (S.hVfill_good w hw).2.1
  have hVfill_avoid : Disjoint V_fill K_avoid := Set.disjoint_left.mpr fun _ ⟨w, hw, hwEq⟩ hK => by
    subst hwEq; exact (S.hVfill_good w hw).2.2 hK
  have hVfill_W : V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨T_arc4 w, (S.hVfill_good w hw).1, rfl⟩
  have hΨq_Vfill : ∀ y ∈ V_fill, S.Ψ_q y ∈ V_fill := fun y hy => by
    by_cases hyK : y ∈ K_supp
    · rcases hyK with ⟨z, hz, rfl⟩
      rw [S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)]
      exact hKsupp_Vfill ⟨S.Φ15 z, hΦ_36_closed z hz, rfl⟩
    · rw [(S.hΨq_out y hyK).1]; exact hy
  have hfbot_seg_Vfill : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill := fun t ht => by
    have hqp_ball : q_pos ∈ Metric.ball (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) S.δ_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_pos - WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] = WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot] := by
        ext i; fin_cases i <;> simp [q_pos]
      rw [hdiff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hn : ‖WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]‖ = S.σ * fingerRoot := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]), mul_pos S.hσ_pos fingerRoot_pos, hsq]
      rw [hn]; nlinarith only [S.h40σ_q, hfr_lt1, S.hσ_pos]
    have hqn_ball : q_neg ∈ Metric.ball (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) S.δ_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_neg - WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] = WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)] := by
        ext i; fin_cases i <;> simp [q_neg]
      rw [hdiff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hn : ‖WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]‖ = S.σ * fingerRoot := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]), mul_pos S.hσ_pos fingerRoot_pos, hsq]
      rw [hn]; nlinarith only [S.h40σ_q, hfr_lt1, S.hσ_pos]
    exact S.hfbot_Vfill _ (convex_ball _ S.δ_bot (S.hφF_bot q_pos hqp_ball)
      (S.hφF_bot q_neg hqn_ball) (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hCone_fill : ∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
      ∃ D_fill : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
        Set.range D_fill ⊆ V_fill := fun γ hγ =>
    s24c_star_cone_fill_in_thickening S.hρgood_pos S.hρgood_le_inj K_seg rfl
      (W.contMDiffOn_Ψ.continuousOn.comp (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) S.c).continuous.continuousOn
        fun z hz => (S.hVfill_good z hz).1)
      S.hearc_src S.hearc_apply γ hγ
  exact ⟨H_q,hHq_0,hHq_1,hH_out,hHq_K,hKsupp_Vfill,hVfill_U,hVfill_avoid,hVfill_W,hΨq_Vfill,hfbot_seg_Vfill,hCone_fill⟩
#print axioms cdx24_fig159_homotopy_fills_of_setup
end Poincare4DModern.Core
