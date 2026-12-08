import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_73_GuardedFig159Diffeo4D
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology Metric
open Poincare4DModern.DiffTop Poincare4DModern.Outer
namespace Poincare4DModern.Core
set_option maxHeartbeats 1600000 in
/-- Full original framed disc push-off and filled opposite pair, with guard
avoidance required only along a suitable guiding arc. -/
theorem cdx24_fig159_push_disc_with_fill_of_arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K_D} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (φ_F : Euc 2 ≃ₜ Euc 2) {f_bot : Euc 2 → M} (hfbot_cont : Continuous f_bot)
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip)
    (hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_strip → |q 1| ≤ δ_strip →
      f_bot (φ_F q) = Φ_col (parabSheetF q))
    (hKD_cl : IsClosed K_D)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {u_q : Euc 2} (huq_lt : ‖u_q‖ < 1)
    (hEq : W.wCore p_q = discCoreMap4D D u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D) p_q u_q)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hArc : Cdx24Fig159Arc W p_q (K_avoid ∪ K_D) U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) (hBall0 : Metric.closedBall u_q (2 * r_u0) ⊆ OpenD2)
    (hSrcClean : ∀ u ∈ Metric.closedBall u_q r_u0, ∀ p ∈ parabLens2D,
      discCoreMap4D D u = W.wCore p → u = u_q) :
    ∃ (r_u r_f : ℝ) (D' : CInfFramedDisc b) (H_disc : C(unitInterval × ClosedD2, M))
      (K_supp V_fill : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧ 0 < r_f ∧ r_f ≤ r_u / 2 ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      K_supp ⊆ V_fill ∧ V_fill ⊆ U_nbhd ∧ Disjoint V_fill K_avoid ∧
      V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ u : ClosedD2, D.core u ∈ V_fill → D'.core u ∈ V_fill) ∧
      (∀ u : ClosedD2, H_disc (0, u) = D.core u) ∧
      (∀ u : ClosedD2, H_disc (1, u) = D'.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → H_disc (t, u) = D.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, D.core u ∉ K_supp → H_disc (t, u) = D.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, H_disc (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc (t, u) ∈ K_supp)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u0, discCoreMap4D D u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u) ∧
      (∀ p : StandardHandle, p.1.1 ∉ Metric.ball u_q (2 * r_u) → D'.framing p = D.framing p) ∧
      (∀ u : ClosedD2, D'.core u = D.core u ∨ (D.core u ∈ K_supp ∧ D'.core u ∈ K_supp)) ∧
      (Set.range D'.framing ⊆ Set.range D.framing ∪ K_supp) ∧
      (D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∪ K_supp) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, discCoreMap4D D' u ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q r_f ∧ u_neg ∈ Metric.ball u_q r_f ∧ u_pos ≠ u_neg ∧
      (∀ u ∈ Metric.ball u_q r_f, discCoreMap4D D' u ∈ V_fill) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill) ∧
      (∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
        ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
          Set.range D_fill ⊆ V_fill) ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧
      |q_pos 1| < δ_strip ∧ |q_neg 1| < δ_strip ∧ q_pos ≠ q_neg ∧
      discCoreMap4D D' u_pos = Φ_col (parabSheetF q_pos) ∧
      discCoreMap4D D' u_neg = Φ_col (parabSheetF q_neg) ∧
      discCoreMap4D D' u_pos ∈ K_supp ∧ discCoreMap4D D' u_neg ∈ K_supp ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        discCoreMap4D D' u = Φ_col (parabSheetF q) → discCoreMap4D D' u ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) ∧
      (∀ u v : ClosedD2, u.1 ∈ Metric.closedBall u_q r_u → v.1 ∈ Metric.closedBall u_q r_u →
        D'.core u = D'.core v → D.core u = D.core v) := by
  classical
  have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨r_u, r_f, Ψ_q, H_q, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_le, hrf_pos, hrf_le, hΨ_sm, hΨ_symm_sm,
    hHq_0, hHq_1, hHq_out, hHq_K,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_all, hKsupp_W,
    hKsupp_Vfill, hVfill_U, hVfill_disj_all, hVfill_W, hΨq_Vfill,
    hΨ_out, hKsupp_half, hdisj_W,
    hup_rf, hun_rf, hup_ne, hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
    hqp0, hqn0, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqp_ne,
    hqp_eq, hqn_eq, hqp_K, hqn_K, hsgn_ne, hsgn_opp, huniq_F⟩ :=
    cdx24_exists_fig159_lower_diffeo_with_fill_of_arc W hρc0 hρc1 hΦ_inj orient hpq hpq_nodp hDcore_sm
      hEq htr φ_F hfbot_cont hδs0 hfbot_eq (hK_cl.union hKD_cl) hU_open hArc hru0 hSrcClean
  have hKsupp_disj_K : Disjoint K_supp K_avoid := Disjoint.mono_right Set.subset_union_left hKsupp_disj_all
  have hKsupp_disj_KD : Disjoint K_supp K_D := Disjoint.mono_right Set.subset_union_right hKsupp_disj_all
  have hVfill_disj_K : Disjoint V_fill K_avoid := Disjoint.mono_right Set.subset_union_left hVfill_disj_all
  have hBall_sub : Metric.closedBall u_q (2 * r_u) ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hBall0
  have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - u_q‖ → ‖u - u_q‖ ≤ r_u →
      D.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
    intro u h1 h2 hmem
    have hlt := Metric.mem_ball.mp (hKsupp_half u
      (Metric.closedBall_subset_closedBall hru_le (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))) hmem)
    rw [dist_eq_norm] at hlt; linarith
  obtain ⟨D', hD'_core, hD'_fram, hD'_rng, hD'_int, hD'_bij⟩ :=
    replaceDiscByGlobalDiffeoOnBall D hD_bij hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
      hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disj_KD hAnn_avoid
  have hcore_eq_disc : ∀ (E : CInfFramedDisc b) (x : ClosedD2), E.core x = discCoreMap4D E x.1 := fun E x => by
    change E.framing (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = E.extMap (euc2ProdToEuc4 (x.1, 0))
    exact (E.extMap_eq (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).symm
  have hD'_core_eq_in : ∀ u ∈ Metric.closedBall u_q r_u, discCoreMap4D D' u = Ψ_q (discCoreMap4D D u) := by
    intro u hu
    have hnorm : ‖u - u_q‖ ≤ r_u := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
    have hu_cl : u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hBall_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
    have h1 := hD'_core ⟨u, hu_cl⟩
    rw [hcore_eq_disc D', hcore_eq_disc D] at h1
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · simpa [hlt] using h1
    · have hu_not : discCoreMap4D D u ∉ K_supp := hAnn_avoid u (by linarith) hnorm
      have h1' : discCoreMap4D D' u = discCoreMap4D D u := by simpa [heq] using h1
      rw [h1', (hΨ_out _ hu_not).1]
  have hD'_core_out_half : ∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u := by
    intro u hu_out
    rw [hD'_core u]; split_ifs with hlt
    · have hge : r_u / 2 ≤ ‖u.1 - u_q‖ := by
        by_contra hnot; push Not at hnot
        exact hu_out (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [hcore_eq_disc D u]; exact (hΨ_out _ (hAnn_avoid u.1 hge hlt.le)).1
    · rfl
  -- Disc-level homotopy `H_disc : C(unitInterval × ClosedD2, M)`
  let H_disc_fun : unitInterval × ClosedD2 → M := fun p =>
    if p.2.1 ∈ Metric.ball u_q r_u then H_q (p.1, D.core p.2) else D.core p.2
  have hHdisc_out_half : ∀ (t : unitInterval) (u : ClosedD2),
      u.1 ∉ Metric.ball u_q (r_u / 2) → H_disc_fun (t, u) = D.core u := by
    intro t u hu
    dsimp only [H_disc_fun]
    split_ifs with hin
    · have hlt : ‖u.1 - u_q‖ < r_u := by simpa [dist_eq_norm] using Metric.mem_ball.mp hin
      have hge : r_u / 2 ≤ ‖u.1 - u_q‖ := by
        by_contra hnot; push Not at hnot
        exact hu (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      exact hHq_out t (D.core u) (by rw [hcore_eq_disc D u]; exact hAnn_avoid u.1 hge hlt.le)
    · rfl
  have hHdisc_cont : Continuous H_disc_fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, u⟩
    by_cases hin : u.1 ∈ Metric.ball u_q r_u
    · have hU_open : IsOpen (Set.univ ×ˢ {v : ClosedD2 | v.1 ∈ Metric.ball u_q r_u} :
          Set (unitInterval × ClosedD2)) :=
        isOpen_univ.prod (Metric.isOpen_ball.preimage continuous_subtype_val)
      have hEv : H_disc_fun =ᶠ[𝓝 (t, u)] (fun p : unitInterval × ClosedD2 => H_q (p.1, D.core p.2)) := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hin⟩] with p hp
        dsimp only [H_disc_fun]; exact ite_eq_left hp.2
      exact (H_q.continuous.comp (continuous_fst.prodMk (D.core.continuous.comp continuous_snd))).continuousAt.congr hEv.symm
    · have hout_cl : u.1 ∉ Metric.closedBall u_q (r_u / 2) := fun h =>
        hin (Metric.closedBall_subset_ball (by linarith only [hru_pos]) h)
      have hU_open : IsOpen (Set.univ ×ˢ {v : ClosedD2 | v.1 ∉ Metric.closedBall u_q (r_u / 2)} :
          Set (unitInterval × ClosedD2)) :=
        isOpen_univ.prod (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val)
      have hEv : H_disc_fun =ᶠ[𝓝 (t, u)] (fun p : unitInterval × ClosedD2 => D.core p.2) := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hout_cl⟩] with p hp
        exact hHdisc_out_half p.1 p.2 fun h => hp.2 (Metric.ball_subset_closedBall h)
      exact (D.core.continuous.comp continuous_snd).continuousAt.congr hEv.symm
  let H_disc : C(unitInterval × ClosedD2, M) := ⟨H_disc_fun, hHdisc_cont⟩
  have hHdisc_0 : ∀ u : ClosedD2, H_disc (0, u) = D.core u := fun u => by
    change H_disc_fun (0, u) = D.core u; dsimp only [H_disc_fun]; split_ifs <;> [exact hHq_0 _; rfl]
  have hHdisc_1 : ∀ u : ClosedD2, H_disc (1, u) = D'.core u := fun u => by
    change H_disc_fun (1, u) = D'.core u; dsimp only [H_disc_fun]
    rw [hD'_core u]
    by_cases h1 : u.1 ∈ Metric.ball u_q r_u
    · have h2 : ‖u.1 - u_q‖ < r_u := by simpa [dist_eq_norm] using Metric.mem_ball.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]; exact hHq_1 _
    · have h2 : ¬ ‖u.1 - u_q‖ < r_u := fun h => h1 (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [ite_eq_right h1, ite_eq_right h2]
  have hHdisc_out_K : ∀ (t : unitInterval) (u : ClosedD2), D.core u ∉ K_supp → H_disc (t, u) = D.core u :=
    fun t u hK => by
      change H_disc_fun (t, u) = D.core u; dsimp only [H_disc_fun]
      split_ifs <;> [exact hHq_out t _ hK; rfl]
  have hHdisc_cases : ∀ (t : unitInterval) (u : ClosedD2),
      H_disc (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc (t, u) ∈ K_supp) := fun t u => by
    by_cases hK : D.core u ∈ K_supp
    · change H_disc_fun (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc_fun (t, u) ∈ K_supp)
      dsimp only [H_disc_fun]; split_ifs
      · exact Or.inr ⟨hK, hHq_K t _ hK⟩
      · exact Or.inl rfl
    · exact Or.inl (hHdisc_out_K t u hK)
  have hD'_core_ev_half : ∀ u ∈ Metric.ball u_q (r_u / 2), discCoreMap4D D' =ᶠ[𝓝 u] Ψ_q ∘ discCoreMap4D D := by
    intro u hu
    have hu_in : u ∈ Metric.ball u_q r_u := Metric.ball_subset_ball (by linarith only [hru_pos]) hu
    filter_upwards [Metric.isOpen_ball.mem_nhds hu_in] with w hw
    exact hD'_core_eq_in w (Metric.ball_subset_closedBall hw)
  have hsgn_eq_D' : ∀ u ∈ Metric.ball u_q (r_u / 2), ∀ q : Euc 2,
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u q =
        manifoldTransverseSign4D orient (Ψ_q ∘ discCoreMap4D D) (Φ_col ∘ parabSheetF) u q := by
    intro u hu q
    have hval : discCoreMap4D D' u = (Ψ_q ∘ discCoreMap4D D) u :=
      hD'_core_eq_in u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
    have hfd_eq : fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ discCoreMap4D D') u =
        fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ (Ψ_q ∘ discCoreMap4D D)) u := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hD'_core_ev_half u hu] with w hw
      exact congrArg (chartAt Euc4 (Ψ_q (discCoreMap4D D u))) hw
    unfold manifoldTransverseSign4D; dsimp only; rw [hval]; congr 1
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ discCoreMap4D D')
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q =
        transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Ψ_q ∘ discCoreMap4D D))
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q := by
      ext v; simp [transverseDiffMap, hfd_eq]
    rw [htd]
  have hup_half : u_pos ∈ Metric.ball u_q (r_u / 2) := Metric.ball_subset_ball hrf_le hup_rf
  have hun_half : u_neg ∈ Metric.ball u_q (r_u / 2) := Metric.ball_subset_ball hrf_le hun_rf
  refine ⟨r_u, r_f, D', H_disc, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_le, hrf_pos, hrf_le,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_K, hKsupp_W,
    hKsupp_Vfill, hVfill_U, hVfill_disj_K, hVfill_W,
    ?_, hHdisc_0, hHdisc_1, hHdisc_out_half, hHdisc_out_K, hHdisc_cases,
    hKsupp_half, hD'_core_out_half, ?_, ?_, hD'_rng, hD'_int, hD'_bij,
    fun u hu p hpL => by rw [hD'_core_eq_in u hu]; exact hdisj_W u hu p hpL,
    hup_rf, hun_rf, hup_ne, ?_, hfbot_seg_Vfill, hCone_fill,
    hqp0, hqn0, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqp_ne,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_half))]; exact hqp_eq,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_half))]; exact hqn_eq,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_half))]; exact hqp_K,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_half))]; exact hqn_K,
    by rw [hsgn_eq_D' u_pos hup_half q_pos]; exact hsgn_ne,
    by rw [hsgn_eq_D' u_pos hup_half q_pos, hsgn_eq_D' u_neg hun_half q_neg]; exact hsgn_opp,
    fun u hu q hq0 hq1 hEq_q hIn_q => huniq_F u hu q hq0 hq1 (hD'_core_eq_in u hu ▸ hEq_q) (hD'_core_eq_in u hu ▸ hIn_q),
    fun u v hu hv hEq => by
      rw [hcore_eq_disc D' u, hcore_eq_disc D' v, hD'_core_eq_in u.1 hu, hD'_core_eq_in v.1 hv] at hEq
      rw [hcore_eq_disc D u, hcore_eq_disc D v]
      exact Ψ_q.injective hEq⟩
  · intro u huV
    rw [hD'_core u]; split_ifs
    · exact hΨq_Vfill _ huV
    · exact huV
  · intro p hp
    exact hD'_fram p (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
  · intro u
    rw [hD'_core u]; split_ifs
    · by_cases hK : D.core u ∈ K_supp
      · right; refine ⟨hK, ?_⟩
        by_contra hnot
        have h := (hΨ_out (Ψ_q (D.core u)) hnot).2
        rw [Ψ_q.symm_apply_apply] at h; exact hnot (h ▸ hK)
      · exact Or.inl (hΨ_out _ hK).1
    · exact Or.inl rfl
  · intro u hu
    rw [hD'_core_eq_in u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))]
    exact hΨq_Vfill _ (hfu_Vfill u hu)

#print axioms cdx24_fig159_push_disc_with_fill_of_arc
end Poincare4DModern.Core
