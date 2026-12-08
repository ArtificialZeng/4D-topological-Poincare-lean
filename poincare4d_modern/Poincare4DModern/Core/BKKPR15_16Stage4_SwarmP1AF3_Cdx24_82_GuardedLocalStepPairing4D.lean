import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_81_GuardedLocalStepPreparation4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical
open private sub24_e2p_wCore_on_lower_bdry sub24_e2p_wCore_on_upper_bdry
  sub24_e2p_pairCast sub24_e2p_pairCastSgn sub24_e2p_add_two_inv_old
  sub24_e2p_add_two_inv_p1 sub24_e2p_add_two_inv_p2
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1A_StepE2ParamStep4D

/-! Continues the native state proof: cap wrapping, signed pair creation and
old/new hit classification. This fragment is checked in the final theorem. -/
set_option hygiene false in
macro "cdx24_guarded_pairing1" : tactic => `(tactic| (
    have hKsupp_disj_bdy : Disjoint K_supp (Set.range (sub24_baseCapBdry Qv α₀).map) := by
      refine hKsupp_disj_avoid.mono_right ?_
      rintro y hy
      have hv0 : y ∈ v0Stage4Obs Qv := by
        refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨α₀.1, ?_⟩))
        rcases α₀ with ⟨k, isB⟩; cases isB
        · exact Or.inl hy
        · exact Or.inr hy
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hv0_sub_st1 hv0))))))
    obtain ⟨M_α₀', hMα₀'_dmap, hMα₀'_core, hMα₀'_col, hMα₀'_rng⟩ :=
      s24c_smoothCap_of_pushed_disc (St.M_cap α₀) D_raw hD'_bij hru_pos ha0 ha_lt
        (fun u hu => hBall2_a u (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
        hKsupp_disj_bdy hD'_out_fram hD'_rng hD'_int
    -- Define updated cap family `M_cap'` with transparent rewrite helpers.
    let M_cap' : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α) := fun α =>
      if h : α = α₀ then h ▸ M_α₀' else St.M_cap α
    have hM'_eq : M_cap' α₀ = M_α₀' := by dsimp only [M_cap']; rw [dite_eq_left rfl]
    have hM'_ne : ∀ {α}, α ≠ α₀ → M_cap' α = St.M_cap α := fun h => by dsimp only [M_cap']; rw [dite_eq_right h]
    have hM'_core_eq : ∀ u : ClosedD2, (M_cap' α₀).disc.core u = D_raw.core u := fun u => by
      rw [hM'_eq]; exact hMα₀'_core u
    have hM'_core_ne : ∀ {α} (h : α ≠ α₀) (u : ClosedD2), (M_cap' α).disc.core u = (St.M_cap α).disc.core u :=
      fun h u => by rw [hM'_ne h]
    have hM'_dmap_eq : ∀ u : Euc 2, discCoreMap4D (M_cap' α₀).disc u = discCoreMap4D D_raw u := fun u => by
      rw [hM'_eq]; exact hMα₀'_dmap u
    have hM'_dmap_ne : ∀ {α} (h : α ≠ α₀) (u : Euc 2),
        discCoreMap4D (M_cap' α).disc u = discCoreMap4D (St.M_cap α).disc u :=
      fun h u => by rw [hM'_ne h]
    have hM'_core_out : ∀ (α : Sub24BaseCapIdx Qv) (u : ClosedD2),
        (α ≠ α₀ ∨ u.1 ∉ Metric.ball v₀.1 (r_u / 2)) → (M_cap' α).disc.core u = (St.M_cap α).disc.core u := by
      intro α u h
      by_cases hα : α = α₀
      · subst hα; rw [hM'_core_eq]; exact hD'_out_half u (h.resolve_left (not_not.mpr rfl))
      · exact hM'_core_ne hα u
    have hM'_dmap_ev_old : ∀ (α : Sub24BaseCapIdx Qv) (u : ClosedD2),
        ‖(u : Euc 2)‖ < 1 / 2 → (α ≠ α₀ ∨ u.1 ∉ Metric.closedBall v₀.1 (r_u / 2)) →
        discCoreMap4D (M_cap' α).disc =ᶠ[𝓝 u.1] discCoreMap4D (St.M_cap α).disc := by
      intro α u hu_half hor
      by_cases hα : α = α₀
      · subst hα
        have hout := hor.resolve_left (not_not.mpr rfl)
        have hopen : IsOpen (OpenD2 ∩ (Metric.closedBall v₀.1 (r_u / 2))ᶜ) :=
          Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
        have hmem : u.1 ∈ OpenD2 ∩ (Metric.closedBall v₀.1 (r_u / 2))ᶜ :=
          ⟨mem_ball_zero_iff.mpr (hu_half.trans (by norm_num)), hout⟩
        filter_upwards [hopen.mem_nhds hmem] with w hw
        let wc : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw.1⟩
        rw [discCoreMap4D_eq_core _ wc, discCoreMap4D_eq_core _ wc, hM'_core_eq]
        exact hD'_out_half wc fun hb => hw.2 (Metric.ball_subset_closedBall hb)
      · exact Filter.EventuallyEq.of_eq (funext (hM'_dmap_ne hα))
    -- Step 4: Construct the new finger points `(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)` and filling disc `D_fg` in `V_fill`!
    set β₀ : Sub24BaseCapIdx Qv := B.baseIdx i₀
    have hup_ball2 : u_pos ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_rf)
    have hun_ball2 : u_neg ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_rf)
    have hup_half : ‖u_pos‖ < 1 / 2 := (hBall2_a u_pos hup_ball2).trans ha_lt
    have hun_half : ‖u_neg‖ < 1 / 2 := (hBall2_a u_neg hun_ball2).trans ha_lt
    let u_pos_c : ClosedD2 := ⟨u_pos, Metric.ball_subset_closedBall (hBall2_open hup_ball2)⟩
    let u_neg_c : ClosedD2 := ⟨u_neg, Metric.ball_subset_closedBall (hBall2_open hun_ball2)⟩
    have hwp_half : ‖B.φ_F i₀ q_pos‖ < 1 / 2 :=
      mem_ball_zero_iff.mp (B.hφF_ball i₀ ⟨q_pos, ⟨by linarith [B.hδs0 i₀], hqp1_s.le.trans (hδs_str i₀)⟩, rfl⟩)
    have hwn_half : ‖B.φ_F i₀ q_neg‖ < 1 / 2 :=
      mem_ball_zero_iff.mp (B.hφF_ball i₀ ⟨q_neg, ⟨by linarith [B.hδs0 i₀], hqn1_s.le.trans (hδs_str i₀)⟩, rfl⟩)
    let w_pos_c : ClosedD2 := ⟨B.φ_F i₀ q_pos, Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hwp_half.trans (by norm_num)))⟩
    let w_neg_c : ClosedD2 := ⟨B.φ_F i₀ q_neg, Metric.ball_subset_closedBall (mem_ball_zero_iff.mpr (hwn_half.trans (by norm_num)))⟩
    have hM'_keep_F : ∀ q : Euc 2, |q 0| ≤ 1 + δ_s i₀ → |q 1| ≤ δ_s i₀ →
        discCoreMap4D (M_cap' β₀).disc (B.φ_F i₀ q) = D.Φ' i₀ (parabSheetF q) := fun q hq0 hq1 => by
      have hq_ball : B.φ_F i₀ q ∈ OpenD2 := Metric.ball_subset_ball (by norm_num)
        (B.hφF_ball i₀ ⟨q, ⟨hq0.trans (by linarith [hδs_str i₀]), hq1.trans (hδs_str i₀)⟩, rfl⟩)
      let vc : ClosedD2 := ⟨B.φ_F i₀ q, Metric.ball_subset_closedBall hq_ball⟩
      rw [discCoreMap4D_eq_core _ vc]
      have hout : α₀ ≠ β₀ ∨ vc.1 ∉ Metric.ball v₀.1 (r_u / 2) := by
        by_cases hαb : α₀ = β₀
        · right; intro hb
          have h2 : vc.1 ∈ Metric.closedBall v₀.1 (2 * r_u0) :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb)
          have hPk : vc.1 ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q, ⟨hq0, hq1⟩, rfl⟩
          exact hBall2_notBad vc.1 h2 (Or.inl (Or.inl (Or.inr hPk)))
        · exact Or.inl hαb
      rw [hM'_core_out β₀ vc (hout.imp Ne.symm id), ← discCoreMap4D_eq_core _ vc]
      exact hfbot_eq q hq0 hq1
    have hpos_hit : (M_cap' α₀).disc.core u_pos_c = (M_cap' β₀).disc.core w_pos_c := by
      rw [← discCoreMap4D_eq_core (M_cap' α₀).disc u_pos_c, hM'_dmap_eq u_pos, hqp_eq]
      rw [← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le, discCoreMap4D_eq_core _ w_pos_c]
    have hneg_hit : (M_cap' α₀).disc.core u_neg_c = (M_cap' β₀).disc.core w_neg_c := by
      rw [← discCoreMap4D_eq_core (M_cap' α₀).disc u_neg_c, hM'_dmap_eq u_neg, hqn_eq]
      rw [← hM'_keep_F q_neg (by linarith [hδs_pos i₀]) hqn1_s.le, discCoreMap4D_eq_core _ w_neg_c]
    have hup_ne_c : u_pos_c ≠ u_neg_c := fun h => hup_ne (congrArg Subtype.val h)
    have hwp_ne_c : w_pos_c ≠ w_neg_c := fun h => hqp_ne ((B.φ_F i₀).injective (congrArg Subtype.val h))
    have hPair_ne_pos : (α₀, u_pos_c) ≠ (β₀, w_pos_c) := fun h => by
      have hαb : α₀ = β₀ := congrArg Prod.fst h
      have huv : u_pos = B.φ_F i₀ q_pos := congrArg (fun x => (x.2 : Euc 2)) h
      have hPk : u_pos ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q_pos, ⟨by linarith [hδs_pos i₀], hqp1_s.le⟩, huv.symm⟩
      exact hBall2_notBad u_pos hup_ball2 (Or.inl (Or.inl (Or.inr hPk)))
    have hPair_ne_neg : (α₀, u_neg_c) ≠ (β₀, w_neg_c) := fun h => by
      have hαb : α₀ = β₀ := congrArg Prod.fst h
      have huv : u_neg = B.φ_F i₀ q_neg := congrArg (fun x => (x.2 : Euc 2)) h
      have hPk : u_neg ∈ P_keep := Set.mem_iUnion.mpr ⟨⟨i₀, hαb.symm⟩, q_neg, ⟨by linarith [hδs_pos i₀], hqn1_s.le⟩, huv.symm⟩
      exact hBall2_notBad u_neg hun_ball2 (Or.inl (Or.inl (Or.inr hPk)))
    -- Fill the new finger loop in `V_fill` via `hCone_fill`!
    let γ_fg : C(BoundaryS1, M) :=
      whitneySegLoop (M_cap' α₀).disc.core (M_cap' β₀).disc.core u_pos_c u_neg_c w_pos_c w_neg_c hpos_hit hneg_hit
    have hγ_fg_Vfill : Set.range γ_fg ⊆ V_fill := by
      rintro _ ⟨z, rfl⟩
      have ht0 : 0 ≤ (1 - (z : Euc 2) 0) / 2 := by
        have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
        linarith
      have ht1 : (1 - (z : Euc 2) 0) / 2 ≤ 1 := by
        have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
        linarith
      set t := (1 - (z : Euc 2) 0) / 2
      change (if (0 : ℝ) ≤ (z : Euc 2) 1
          then (M_cap' α₀).disc.core (closedD2Seg u_pos_c u_neg_c t ht0 ht1)
          else (M_cap' β₀).disc.core (closedD2Seg w_pos_c w_neg_c t ht0 ht1)) ∈ V_fill
      split_ifs
      · rw [← discCoreMap4D_eq_core, hM'_dmap_eq]
        exact hfu_Vfill _ (convex_ball v₀.1 r_f hup_rf hun_rf (sub_nonneg.mpr ht1) ht0 (by ring))
      · have hbase : (St.M_cap β₀).disc.core (closedD2Seg w_pos_c w_neg_c t ht0 ht1) ∈ V_fill := by
          rw [← discCoreMap4D_eq_core]; exact hfbot_seg_Vfill t ⟨ht0, ht1⟩
        by_cases hαb : α₀ = β₀
        · rw [← hαb] at hbase ⊢; rw [hM'_core_eq]; exact hD'_Vfill _ hbase
        · rw [hM'_core_ne (Ne.symm hαb)]; exact hbase
    obtain ⟨D_fg, hDfg_bdry, hDfg_Vfill⟩ := hCone_fill γ_fg hγ_fg_Vfill
    let F_push_new : Set M := Set.range D_fg
    have hFnew_cpt : IsCompact F_push_new := isCompact_range D_fg.continuous
    -- Helper: horizontal reflection `(x, y) ↦ (-x, y)` swaps `(x₁, y₁) ↔ (x₂, y₂)` on `whitneySegLoop`.
    have hLoop_flip : ∀ {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
        {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂} (D_0 : C(ClosedD2, M)),
        (∀ z : BoundaryS1, D_0 (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) →
        ∃ D_1 : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_1 (boundaryS1ToD2 z) = whitneySegLoop f g x₂ x₁ y₂ y₁ h₂ h₁ z) ∧
          Set.range D_1 ⊆ Set.range D_0 := by
      intro f g x₁ x₂ y₁ y₂ h₁ h₂ D_0 hD0
      let reflX : ClosedD2 → ClosedD2 := fun w =>
        ⟨WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1]‖ ^ 2 = ‖(w : Euc 2)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          have hw := mem_closedBall_zero_iff.mp w.2
          nlinarith [norm_nonneg (WithLp.toLp 2 ![-(w : Euc 2) 0, (w : Euc 2) 1]), norm_nonneg (w : Euc 2)]⟩
      have hrefl_cont : Continuous reflX := Continuous.subtype_mk
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)) _
      refine ⟨D_0.comp ⟨reflX, hrefl_cont⟩, fun z => ?_, by rintro _ ⟨w, rfl⟩; exact ⟨reflX w, rfl⟩⟩
      let z' : BoundaryS1 := ⟨WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1]‖ ^ 2 = ‖(z : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        rw [mem_sphere_zero_iff_norm.mp z.2] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z : Euc 2) 0, (z : Euc 2) 1])]⟩
      change D_0 (boundaryS1ToD2 z') = _
      rw [hD0 z']
      have h0eq : (z' : Euc 2) 0 = -(z : Euc 2) 0 := rfl
      have h1eq : (z' : Euc 2) 1 = (z : Euc 2) 1 := rfl
      have ht_b : ∀ w : BoundaryS1, 0 ≤ (1 - (w : Euc 2) 0) / 2 ∧ (1 - (w : Euc 2) 0) / 2 ≤ 1 := fun w => by
        have h0 := abs_le.mp (by simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2] using PiLp.norm_apply_le (w : Euc 2) (0 : Fin 2))
        exact ⟨by linarith, by linarith⟩
      change (if (0 : ℝ) ≤ (z' : Euc 2) 1 then f (closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)
          else g (closedD2Seg y₁ y₂ ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2)) =
        (if (0 : ℝ) ≤ (z : Euc 2) 1 then f (closedD2Seg x₂ x₁ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2)
          else g (closedD2Seg y₂ y₁ ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2))
      have hseg_eq : ∀ a b : ClosedD2,
          closedD2Seg a b ((1 - (z' : Euc 2) 0) / 2) (ht_b z').1 (ht_b z').2 =
          closedD2Seg b a ((1 - (z : Euc 2) 0) / 2) (ht_b z).1 (ht_b z).2 := fun a b => by
        apply Subtype.ext; change (1 - (1 - (z' : Euc 2) 0) / 2) • (a : Euc 2) + ((1 - (z' : Euc 2) 0) / 2) • (b : Euc 2) =
          (1 - (1 - (z : Euc 2) 0) / 2) • (b : Euc 2) + ((1 - (z : Euc 2) 0) / 2) • (a : Euc 2)
        rw [h0eq]
        have hA : 1 - (1 - -(z : Euc 2) 0) / 2 = (1 - (z : Euc 2) 0) / 2 := by ring
        have hB : (1 - -(z : Euc 2) 0) / 2 = 1 - (1 - (z : Euc 2) 0) / 2 := by ring
        rw [hA, hB, add_comm]
      rw [h1eq, hseg_eq x₁ x₂, hseg_eq y₁ y₂]
    -- Step 5: Exact intersection classification, signs, pairings, fillings, and `Sub24E2PState (n + 1)`!
    let S_old : ∀ α β : Sub24BaseCapIdx Qv, Set (ClosedD2 × ClosedD2) := fun α β =>
      {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (St.M_cap α).disc.core p.1 = (St.M_cap β).disc.core p.2}
    let S_new : ∀ α β : Sub24BaseCapIdx Qv, Set (ClosedD2 × ClosedD2) := fun α β =>
      {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M_cap' α).disc.core p.1 = (M_cap' β).disc.core p.2}
    have hOld_out_ball2 : ∀ {α β : Sub24BaseCapIdx Qv} {u v : ClosedD2}, (u, v) ∈ S_old α β →
        (α = α₀ → u.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) ∧
        (β = α₀ → v.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) := by
      intro α β u v ⟨hne, hEq⟩
      refine ⟨fun hα hmem => ?_, fun hβ hmem => ?_⟩
      · subst hα; exact hBall2_notBad u.1 hmem (Or.inl (Or.inr ⟨u, rfl, β, v, hne, hEq⟩))
      · subst hβ; exact hBall2_notBad v.1 hmem (Or.inl (Or.inr ⟨v, rfl, α, u, Ne.symm hne, hEq.symm⟩))
    have hOld_sub_new : ∀ α β, S_old α β ⊆ S_new α β := fun α β ⟨u, v⟩ hp => by
      refine ⟨hp.1, ?_⟩
      have h1 : (M_cap' α).disc.core u = (St.M_cap α).disc.core u :=
        hM'_core_out α u (by
          by_cases hα : α = α₀
          · right; intro hb; exact (hOld_out_ball2 hp).1 hα (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
          · exact Or.inl hα)
      have h2 : (M_cap' β).disc.core v = (St.M_cap β).disc.core v :=
        hM'_core_out β v (by
          by_cases hβ : β = α₀
          · right; intro hb; exact (hOld_out_ball2 hp).2 hβ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
          · exact Or.inl hβ)
      rw [h1, h2]; exact hp.2
    have hMoved_hit_char : ∀ {β : Sub24BaseCapIdx Qv} {u v : ClosedD2},
        (α₀, u) ≠ (β, v) → (M_cap' α₀).disc.core u = (M_cap' β).disc.core v →
        (M_cap' α₀).disc.core u ≠ (St.M_cap α₀).disc.core u →
        β = β₀ ∧ ((u = u_pos_c ∧ v = w_pos_c) ∨ (u = u_neg_c ∧ v = w_neg_c)) := by
      intro β u v hne hEq hmov
      have hu_half : u.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
        by_contra hout; exact hmov (hM'_core_out α₀ u (Or.inr hout))
      have hu_ru : u.1 ∈ Metric.closedBall v₀.1 r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu_half)
      have hy_K : (M_cap' α₀).disc.core u ∈ K_supp := by
        rw [hM'_core_eq] at hmov ⊢
        exact ((hD'_cases u).resolve_left hmov).2
      have hv_unmov : (M_cap' β).disc.core v = (St.M_cap β).disc.core v := by
        by_contra hv_mov
        have hβα : β = α₀ := by
          by_contra hneβ; exact hv_mov (hM'_core_ne hneβ v)
        subst hβα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
          by_contra hout; exact hv_mov (hM'_core_out α₀ v (Or.inr hout))
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        rw [hM'_core_eq, hM'_core_eq] at hEq
        have hSt_eq := hD'_inj_ru u v hu_ru hv_ru hEq
        have hu_inj : u.1 ∈ Metric.ball v₀.1 r_inj :=
          hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hu_ru)
        have hv_inj : v.1 ∈ Metric.ball v₀.1 r_inj :=
          hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hv_ru)
        exact hne (by rw [hrinj hu_inj hv_inj hSt_eq])
      have hv_K : (St.M_cap β).disc.core v ∈ K_supp := by rw [← hv_unmov, ← hEq]; exact hy_K
      have hv_not_ball : β = α₀ → v.1 ∉ Metric.ball v₀.1 r_u0 := fun hβα hvb => by
        subst hβα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) :=
          hKsupp_half v.1 (Metric.ball_subset_closedBall hvb) (by rw [discCoreMap4D_eq_core]; exact hv_K)
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        have hD'_eq : D_raw.core u = D_raw.core v := by rw [← hM'_core_eq, ← hM'_core_eq]; exact hEq
        have hSt_eq := hD'_inj_ru u v hu_ru hv_ru hD'_eq
        have hu_inj : u.1 ∈ Metric.ball v₀.1 r_inj :=
          hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hu_ru)
        have hv_inj : v.1 ∈ Metric.ball v₀.1 r_inj :=
          hBall2_inj (Metric.closedBall_subset_closedBall (by linarith) hv_ru)
        exact hne (by rw [hrinj hu_inj hv_inj hSt_eq])
      have hβ_eq : β = β₀ := by
        by_contra hβb
        by_cases hβα : β = α₀
        · subst hβα
          have hv_S : v ∈ S_α₀_out := ⟨hv_not_ball rfl, fun h => absurd h hβb⟩
          exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inl (Or.inr ⟨v, hv_S, rfl⟩))
        · exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K
            (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα, hβb⟩, v, rfl⟩))))
      subst hβ_eq
      have hv_strip : v.1 ∈ OpenStripF := by
        by_contra hnot
        by_cases hαb : α₀ = β₀
        · have hv_S : v ∈ S_α₀_out := ⟨hv_not_ball hαb.symm, fun _ => hnot⟩
          rw [← hαb] at hv_K
          exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inl (Or.inr ⟨v, hv_S, rfl⟩))
        · have hBmem : (St.M_cap β₀).disc.core v ∈ K_bot_out := by
            dsimp only [K_bot_out]; rw [ite_eq_right hαb]; exact ⟨v, hnot, rfl⟩
          exact Set.disjoint_left.mp hKsupp_disj_avoid hv_K (Or.inr hBmem)
      rcases hv_strip with ⟨q, ⟨hq0, hq1⟩, hqv⟩
      have hEq_F : discCoreMap4D D_raw u.1 = D.Φ' i₀ (parabSheetF q) := by
        rw [discCoreMap4D_eq_core, ← hM'_core_eq, hEq, hv_unmov, ← discCoreMap4D_eq_core, ← hqv]
        exact hfbot_eq q hq0.le hq1.le
      have hIn_K : discCoreMap4D D_raw u.1 ∈ K_supp := by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hy_K
      have hq0_W : |q 0| ≤ 1 + W_nar.r_top / 8 := by change |q 0| ≤ 1 + 8 * δ_s i₀ / 8; linarith
      have hq1_W : |q 1| ≤ W_nar.r_top / 8 := by change |q 1| ≤ 8 * δ_s i₀ / 8; linarith
      refine ⟨rfl, ?_⟩
      rcases huniq_F u.1 hu_ru q hq0_W hq1_W hEq_F hIn_K with ⟨hu_e, hq_e⟩ | ⟨hu_e, hq_e⟩
      · left; exact ⟨Subtype.ext hu_e, Subtype.ext (by rw [← hqv, hq_e])⟩
      · right; exact ⟨Subtype.ext hu_e, Subtype.ext (by rw [← hqv, hq_e])⟩
    have hNew_hit_cases : ∀ {α β : Sub24BaseCapIdx Qv} {u v : ClosedD2}, (u, v) ∈ S_new α β →
        (u, v) ∈ S_old α β ∨
        (α = α₀ ∧ β = β₀ ∧ ((u = u_pos_c ∧ v = w_pos_c) ∨ (u = u_neg_c ∧ v = w_neg_c))) ∨
        (α = β₀ ∧ β = α₀ ∧ ((u = w_pos_c ∧ v = u_pos_c) ∨ (u = w_neg_c ∧ v = u_neg_c))) := by
      intro α β u v ⟨hne, hEq⟩
      by_cases hm1 : (M_cap' α).disc.core u ≠ (St.M_cap α).disc.core u
      · have hα : α = α₀ := by by_contra h; exact hm1 (hM'_core_ne h u)
        subst hα
        obtain ⟨hβ, hc⟩ := hMoved_hit_char hne hEq hm1
        exact Or.inr (Or.inl ⟨rfl, hβ, hc⟩)
      · push Not at hm1
        by_cases hm2 : (M_cap' β).disc.core v ≠ (St.M_cap β).disc.core v
        · have hβ : β = α₀ := by by_contra h; exact hm2 (hM'_core_ne h v)
          subst hβ
          obtain ⟨hα, hc⟩ := hMoved_hit_char (Ne.symm hne) hEq.symm hm2
          exact Or.inr (Or.inr ⟨hα, rfl, hc.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩)
        · push Not at hm2
          exact Or.inl ⟨hne, hm1.symm.trans (hEq.trans hm2)⟩
  ))

set_option hygiene false in
macro "cdx24_guarded_pairing2" : tactic => `(tactic| (
    -- Local sign & transversality congruence helpers:
    have hSign_ev : ∀ {f₁ f₂ g₁ g₂ : Euc 2 → M} {x y : Euc 2},
        f₁ =ᶠ[𝓝 x] f₂ → g₁ =ᶠ[𝓝 y] g₂ →
        manifoldTransverseSign4D P.orient f₁ g₁ x y = manifoldTransverseSign4D P.orient f₂ g₂ x y := by
      intro f₁ f₂ g₁ g₂ x y hf hg
      have hfx : f₁ x = f₂ x := hf.self_of_nhds
      unfold manifoldTransverseSign4D; dsimp only; rw [hfx]; congr 1
      unfold transverseSign
      have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (f₂ x) ∘ f₁) (chartAt Euc4 (f₂ x) ∘ g₁) x y =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (f₂ x) ∘ f₂) (chartAt Euc4 (f₂ x) ∘ g₂) x y := by
        ext v; simp [transverseDiffMap, (hf.fun_comp _).fderiv_eq, (hg.fun_comp _).fderiv_eq]
      rw [htd]
    have hTr_ev : ∀ {f₁ f₂ g₁ g₂ : Euc 2 → M} {x y : Euc 2},
        f₁ =ᶠ[𝓝 x] f₂ → g₁ =ᶠ[𝓝 y] g₂ →
        IsManifoldTransverseAt 4 f₁ g₁ x y → IsManifoldTransverseAt 4 f₂ g₂ x y := by
      intro f₁ f₂ g₁ g₂ x y hf hg htr hEq
      have hfx : f₁ x = f₂ x := hf.self_of_nhds
      have hgy : g₁ y = g₂ y := hg.self_of_nhds
      have hbase := htr (hfx.trans (hEq.trans hgy.symm))
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ f₂) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ g₂) y).toLinearMap = ⊤
      rw [← (hf.fun_comp _).fderiv_eq, ← (hg.fun_comp _).fderiv_eq, ← hfx]; exact hbase
    -- Transfer opposite nonzero `manifoldTransverseSign4D` from `Φ' i₀ ∘ parabSheetF` to `M_cap' β₀`!
    have hM'β₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (M_cap' β₀).disc) :=
      (M_cap' β₀).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    obtain ⟨s_φ, hsφ_pm, hsφ_eq⟩ :=
      s24c_sign_comp_right_diffeo_const P.orient (f := discCoreMap4D (M_cap' α₀).disc) hM'β₀_sm (B.φ_F i₀) (B.hφF_cd i₀) (B.hφF_inv i₀)
    have hEv_F_q : ∀ q : Euc 2, |q 0| < 1 + δ_s i₀ → |q 1| < δ_s i₀ →
        (discCoreMap4D (M_cap' β₀).disc ∘ B.φ_F i₀) =ᶠ[𝓝 q] (D.Φ' i₀ ∘ parabSheetF) := fun q hq0 hq1 => by
      have hopen : IsOpen {w : Euc 2 | |w 0| < 1 + δ_s i₀ ∧ |w 1| < δ_s i₀} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hq0, hq1⟩] with w hw
      exact hM'_keep_F w hw.1.le hw.2.le
    have hSign_fg_pos_ne : manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 ≠ 0 := by
      have h1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
        (hEv_F_q q_pos (by linarith [hδs_pos i₀]) hqp1_s) (x := u_pos)
      have h2 := hsφ_eq u_pos q_pos (by rw [hM'_dmap_eq, hqp_eq, ← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le])
      have hsne : s_φ ≠ 0 := by rcases hsφ_pm with rfl | rfl <;> decide
      intro h0; apply hsgn_ne; rw [← h1, h2]; change s_φ * _ = 0; rw [h0, mul_zero]
    have hSign_fg_opp : manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 =
        -manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
      have hp1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
        (hEv_F_q q_pos (by linarith [hδs_pos i₀]) hqp1_s) (x := u_pos)
      have hn1 := hSign_ev (Filter.EventuallyEq.of_eq (funext hM'_dmap_eq))
        (hEv_F_q q_neg (by linarith [hδs_pos i₀]) hqn1_s) (x := u_neg)
      have hp2 := hsφ_eq u_pos q_pos (by rw [hM'_dmap_eq, hqp_eq, ← hM'_keep_F q_pos (by linarith [hδs_pos i₀]) hqp1_s.le])
      have hn2 := hsφ_eq u_neg q_neg (by rw [hM'_dmap_eq, hqn_eq, ← hM'_keep_F q_neg (by linarith [hδs_pos i₀]) hqn1_s.le])
      have hmul : s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 =
          -(s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1) := by
        change s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos (B.φ_F i₀ q_pos) =
          -(s_φ * manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg (B.φ_F i₀ q_neg))
        rw [← hp2, ← hn2, hp1, hn1]; exact hsgn_opp
      rcases hsφ_pm with hs1 | hs1 <;> rw [hs1] at hmul <;> linarith
    have hSign_fg_abs : |manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1| = 1 :=
      s24c_sign_abs_one_of_ne_zero P.orient hSign_fg_pos_ne
    have hSign_fg_neg_ne : manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 ≠ 0 := by
      rw [hSign_fg_opp]; exact neg_ne_zero.mpr hSign_fg_pos_ne
    have hSign_swap_pos : manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' β₀).disc) (discCoreMap4D (M_cap' α₀).disc) w_pos_c.1 u_pos_c.1 =
        manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 :=
      manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core _ u_pos_c, discCoreMap4D_eq_core _ w_pos_c]; exact hpos_hit)
    have hSign_swap_neg : manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' β₀).disc) (discCoreMap4D (M_cap' α₀).disc) w_neg_c.1 u_neg_c.1 =
        manifoldTransverseSign4D P.orient
        (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 :=
      manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core _ u_neg_c, discCoreMap4D_eq_core _ w_neg_c]; exact hneg_hit)
    have hSign_old_eq : ∀ (α β : Sub24BaseCapIdx Qv) (p : ClosedD2 × ClosedD2), p ∈ S_old α β →
        manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α).disc) (discCoreMap4D (M_cap' β).disc) p.1.1 p.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D (St.M_cap α).disc) (discCoreMap4D (St.M_cap β).disc) p.1.1 p.2.1 := by
      intro α β ⟨u, v⟩ hp
      have hin := St.hHit_inner α β u v hp.1 hp.2
      have hEv1 := hM'_dmap_ev_old α u hin.1 (by
        by_cases hα : α = α₀
        · right; intro hb; exact (hOld_out_ball2 hp).1 hα (Metric.closedBall_subset_closedBall (by linarith) hb)
        · exact Or.inl hα)
      have hEv2 := hM'_dmap_ev_old β v hin.2 (by
        by_cases hβ : β = α₀
        · right; intro hb; exact (hOld_out_ball2 hp).2 hβ (Metric.closedBall_subset_closedBall (by linarith) hb)
        · exact Or.inl hβ)
      exact hSign_ev hEv1 hEv2
    -- Non-membership of new finger pairs in `S_old`:
    have hNew_not_old_1 : (u_pos_c, w_pos_c) ∉ S_old α₀ β₀ := fun h =>
      (hOld_out_ball2 h).1 rfl hup_ball2
    have hNew_not_old_2 : (u_neg_c, w_neg_c) ∉ S_old α₀ β₀ := fun h =>
      (hOld_out_ball2 h).1 rfl hun_ball2
    have hNew_not_old_3 : (w_pos_c, u_pos_c) ∉ S_old β₀ α₀ := fun h =>
      (hOld_out_ball2 h).2 rfl hup_ball2
    have hNew_not_old_4 : (w_neg_c, u_neg_c) ∉ S_old β₀ α₀ := fun h =>
      (hOld_out_ball2 h).2 rfl hun_ball2
    have hU_ne_W : ∀ (u w : ClosedD2), (u = u_pos_c ∨ u = u_neg_c) → (w = w_pos_c ∨ w = w_neg_c) →
        α₀ = β₀ → u ≠ w := by
      intro u w hu hw hself heq
      have hu_b : u.1 ∈ Metric.closedBall v₀.1 (2 * r_u0) := by
        rcases hu with rfl | rfl <;> assumption
      have hw_P : w.1 ∈ P_keep := by
        rcases hw with rfl | rfl
        · exact Set.mem_iUnion.mpr ⟨⟨i₀, hself.symm⟩, q_pos, ⟨by linarith [hδs_pos i₀], hqp1_s.le⟩, rfl⟩
        · exact Set.mem_iUnion.mpr ⟨⟨i₀, hself.symm⟩, q_neg, ⟨by linarith [hδs_pos i₀], hqn1_s.le⟩, rfl⟩
      exact hBall2_notBad u.1 hu_b (Or.inl (Or.inl (Or.inr (by rw [heq]; exact hw_P))))
    -- Build `pair' α β` cleanly by cases on `(α, β)`!
    let sgn' : ∀ α β : Sub24BaseCapIdx Qv, ClosedD2 × ClosedD2 → ℤ := fun α β p =>
      manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α).disc) (discCoreMap4D (M_cap' β).disc) p.1.1 p.2.1
    let pair' : ∀ α β : Sub24BaseCapIdx Qv, SwarmV5.SwarmFiniteOppositePairing (S_new α β) (sgn' α β) := fun α β =>
      if h1 : α = α₀ ∧ β = β₀ then
        if hself : α₀ = β₀ then
          have hS : (S_old α β ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)}) ∪ {(w_pos_c, u_pos_c), (w_neg_c, u_neg_c)} = S_new α β := by
            rcases h1 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
            · rintro ((h | (h | h)) | (h | h))
              · exact hOld_sub_new α₀ β₀ h
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_pos, hpos_hit⟩
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_neg, hneg_hit⟩
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
                refine ⟨fun heq => hU_ne_W u_pos_c w_pos_c (Or.inl rfl) (Or.inl rfl) hself (congrArg Prod.snd heq).symm, ?_⟩
                have hh := hpos_hit; rw [hself] at hh ⊢; exact hh.symm
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
                refine ⟨fun heq => hU_ne_W u_neg_c w_neg_c (Or.inr rfl) (Or.inr rfl) hself (congrArg Prod.snd heq).symm, ?_⟩
                have hh := hneg_hit; rw [hself] at hh ⊢; exact hh.symm
            · intro hp
              rcases hNew_hit_cases hp with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl (Or.inl ho)
              · exact Or.inl (Or.inr (Or.inl rfl))
              · exact Or.inl (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          let P1 := s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
            (u_pos_c, w_pos_c) (u_neg_c, w_neg_c)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_1)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_2)
            (fun h => hup_ne_c (congrArg Prod.fst h))
            (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_opp)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_abs)
          sub24_e2p_pairCast hS (s24c_pairing_add_two P1 (fun _ _ => rfl)
            (w_pos_c, u_pos_c) (w_neg_c, u_neg_c)
            (by
              rcases h1 with ⟨rfl, rfl⟩
              rintro (ho | (h | h))
              · have h3 := hNew_not_old_3; rw [hself] at ho h3; exact h3 ho
              · exact hU_ne_W u_pos_c w_pos_c (Or.inl rfl) (Or.inl rfl) hself (congrArg Prod.fst h).symm
              · exact hU_ne_W u_neg_c w_pos_c (Or.inr rfl) (Or.inl rfl) hself (congrArg Prod.fst h).symm)
            (by
              rcases h1 with ⟨rfl, rfl⟩
              rintro (ho | (h | h))
              · have h4 := hNew_not_old_4; rw [hself] at ho h4; exact h4 ho
              · exact hU_ne_W u_pos_c w_neg_c (Or.inl rfl) (Or.inr rfl) hself (congrArg Prod.fst h).symm
              · exact hU_ne_W u_neg_c w_neg_c (Or.inr rfl) (Or.inr rfl) hself (congrArg Prod.fst h).symm)
            (fun h => hwp_ne_c (congrArg Prod.fst h))
            (by
              rcases h1 with ⟨rfl, rfl⟩
              change manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_neg_c.1 u_neg_c.1 =
                -manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1
              have h1' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_neg_c.1 u_neg_c.1 =
                  manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_neg_c.1 w_neg_c.1 := by
                rw [hself] at hSign_swap_neg ⊢; exact hSign_swap_neg
              have h2' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1 =
                  manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
                rw [hself] at hSign_swap_pos ⊢; exact hSign_swap_pos
              rw [h1', h2']; exact hSign_fg_opp)
            (by
              rcases h1 with ⟨rfl, rfl⟩
              change |manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1| = 1
              have h2' : manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) w_pos_c.1 u_pos_c.1 =
                  manifoldTransverseSign4D P.orient (discCoreMap4D (M_cap' α₀).disc) (discCoreMap4D (M_cap' β₀).disc) u_pos_c.1 w_pos_c.1 := by
                rw [hself] at hSign_swap_pos ⊢; exact hSign_swap_pos
              rw [h2']; exact hSign_fg_abs))
        else
          have hS : S_old α β ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} = S_new α β := by
            rcases h1 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
            · rintro (h | (h | h))
              · exact hOld_sub_new α₀ β₀ h
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_pos, hpos_hit⟩
              · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨hPair_ne_neg, hneg_hit⟩
            · intro hp
              rcases hNew_hit_cases hp with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hEqα, _, _⟩
              · exact Or.inl ho
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hEqα hself
          sub24_e2p_pairCast hS (s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
            (u_pos_c, w_pos_c) (u_neg_c, w_neg_c)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_1)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hNew_not_old_2)
            (fun h => hup_ne_c (congrArg Prod.fst h))
            (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_opp)
            (by rcases h1 with ⟨rfl, rfl⟩; exact hSign_fg_abs))
      else if h2 : α = β₀ ∧ β = α₀ then
        have hS : S_old α β ∪ {(w_pos_c, u_pos_c), (w_neg_c, u_neg_c)} = S_new α β := by
          rcases h2 with ⟨rfl, rfl⟩; ext ⟨u, v⟩; constructor
          · rintro (h | (h | h))
            · exact hOld_sub_new β₀ α₀ h
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨Ne.symm hPair_ne_pos, hpos_hit.symm⟩
            · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ⟨Ne.symm hPair_ne_neg, hneg_hit.symm⟩
          · intro hp
            rcases hNew_hit_cases hp with ho | ⟨hEq1, hEq2, _⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ho
            · exact absurd ⟨hEq1, hEq2⟩ h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        sub24_e2p_pairCast hS (s24c_pairing_add_two (St.pair α β) (fun x hx => hSign_old_eq α β x hx)
          (w_pos_c, u_pos_c) (w_neg_c, u_neg_c)
          (by rcases h2 with ⟨rfl, rfl⟩; exact hNew_not_old_3)
          (by rcases h2 with ⟨rfl, rfl⟩; exact hNew_not_old_4)
          (fun h => hwp_ne_c (congrArg Prod.fst h))
          (by rcases h2 with ⟨rfl, rfl⟩; change manifoldTransverseSign4D P.orient _ _ _ _ = -manifoldTransverseSign4D P.orient _ _ _ _; rw [hSign_swap_neg, hSign_swap_pos]; exact hSign_fg_opp)
          (by rcases h2 with ⟨rfl, rfl⟩; change |manifoldTransverseSign4D P.orient _ _ _ _| = 1; rw [hSign_swap_pos]; exact hSign_fg_abs))
      else
        have hS : S_old α β = S_new α β := by
          ext ⟨u, v⟩; constructor
          · exact fun hp => hOld_sub_new α β hp
          · intro hp
            rcases hNew_hit_cases hp with ho | ⟨hα, hβ, _⟩ | ⟨hα, hβ, _⟩
            · exact ho
            · exact absurd ⟨hα, hβ⟩ h1
            · exact absurd ⟨hα, hβ⟩ h2
        sub24_e2p_pairCastSgn hS (fun x hx => hSign_old_eq α β x hx) (St.pair α β)
    -- Helper lemmas evaluating `(pair' α β).inv p` transparently on old & new pairs (zero unfolding inside `hFill`)!
    have hPair'_inv_old : ∀ (α β : Sub24BaseCapIdx Qv) (p : S_new α β) (hp : p.1 ∈ S_old α β),
        ((pair' α β).inv p).1 = ((St.pair α β).inv ⟨p.1, hp⟩).1 := by
      intro α β p hp
      dsimp only [pair']; split_ifs with h1 hself h2
      · exact (sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ (Set.mem_union_left _ hp)).trans
          (sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp)
      · exact sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp
      · exact sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hp
      · rfl
    have hPair'_inv_1 : ∀ (p : S_new α₀ β₀), p.1 = (u_pos_c, w_pos_c) →
        ((pair' α₀ β₀).inv p).1 = (u_neg_c, w_neg_c) := by
      intro p hpEq
      dsimp only [pair']; rw [dite_eq_left ⟨rfl, rfl⟩]; split_ifs with hself
      · dsimp only [sub24_e2p_pairCast]
        have hm : p.1 ∈ S_old α₀ β₀ ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} :=
          Set.mem_union_right _ (Or.inl hpEq)
        rw [sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hm]
        exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ ⟨p.1, hm⟩ hpEq
      · dsimp only [sub24_e2p_pairCast]
        exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
    have hPair'_inv_2 : ∀ (p : S_new α₀ β₀), p.1 = (u_neg_c, w_neg_c) →
        ((pair' α₀ β₀).inv p).1 = (u_pos_c, w_pos_c) := by
      intro p hpEq
      dsimp only [pair']; rw [dite_eq_left ⟨rfl, rfl⟩]; split_ifs with hself
      · dsimp only [sub24_e2p_pairCast]
        have hm : p.1 ∈ S_old α₀ β₀ ∪ {(u_pos_c, w_pos_c), (u_neg_c, w_neg_c)} :=
          Set.mem_union_right _ (Or.inr hpEq)
        rw [sub24_e2p_add_two_inv_old _ _ _ _ _ _ _ _ hm]
        exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ ⟨p.1, hm⟩ hpEq
      · dsimp only [sub24_e2p_pairCast]
        exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
    have hPair'_inv_3 : ∀ (p : S_new β₀ α₀), p.1 = (w_pos_c, u_pos_c) →
        ((pair' β₀ α₀).inv p).1 = (w_neg_c, u_neg_c) := by
      intro p hpEq
      dsimp only [pair']; split_ifs with h1 hself h2
      · exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
      · exact absurd h1.1.symm hself
      · exact sub24_e2p_add_two_inv_p1 _ _ _ _ _ _ _ _ hpEq
      · exact absurd ⟨rfl, rfl⟩ h2
    have hPair'_inv_4 : ∀ (p : S_new β₀ α₀), p.1 = (w_neg_c, u_neg_c) →
        ((pair' β₀ α₀).inv p).1 = (w_pos_c, u_pos_c) := by
      intro p hpEq
      dsimp only [pair']; split_ifs with h1 hself h2
      · exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
      · exact absurd h1.1.symm hself
      · exact sub24_e2p_add_two_inv_p2 _ _ _ _ _ _ _ _ hpEq
      · exact absurd ⟨rfl, rfl⟩ h2
  ))

end Poincare4DModern.Core
