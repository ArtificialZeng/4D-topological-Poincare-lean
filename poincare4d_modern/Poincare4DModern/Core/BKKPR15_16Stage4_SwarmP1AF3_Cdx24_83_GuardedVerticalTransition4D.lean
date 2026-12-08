import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_82_GuardedLocalStepPairing4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical
open private sub24_e2p_anchor_jump_lt_3RW sub24_e2p_wCore_on_lower_bdry sub24_e2p_wCore_on_upper_bdry
  sub24_e2p_pairCast sub24_e2p_pairCastSgn sub24_e2p_add_two_inv_old
  sub24_e2p_add_two_inv_p1 sub24_e2p_add_two_inv_p2
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1A_StepE2ParamStep4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 4800000 in
/-- Execute the native Step E.2 transition even for a Whitney tube that
meets the guard, whenever the selected B hit has a guard-clear admissible guiding arc.
The A-hit transition uses the empty extra guard. -/
theorem cdx24_e2p_push_step_at_reference_guard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (δ_s : B.Idx → ℝ)
    (hδs_pos : ∀ j, 0 < δ_s j) (hδs_str : ∀ j, δ_s j ≤ B.δ_strip j)
    (hδs_rtop : ∀ j, δ_s j ≤ (D.W j).r_top / 8)
    (hF_clr : ∀ i j : B.Idx, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_s j → |t| ≤ δ_s j →
      (D.W i).wCore p ≠ D.Φ' j (parabSheetF (WithLp.toLp 2 ![s, t])))
    (e : Sub24E2PHitIdx D ↪ ℕ) (n : ℕ)
    (St : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e n)
    (h₀ : Sub24E2PHitIdx D) (he₀ : e h₀ = n)
    (hReference : h₀.1.2.1.2 = true →
      ∃ c : ℝ, |h₀.1.2.2.1 0+c| < 1 ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          (D.W h₀.1.1).wCore (parabGuidingArcDiffeo
            (h₀.1.2.2.1 0) (h₀.1.2.2.1 1) c
            (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv) :
    ∃ St' : Sub24E2PState Qv hLift outCaps S1 Z_slab C0 B D δ_s e (n + 1),
      (∀ α, α ≠ h₀.1.2.1 → St'.M_cap α = St.M_cap α) ∧
      (∀ h (hlt : e h < n),
        St'.K_push h (Nat.lt_succ_of_lt hlt) = St.K_push h hlt ∧
        St'.F_push h (Nat.lt_succ_of_lt hlt) = St.F_push h hlt) ∧
      (h₀.1.2.1.2 = true →
        Disjoint (St'.K_push h₀ (by omega)) (cdx24FullParUnion Qv)) := by
  cdx24_guarded_prepare1
  cdx24_guarded_prepare2
  cdx24_guarded_pairing1
  cdx24_guarded_pairing2
  -- Define `K_push'`, `F_push'` for `e h < n + 1`:
  let K_push' : ∀ h : Sub24E2PHitIdx D, e h < n + 1 → Set M := fun h hh =>
    if hlt : e h < n then St.K_push h hlt else K_supp
  let F_push' : ∀ h : Sub24E2PHitIdx D, e h < n + 1 → Set M := fun h hh =>
    if hlt : e h < n then St.F_push h hlt else F_push_new
  have hKF'_sub_old : ∀ h (hlt : e h < n),
      St.K_push h hlt ∪ St.F_push h hlt ⊆ ⋃ (h' : Sub24E2PHitIdx D) (hh' : e h' < n + 1), K_push' h' hh' ∪ F_push' h' hh' := by
    intro h hlt y hy
    refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, ?_⟩⟩
    dsimp only [K_push', F_push']; rw [dite_eq_left hlt, dite_eq_left hlt]; exact hy
  have hKF'_new_sub : K_supp ∪ F_push_new ⊆
      ⋃ (h' : Sub24E2PHitIdx D) (hh' : e h' < n + 1), K_push' h' hh' ∪ F_push' h' hh' := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨h₀, Set.mem_iUnion.mpr ⟨by omega, ?_⟩⟩
    dsimp only [K_push', F_push']; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; exact hy
  have hSupportNew : α₀.2 = true →
      Disjoint (K_push' h₀ (by omega)) (cdx24FullParUnion Qv) := by
    intro hb
    have hs : Disjoint K_supp (cdx24FullParUnion Qv) := by
      apply Disjoint.mono_right cdx24_fullParUnion_sub_exactClosed
      simpa only [Guard,if_pos hb] using hKsupp_guard
    dsimp only [K_push']
    rw [dite_eq_right (by omega : ¬ e h₀ < n)]
    exact hs
  -- Package `Sub24E2PState (n + 1)`!
  refine ⟨{
    M_cap := M_cap'
    K_push := K_push'
    F_push := F_push'
    hKF_cpt := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_cpt h hlt
      · exact ⟨hKsupp_cpt, hFnew_cpt⟩
    hKF_sub_W := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_sub_W h hlt
      · have hheq : h = h₀ := e.injective (by omega)
        subst hheq; exact Set.union_subset hKsupp_W (hDfg_Vfill.trans hVfill_W)
    hKF_disj := fun h hh => by
      dsimp only [K_push', F_push']; split_ifs with hlt
      · exact St.hKF_disj h hlt
      · exact (hVfill_disj_avoid.mono (Set.union_subset hKsupp_Vfill hDfg_Vfill)
          (Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))))
    hUnchanged := fun α hall => by
      have hαne : α ≠ α₀ := fun hα => hall h₀ (by omega) hα.symm
      rw [hM'_ne hαne]
      exact St.hUnchanged α fun h hlt => hall h (Nat.lt_succ_of_lt hlt)
    hCollar := fun α p hp => by
      by_cases hα : α = α₀
      · subst hα; rw [hM'_eq]; exact (hMα₀'_col p hp).trans (St.hCollar α₀ p hp)
      · rw [hM'_ne hα]; exact St.hCollar α p hp
    hKeep := fun i v hv => by
      by_cases hα : B.baseIdx i = α₀
      · have hout : v.1 ∉ Metric.ball v₀.1 (r_u / 2) := fun hb =>
          hBall2_notBad v.1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb))
            (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hα⟩, hv⟩))))
        rw [hM'_core_out (B.baseIdx i) v (Or.inr hout)]; exact St.hKeep i v hv
      · rw [hM'_core_ne hα]; exact St.hKeep i v hv
    hFram_sub := fun α => by
      by_cases hα : α = α₀
      · subst hα; rw [hM'_eq]
        refine hMα₀'_rng.trans (Set.union_subset (St.hFram_sub α₀ |>.trans (Set.union_subset_union_right _ ?_)) ?_)
        · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
          rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; rcases Set.mem_iUnion.mp hy with ⟨hαh, hy⟩
          refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, Set.mem_iUnion.mpr ⟨hαh, ?_⟩⟩⟩
          dsimp only [K_push']; rw [dite_eq_left hlt]; exact hy
        · intro y hy
          refine Or.inr (Set.mem_iUnion.mpr ⟨h₀, Set.mem_iUnion.mpr ⟨by omega, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩⟩)
          dsimp only [K_push']; rw [dite_eq_right (by omega)]; exact hy
      · rw [hM'_ne hα]
        refine (St.hFram_sub α).trans (Set.union_subset_union_right _ ?_)
        rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
        rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; rcases Set.mem_iUnion.mp hy with ⟨hαh, hy⟩
        refine Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hlt, Set.mem_iUnion.mpr ⟨hαh, ?_⟩⟩⟩
        dsimp only [K_push']; rw [dite_eq_left hlt]; exact hy
    hMov := fun α v => by
      by_cases hmov : (M_cap' α).disc.core v = (St.M_cap α).disc.core v
      · rw [hmov]; exact St.hMov α v
      · have hα : α = α₀ := by by_contra h; exact hmov (hM'_core_ne h v)
        subst hα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
          by_contra hout; exact hmov (hM'_core_out α₀ v (Or.inr hout))
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        have hy_K : (M_cap' α₀).disc.core v ∈ K_supp := by
          rw [hM'_core_eq] at hmov ⊢; exact ((hD'_cases v).resolve_left hmov).2
        right
        refine ⟨fun hSt => Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inl hSt)))), fun j hj => ?_⟩
        by_cases hji : j = i₀
        · subst hji; rcases hj with ⟨p, hp, hEq⟩
          exact hD'_disj_W v.1 hv_ru p hp (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq.symm)
        · exact Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)))))
    hCleared := fun i α p v hp hEq => by
      have hunmov : (M_cap' α).disc.core v = (St.M_cap α).disc.core v := by
        by_contra hmov
        have hα : α = α₀ := by by_contra h; exact hmov (hM'_core_ne h v)
        subst hα
        have hv_half : v.1 ∈ Metric.ball v₀.1 (r_u / 2) := by
          by_contra hout; exact hmov (hM'_core_out α₀ v (Or.inr hout))
        have hv_ru : v.1 ∈ Metric.closedBall v₀.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv_half)
        have hy_K : (M_cap' α₀).disc.core v ∈ K_supp := by
          rw [hM'_core_eq] at hmov ⊢; exact ((hD'_cases v).resolve_left hmov).2
        by_cases hii : i = i₀
        · subst hii
          exact hD'_disj_W v.1 hv_ru p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
            (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq)
        · exact Set.disjoint_left.mp hKsupp_disj_avoid hy_K
            (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hii⟩, p, ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩, hEq.symm⟩)))))
      obtain ⟨h, hh1, hge⟩ := St.hCleared i α p v hp (hunmov.symm.trans hEq)
      refine ⟨h, hh1, ?_⟩
      by_contra hlt
      have heqn : e h = n := by omega
      have hheq : h = h₀ := e.injective (heqn.trans he₀.symm)
      subst hheq
      have hi_eq : i = i₀ := congrArg Prod.fst hh1.symm
      have hα_eq : α = α₀ := congrArg (fun x => x.2.1) hh1.symm
      have hp_eq : p = p₀ := congrArg (fun x => x.2.2.1) hh1.symm
      have hv_eq : v = v₀ := congrArg (fun x => x.2.2.2) hh1.symm
      subst hi_eq; subst hα_eq; subst hp_eq; subst hv_eq
      exact hD'_disj_W v₀.1 (Metric.mem_closedBall_self hru_pos.le) p₀ ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩
        (by rw [discCoreMap4D_eq_core, ← hM'_core_eq]; exact hEq)
    hRem_same := fun h hh => by
      obtain ⟨r_old, hrold0, hrold⟩ := St.hRem_same h (Nat.le_of_succ_le hh)
      by_cases hα : h.1.2.1 = α₀
      · have hne_h0 : h ≠ h₀ := fun heq => by rw [heq, he₀] at hh; omega
        have hv_ne : h.1.2.2.2.1 ≠ v₀.1 := fun hv_eq => by
          have hv_c : h.1.2.2.2 = v₀ := Subtype.ext hv_eq
          have hEqh : (D.W h.1.1).wCore h.1.2.2.1 = (D.W i₀).wCore p₀ := by
            rw [h.2.2, hα, hv_c]; exact hEq₀_M0.symm
          by_cases hi : h.1.1 = i₀
          · by_cases hp : h.1.2.2.1 = p₀
            · exact hne_h0 (Subtype.ext (Prod.ext hi (Prod.ext hα (Prod.ext hp hv_c))))
            · exact D.hNoDP_W_M0 i₀ α₀ p₀ v₀ hp₀ hEq₀_M0 h.1.2.2.1
                ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩ hp (by rw [hi] at hEqh; exact hEqh)
          · exact D.hNoM0_cross i₀ h.1.1 (Ne.symm hi) α₀ p₀ v₀ hp₀ hEq₀_M0
              ⟨h.1.2.2.1, ⟨h.2.1.1.le, h.2.1.2.1.le, h.2.1.2.2.le⟩, hEqh⟩
        have hv_U : h.1.2.2.2.1 ∈ U_otherW :=
          ⟨hv_ne, h.1.1, h.1.2.2.1, h.2.1, h.1.2.2.2, rfl, by rw [← hα]; exact h.2.2⟩
        have hv_dist : 2 * r_u0 < dist h.1.2.2.2.1 v₀.1 := lt_of_not_ge fun hle =>
          hBall2_notBad h.1.2.2.2.1 (Metric.mem_closedBall.mpr hle) (Or.inr hv_U)
        refine ⟨min r_old r_u0, lt_min hrold0 hru0, fun v hv => ?_⟩
        have hv_old : v.1 ∈ Metric.ball h.1.2.2.2.1 r_old :=
          Metric.ball_subset_ball (min_le_left _ _) hv
        have hv_out : v.1 ∉ Metric.ball v₀.1 (r_u / 2) := fun hb => by
          have hd1 : dist v.1 h.1.2.2.2.1 < r_u0 :=
            lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right _ _)
          have hd2 : dist v.1 v₀.1 < r_u / 2 := Metric.mem_ball.mp hb
          have htri := dist_triangle h.1.2.2.2.1 v.1 v₀.1
          rw [dist_comm h.1.2.2.2.1 v.1] at htri
          linarith
        rw [hM'_core_out h.1.2.1 v (Or.inr hv_out)]
        exact hrold v hv_old
      · refine ⟨r_old, hrold0, fun v hv => ?_⟩
        rw [hM'_core_ne hα]; exact hrold v hv
    hHit_inner := fun α β u v hne hEq => by
      rcases hNew_hit_cases ⟨hne, hEq⟩ with ho | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact St.hHit_inner α β u v ho.1 ho.2
      · exact ⟨hup_half, hwp_half⟩
      · exact ⟨hun_half, hwn_half⟩
      · exact ⟨hwp_half, hup_half⟩
      · exact ⟨hwn_half, hun_half⟩
    hHit_transv := fun α β u v hne hEq => by
      rcases hNew_hit_cases ⟨hne, hEq⟩ with ho | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hin := St.hHit_inner α β u v ho.1 ho.2
        have hEv1 := hM'_dmap_ev_old α u hin.1 (by
          by_cases hα : α = α₀
          · right; intro hb; exact (hOld_out_ball2 ho).1 hα (Metric.closedBall_subset_closedBall (by linarith) hb)
          · exact Or.inl hα)
        have hEv2 := hM'_dmap_ev_old β v hin.2 (by
          by_cases hβ : β = α₀
          · right; intro hb; exact (hOld_out_ball2 ho).2 hβ (Metric.closedBall_subset_closedBall (by linarith) hb)
          · exact Or.inl hβ)
        exact hTr_ev hEv1.symm hEv2.symm (St.hHit_transv α β u v ho.1 ho.2)
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ u_pos_c, discCoreMap4D_eq_core _ w_pos_c]; exact hpos_hit)).mp hSign_fg_pos_ne
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ u_neg_c, discCoreMap4D_eq_core _ w_neg_c]; exact hneg_hit)).mp hSign_fg_neg_ne
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ w_pos_c, discCoreMap4D_eq_core _ u_pos_c]; exact hpos_hit.symm)).mp
          (by rw [hSign_swap_pos]; exact hSign_fg_pos_ne)
      · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core _ w_neg_c, discCoreMap4D_eq_core _ u_neg_c]; exact hneg_hit.symm)).mp
          (by rw [hSign_swap_neg]; exact hSign_fg_neg_ne)
    pair := pair'
    hFill := fun α β p => by
      -- Helper for updating any old filling disc `p.1 ∈ S_old α β`!
      by_cases hp_old : p.1 ∈ S_old α β
      · have hq_eq : ((pair' α β).inv p).1 = ((St.pair α β).inv ⟨p.1, hp_old⟩).1 :=
          hPair'_inv_old α β p hp_old
        set q_old := (St.pair α β).inv ⟨p.1, hp_old⟩
        obtain ⟨D_old, x₀, hDold_bdry, hDold_sub, hDold_rad, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩ :=
          St.hFill α β ⟨p.1, hp_old⟩
        have hEq1' : (M_cap' α).disc.core p.1.1 = (M_cap' β).disc.core p.1.2 := p.2.2
        have hEq2' : (M_cap' α).disc.core q_old.1.1 = (M_cap' β).disc.core q_old.1.2 := by
          have h := ((pair' α β).inv p).2.2; rwa [hq_eq] at h
        have hLoop_congr : ∀ z : BoundaryS1,
            whitneySegLoop (M_cap' α).disc.core (M_cap' β).disc.core p.1.1 ((pair' α β).inv p).1.1
              p.1.2 ((pair' α β).inv p).1.2 p.2.2 ((pair' α β).inv p).2.2 z =
            whitneySegLoop (M_cap' α).disc.core (M_cap' β).disc.core p.1.1 q_old.1.1
              p.1.2 q_old.1.2 hEq1' hEq2' z := fun z => by
          have h1 : ((pair' α β).inv p).1.1 = q_old.1.1 := congrArg Prod.fst hq_eq
          have h2 : ((pair' α β).inv p).1.2 = q_old.1.2 := congrArg Prod.snd hq_eq
          simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
          · exact congrArg (M_cap' α).disc.core (Subtype.ext (by simp [closedD2Seg, h1]))
          · exact congrArg (M_cap' β).disc.core (Subtype.ext (by simp [closedD2Seg, h2]))
        by_cases hαβ : α = α₀ ∨ β = α₀
        · let H₁ : C(unitInterval × ClosedD2, M) :=
            if h : α = α₀ then H_disc else ⟨fun x => (St.M_cap α).disc.core x.2, (St.M_cap α).disc.core.continuous.comp continuous_snd⟩
          let H₂ : C(unitInterval × ClosedD2, M) :=
            if h : β = α₀ then H_disc else ⟨fun x => (St.M_cap β).disc.core x.2, (St.M_cap β).disc.core.continuous.comp continuous_snd⟩
          have hH_props : ∀ (γ : Sub24BaseCapIdx Qv) (H : C(unitInterval × ClosedD2, M)),
              H = (if γ = α₀ then H_disc else ⟨fun x => (St.M_cap γ).disc.core x.2, (St.M_cap γ).disc.core.continuous.comp continuous_snd⟩) →
              (∀ u, H (0, u) = (St.M_cap γ).disc.core u) ∧
              (∀ u, H (1, u) = (M_cap' γ).disc.core u) ∧
              (∀ t u, (γ = α₀ → u.1 ∉ Metric.closedBall v₀.1 (2 * r_u0)) → H (t, u) = (St.M_cap γ).disc.core u) ∧
              (∀ t u, H (t, u) = (St.M_cap γ).disc.core u ∨ H (t, u) ∈ K_supp) := by
            intro γ H hH; subst hH
            by_cases hγ : γ = α₀
            · subst hγ; simp only [ite_true]
              refine ⟨hHdisc_0, fun u => (hHdisc_1 u).trans (hM'_core_eq u).symm,
                fun t u hout => hHdisc_out_half t u fun hb => (hout trivial) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hb)),
                fun t u => (hHdisc_cases t u).imp id And.right⟩
            · simp only [ite_eq_right hγ]
              refine ⟨fun _ => rfl, fun u => (hM'_core_ne hγ u).symm, fun _ _ _ => rfl, fun _ _ => Or.inl rfl⟩
          obtain ⟨hH1_0, hH1_1, hH1_fix, hH1_cs⟩ := hH_props α H₁ rfl
          obtain ⟨hH2_0, hH2_1, hH2_fix, hH2_cs⟩ := hH_props β H₂ rfl
          obtain ⟨D_new, hDnew_bdry, hDnew_sub⟩ :=
            s24c_update_whitneySegLoop_fill_of_homotopy D_old hDold_bdry H₁ H₂ hH1_0 hH1_1 hH2_0 hH2_1
              (fun t => hH1_fix t p.1.1 (hOld_out_ball2 hp_old).1)
              (fun t => hH1_fix t q_old.1.1 (hOld_out_ball2 q_old.2).1)
              (fun t => hH2_fix t p.1.2 (hOld_out_ball2 hp_old).2)
              (fun t => hH2_fix t q_old.1.2 (hOld_out_ball2 q_old.2).2)
              hH1_cs hH2_cs
          refine ⟨D_new, x₀, fun z => (hDnew_bdry z).trans (hLoop_congr z).symm, ?_, ?_, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩
          · refine hDnew_sub.trans (Set.union_subset (hDold_sub.trans (Set.union_subset_union_right _ ?_)) ?_)
            · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
              rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; exact hKF'_sub_old h hlt hy
            · intro y hy; exact Or.inr (hKF'_new_sub (Or.inl hy))
          · intro y hy
            rcases hDnew_sub hy with hy_old | hy_K
            · exact hDold_rad y hy_old
            · rcases hαβ with rfl | rfl
              · exact sub24_e2p_anchor_jump_lt_3RW ha_m ha_d hp₀ hEq₀_M0 (hKsupp_W hy_K)
              · exact sub24_e2p_anchor_jump_lt_3RW hb_m hb_d hp₀ hEq₀_M0 (hKsupp_W hy_K)
        · push Not at hαβ
          refine ⟨D_old, x₀, fun z => ?_, ?_, hDold_rad, ⟨a, ha_m, ha_d⟩, ⟨b, hb_m, hb_d⟩⟩
          · rw [hDold_bdry z, hLoop_congr z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact (hM'_core_ne hαβ.1 _).symm
            · exact (hM'_core_ne hαβ.2 _).symm
          · refine hDold_sub.trans (Set.union_subset_union_right _ ?_)
            rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨h, hy⟩
            rcases Set.mem_iUnion.mp hy with ⟨hlt, hy⟩; exact hKF'_sub_old h hlt hy
      · -- New finger pair! All 4 cases have filling discs inside `F_push_new ⊆ V_fill` with anchor `x₀ := (D.W i₀).wCore p₀`!
        let x₀ : M := (D.W i₀).wCore p₀
        have hx₀_W : x₀ ∈ (D.W i₀).Ψ_W '' Metric.thickening (D.W i₀).r_W parabLens4D :=
          v6attack_wCore_mem_thickening (D.W i₀) ⟨hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩
        have hF_rad : ∀ y ∈ F_push_new, dist (r x₀) (r y) < (3 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) := fun y hy => by
          have h1 := (D.W i₀).small x₀ hx₀_W y (hVfill_W (hDfg_Vfill hy))
          linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
        have hAnchor_α₀ : ∃ a ∈ Set.range (sub24_baseCap0 outCaps α₀).disc.core,
            dist (r x₀) (r a) < (11 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) :=
          ⟨x₀, ⟨v₀, hEq₀_M0.symm⟩, by rw [dist_self]; linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]⟩
        have hAnchor_β₀ : ∃ b ∈ Set.range (sub24_baseCap0 outCaps β₀).disc.core,
            dist (r x₀) (r b) < (11 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r x₀) := by
          let v0F : ClosedD2 := ⟨B.φ_F i₀ (WithLp.toLp 2 ![(0 : ℝ), 0]), Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by norm_num) (B.hφF_ball i₀ ⟨WithLp.toLp 2 ![(0 : ℝ), 0],
              ⟨by simp; linarith [B.hδs0 i₀], by simp [(B.hδs0 i₀).le]⟩, rfl⟩))⟩
          have hv0F_W : (sub24_baseCap0 outCaps β₀).disc.core v0F ∈
              (D.W i₀).Ψ_W '' Metric.thickening (D.W i₀).r_W parabLens4D := by
            have h1 := sub24_e2p_wCore_on_lower_bdry (D.W i₀) (p := WithLp.toLp 2 ![(0 : ℝ), -1]) (by simp) (by simp)
            have h2 := D.hF_eq i₀ 0 0 (by simp; linarith [(D.W i₀).hrtop_pos]) (by simp; linarith [(D.W i₀).hrtop_pos])
            have h3 := B.hΦ_sheetF i₀ 0 0 (by simp; linarith [B.hδs0 i₀]) (by simp [(B.hδs0 i₀).le])
            rw [discCoreMap4D_eq_core _ v0F] at h3
            have hEqW : (D.W i₀).wCore (WithLp.toLp 2 ![(0 : ℝ), -1]) = (sub24_baseCap0 outCaps β₀).disc.core v0F :=
              h1.trans (h2.trans h3)
            rw [← hEqW]
            exact v6attack_wCore_mem_thickening (D.W i₀) ⟨by simp, by simp, by norm_num⟩
          refine ⟨(sub24_baseCap0 outCaps β₀).disc.core v0F, ⟨v0F, rfl⟩, ?_⟩
          have h1 := (D.W i₀).small x₀ hx₀_W _ hv0F_W
          linarith [(extra05_r1SlabClearRadius η_fill).pos (r x₀)]
        rcases hNew_hit_cases p.2 with ho | ⟨rfl, rfl, hpn⟩ | ⟨rfl, rfl, hpn⟩
        · exact absurd ho hp_old
        · rcases hpn with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · have hpEq : p.1 = (u_pos_c, w_pos_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_1 p hpEq
            refine ⟨D_fg, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr hy)), hF_rad, hAnchor_α₀, hAnchor_β₀⟩
            rw [hDfg_bdry z]
            simp only [γ_fg, whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
          · have hpEq : p.1 = (u_neg_c, w_neg_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_2 p hpEq
            obtain ⟨D_rev, hDrev_bdry, hDrev_sub⟩ := hLoop_flip D_fg hDfg_bdry
            refine ⟨D_rev, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDrev_sub hy))),
              fun y hy => hF_rad y (hDrev_sub hy), hAnchor_α₀, hAnchor_β₀⟩
            rw [hDrev_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
        · rcases hpn with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · have hpEq : p.1 = (w_pos_c, u_pos_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_3 p hpEq
            obtain ⟨D_sym, hDsym_bdry, hDsym_sub⟩ := s24c_whitneySegLoop_symm_fill D_fg hDfg_bdry
            refine ⟨D_sym, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDsym_sub hy))),
              fun y hy => hF_rad y (hDsym_sub hy), hAnchor_β₀, hAnchor_α₀⟩
            rw [hDsym_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
          · have hpEq : p.1 = (w_neg_c, u_neg_c) := Prod.ext hp1 hp2
            have hqEq := hPair'_inv_4 p hpEq
            obtain ⟨D_sym, hDsym_bdry, hDsym_sub⟩ := s24c_whitneySegLoop_symm_fill D_fg hDfg_bdry
            obtain ⟨D_rev, hDrev_bdry, hDrev_sub⟩ := hLoop_flip D_sym hDsym_bdry
            refine ⟨D_rev, x₀, fun z => ?_, fun y hy => Or.inr (hKF'_new_sub (Or.inr (hDsym_sub (hDrev_sub hy)))),
              fun y hy => hF_rad y (hDsym_sub (hDrev_sub hy)), hAnchor_β₀, hAnchor_α₀⟩
            rw [hDrev_bdry z]
            simp only [whitneySegLoop, ContinuousMap.coe_mk]; split_ifs
            · exact congrArg (M_cap' β₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp1, congrArg Prod.fst hqEq]))
            · exact congrArg (M_cap' α₀).disc.core (Subtype.ext (by simp [closedD2Seg, hp2, congrArg Prod.snd hqEq]))
  }, fun α hα => hM'_ne hα, fun h hlt => by
      dsimp only [K_push', F_push']; rw [dite_eq_left hlt, dite_eq_left hlt]; exact ⟨rfl, rfl⟩, hSupportNew⟩

end
#print axioms cdx24_e2p_push_step_at_reference_guard

end Poincare4DModern.Core
