import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_42_ProtectedRawGuides4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
namespace SwarmV5
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private S1BuiltNeck s1nParPuncSet s1n_build_single_glued_neck s1n_cast_heq s1n_central_core_disj_own_collar s1n_eq_rec_apply s1n_exists_outer_bands s1n_isClosed_caps_union s1n_isClosed_outerCollars_union s1n_isCompact_parPuncSet s1n_locallyFinite_reindex s1n_parPuncSet_mono s1n_parTorus_mid_sub_parPuncSet s1n_parTorus_punctured_disj_whitney s1n_tgReflY2D_zero s1n_thin_ge_band s1n_thin_lt_band
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

/- Native Stage-1 proof fragment 2: the protected selection is verified in module 46. -/
set_option hygiene false in
macro "cdx24P2_raw_stage_2" : tactic => `(tactic| (
    -- Step 10: Simultaneous per-label normal thinning `ρ' k : (B.base k).Thinning`.
    let T_of (t : TIdx) (s : Bool) :
        SwarmLiftedParallelTorus Qv (lOf t) s (αBand (lOf t) (rOf t)) (ρPar (lOf t))
          (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) :=
      swarmLiftParTorus Qv hLift (lOf t) s
        (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
    have hK_lf : LocallyFinite (fun t : TIdx => (BN t).G.K_neck) :=
      hV_lf.subset fun t => (BN t).hK_sub_V.trans interior_subset
    have hT_lf : LocallyFinite (fun t : TIdx =>
        (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r) :=
      (s1n_locallyFinite_reindex (f := lOf) Qv.swarm_corner_balls_lf plan.tubed_fiber_finite).subset
        fun t => by
          rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
          rw [(T_of t _).torusMap_eq z]
          exact (Qv.Q.cornerChart (lOf t)).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart (lOf t)).scale_four.le
            ⟨swarmParTorusMap (BN t).G.sgnV1 (αBand (lOf t) (rOf t)) (ρPar (lOf t)) z,
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (swarmParTorusMap_mem_ball2 (BN t).G.sgnV1
                  (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) hz)), rfl⟩
    let Z_T_all : Set M := ⋃ t : TIdx, (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r
    have hZT_cl : IsClosed Z_T_all := hT_lf.isClosed_iUnion fun t =>
      ((s1n_isCompact_parPuncSet _).image_of_continuousOn
        ((T_of t _).htor_cd.continuousOn.mono
          (Set.inter_subset_left.trans (T_of t _).htor_dom_full))).isClosed
    have hZK_sub_cl : ∀ (Q : TIdx → Prop),
        IsClosed (⋃ (t : TIdx) (_ : Q t), (BN t).G.K_neck) := fun Q =>
      (hK_lf.subset fun t _ hx => (Set.mem_iUnion.mp hx).2).isClosed_iUnion fun t => by
        by_cases ht : Q t
        · simp only [ht, Set.iUnion_true]; exact (BN t).G.hK_compact.isClosed
        · simp only [ht, Set.iUnion_false]; exact isClosed_empty
    have hρ_ex (k : Qv.Q.S.κ) : ∃ ρ : (B.base k).Thinning,
        (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true),
          ρ.1 ≤ (BN ⟨⟨k, j⟩, ht⟩).G.ρ_max) ∧
        (∀ (p : StandardHandle), ‖(p.1 : Euc 2)‖ ≤ B.a k → ‖(p.2 : Euc 2)‖ ≤ ρ.1 →
          (Qv.Q.S.whitney k).framing p ∉
            (⋃ (t : TIdx) (_ : t.1.1 ≠ k), (BN t).G.K_neck) ∪ Z_T_all ∪ Z_caps) ∧
        (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
          ‖(p.1 : Euc 2)‖ ≤ B.a k →
          (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ →
          ‖(p.2 : Euc 2)‖ ≤ ρ.1 →
          (Qv.Q.S.whitney k).framing p ∉ (BN ⟨⟨k, j⟩, ht⟩).G.K_neck) ∧
        (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true) (q v : Euc 2),
          ‖q‖ ≤ 3 / 8 → ‖v‖ ≤ ρ.1 →
          (T_of ⟨⟨k, j⟩, ht⟩ (BN ⟨⟨k, j⟩, ht⟩).G.sgnV1).torusMap
            (torusChordMap (euc2ProdToEuc4 (q, v))) ∉
            ⋃ (t' : TIdx) (_ : t' ≠ ⟨⟨k, j⟩, ht⟩), (BN t').G.K_neck) ∧
        (∀ (j : Fin (swarmS1Choice Qv k).g), plan.isTubed ⟨k, j⟩ = false →
          ∀ (p : StandardHandle), ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j →
          ‖(p.2 : Euc 2)‖ ≤ ρ.1 → (Qv.Q.S.whitney k).framing p ∉ Z_neck) := by
      let Ck := swarmS1Choice Qv k
      let Wk := Qv.Q.S.whitney k
      -- Global base bound avoiding `Z_K_other k ∪ Z_T_all ∪ Z_caps`
      let Z_glob : Set M := (⋃ (t : TIdx) (_ : t.1.1 ≠ k), (BN t).G.K_neck) ∪ Z_T_all ∪ Z_caps
      have hZg_cl : IsClosed Z_glob :=
        ((hZK_sub_cl (fun t => t.1.1 ≠ k)).union hZT_cl).union (s1n_isClosed_caps_union Qv)
      obtain ⟨ρ_g, hρg_pos, hρg_ok⟩ := swarm_guide_normal_thinning_avoids_closed
        (X := ClosedD2) Wk.framing hZg_cl fun x hx => by
          rcases hx with (hK | hT) | hC
          · rcases Set.mem_iUnion₂.mp hK with ⟨t, htk, htK⟩
            exact Set.disjoint_left.mp ((BN t).hK_disj_other_W k htk.symm) htK ⟨x, rfl⟩
          · rcases Set.mem_iUnion.mp hT with ⟨t, htT⟩
            exact Set.disjoint_left.mp
              (s1n_parTorus_punctured_disj_whitney Qv (T_of t _) (BN t).G.hr_pos k) htT ⟨x, rfl⟩
          · rcases Set.mem_iUnion₂.mp hC with ⟨m, c, hc⟩
            rw [Qv.capSmooth_eq m c] at hc
            exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear m c) hc
              (Set.mem_iUnion.mpr ⟨k, ⟨x, rfl⟩⟩)
      -- Per-puncture bound `ρ_j j > 0`
      have hper_j (j : Fin Ck.g) : ∃ rj : ℝ, 0 < rj ∧
          (∀ (ht : plan.isTubed ⟨k, j⟩ = true), rj ≤ (BN ⟨⟨k, j⟩, ht⟩).G.ρ_max) ∧
          (∀ (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
            (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - Ck.u j‖ → ‖(p.2 : Euc 2)‖ ≤ rj →
            Wk.framing p ∉ (BN ⟨⟨k, j⟩, ht⟩).G.K_neck) ∧
          (∀ (ht : plan.isTubed ⟨k, j⟩ = true) (q v : Euc 2),
            ‖q‖ ≤ 3 / 8 → ‖v‖ ≤ rj →
            (T_of ⟨⟨k, j⟩, ht⟩ (BN ⟨⟨k, j⟩, ht⟩).G.sgnV1).torusMap
              (torusChordMap (euc2ProdToEuc4 (q, v))) ∉
              ⋃ (t' : TIdx) (_ : t' ≠ ⟨⟨k, j⟩, ht⟩), (BN t').G.K_neck) ∧
          (plan.isTubed ⟨k, j⟩ = false → ∀ (p : StandardHandle),
            ‖(p.1 : Euc 2) - Ck.u j‖ ≤ (δ k).1 j → ‖(p.2 : Euc 2)‖ ≤ rj →
            Wk.framing p ∉ Z_neck) := by
        by_cases ht : plan.isTubed ⟨k, j⟩ = true
        · let t : TIdx := ⟨⟨k, j⟩, ht⟩
          -- (d) own `W_k` far from `u j` avoids `K_neck t`
          let Xd : Set ClosedD2 := {x : ClosedD2 | (BN t).r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖}
          have : CompactSpace Xd := isCompact_iff_compactSpace.mp
            (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
          let Fd : C(Xd × ClosedD2, M) :=
            ⟨fun p => Wk.framing (p.1.1, p.2),
              Wk.framing.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
          obtain ⟨ρd, hρd_pos, hρd_ok⟩ := swarm_guide_normal_thinning_avoids_closed Fd
            (BN t).G.hK_compact.isClosed fun x hx =>
              Set.disjoint_left.mp (BN t).hK_disj_own_W_far hx ⟨x.1, x.2, rfl⟩
          -- (f) `T_of t` mid-collar avoids `K_neck t'` (`t' ≠ t`)
          let Xf : Set (Euc 2) := Metric.closedBall 0 (3 / 8)
          have : CompactSpace Xf := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          let Ff : C(Xf × ClosedD2, M) :=
            ⟨fun p => (T_of t (BN t).G.sgnV1).torusMap (torusChordMap (euc2ProdToEuc4 (p.1.1, p.2.1))), by
              refine (T_of t _).htor_cd.continuousOn.comp_continuous ?_ fun p => ?_
              · refine contDiffOn_torusChordMap.continuousOn.comp_continuous ?_ fun p => ?_
                · exact euc2ProdToEuc4CLM.continuous.comp
                    ((continuous_subtype_val.comp continuous_fst).prodMk
                      (continuous_subtype_val.comp continuous_snd))
                · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 2
                  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  linarith [mem_closedBall_zero_iff.mp p.1.2]
              · apply (T_of t _).htor_dom_full
                have hq : ‖p.1.1‖ ≤ 3 / 8 := mem_closedBall_zero_iff.mp p.1.2
                exact ⟨chordS1 (p.1.1 0), chordS1 (p.1.1 1), p.2.1,
                  norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans hq).trans (by norm_num)),
                  norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans hq).trans (by norm_num)),
                  mem_closedBall_zero_iff.mp p.2.2, by unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩⟩
          obtain ⟨ρf, hρf_pos, hρf_ok⟩ := swarm_guide_normal_thinning_avoids_closed Ff
            (hZK_sub_cl (fun t' => t' ≠ t)) fun q hqK => by
              rcases Set.mem_iUnion₂.mp hqK with ⟨t', ht'ne, ht'K⟩
              have hqn : ‖q.1‖ ≤ 3 / 8 := mem_closedBall_zero_iff.mp q.2
              have hθ : ‖chordS1 (q.1 0)‖ = 1 :=
                norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 0).trans hqn).trans (by norm_num))
              have hφ : ‖chordS1 (q.1 1)‖ = 1 :=
                norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 1).trans hqn).trans (by norm_num))
              have hflip0 : Ff (q, ⟨0, mem_closedBall_self zero_le_one⟩) =
                  (T_of t false).torusMap (torusChordMap (euc2ProdToEuc4 (q.1, 0))) := by
                change (T_of t (BN t).G.sgnV1).torusMap (torusThickMap _ _ 0) =
                  (T_of t false).torusMap (torusThickMap _ _ 0)
                have hfl := swarmLiftParTorus_flip_eq Qv hLift (lOf t) (BN t).G.sgnV1
                  (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
                  hθ hφ (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
                rw [s1n_tgReflY2D_zero] at hfl
                exact hfl.symm
              rw [hflip0] at ht'K
              by_cases hl : lOf t = lOf t'
              · have hr_ne : (hl ▸ rOf t : Fin (nFib (lOf t'))) ≠ rOf t' := fun hr =>
                  ht'ne (((s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf t)).trans
                    (heFib_rOf t)).symm.trans (by rw [hr]; exact heFib_rOf t')).symm
                have hmemL : mkOtherEntry (lOf t') (hl ▸ rOf t) ∈ otherT t' :=
                  List.mem_map.mpr ⟨hl ▸ rOf t, List.mem_filter.mpr
                    ⟨List.mem_finRange _, decide_eq_true hr_ne⟩, rfl⟩
                have hcast_pt : (T_of t false).torusMap (torusChordMap (euc2ProdToEuc4 (q.1, 0))) =
                    (mkOtherEntry (lOf t') (hl ▸ rOf t)).2.2.2.2.2.1.torusMap
                      (torusChordMap (euc2ProdToEuc4 (q.1, 0))) :=
                  (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.1.torusMap
                    (torusChordMap (euc2ProdToEuc4 (q.1, 0)))) hl (rOf t)).symm
                rw [hcast_pt] at ht'K
                exact Set.disjoint_left.mp ((BN t').hK_disj_other_coreChord _ hmemL) ht'K
                  ⟨_, ⟨euc2ProdToEuc4 (q.1, 0),
                    ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hqn,
                     by rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩, rfl⟩
              · exact Set.disjoint_left.mp ((BN t').hK_disj_foreign_tor (lOf t) hl) ht'K
                  ((T_of t false).subset_body_union_puncture
                    ⟨_, ⟨chordS1 (q.1 0), chordS1 (q.1 1), 0, hθ, hφ, by simp, rfl⟩, rfl⟩)
          let rj : ℝ := min (min (BN t).G.ρ_max (ρd / 2)) (min (ρf / 2) 1)
          have hrj : 0 < rj := lt_min (lt_min (BN t).G.hρ_pos (half_pos hρd_pos))
            (lt_min (half_pos hρf_pos) zero_lt_one)
          refine ⟨rj, hrj, fun _ => (min_le_left _ _).trans (min_le_left _ _),
            fun _ p hp hv => hρd_ok ⟨p.1, hp⟩ p.2 (hv.trans_lt
              (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith))),
            fun _ q v hq hv => hρf_ok ⟨q, mem_closedBall_zero_iff.mpr hq⟩
              ⟨v, mem_closedBall_zero_iff.mpr (hv.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
              (hv.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith))),
            fun hf => (Bool.false_ne_true (hf.symm.trans ht)).elim⟩
        · have hf : plan.isTubed ⟨k, j⟩ = false := Bool.eq_false_iff.mpr ht
          let Xh : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - Ck.u j‖ ≤ (δ k).1 j}
          have : CompactSpace Xh := isCompact_iff_compactSpace.mp
            (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
          let Fh : C(Xh × ClosedD2, M) :=
            ⟨fun p => Wk.framing (p.1.1, p.2),
              Wk.framing.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
          obtain ⟨ρh, hρh_pos, hρh_ok⟩ := swarm_guide_normal_thinning_avoids_closed Fh hZ_closed
            fun x => by
              have hx2 : ‖(x.1 : Euc 2) - Ck.u j‖ ≤ (δ k).1 j := x.2
              have hxn : ‖(x.1 : Euc 2)‖ < 1 / 2 := by
                have htri : ‖(x.1 : Euc 2)‖ ≤ ‖Ck.u j‖ + ‖(x.1 : Euc 2) - Ck.u j‖ := by
                  calc ‖(x.1 : Euc 2)‖ = ‖Ck.u j + ((x.1 : Euc 2) - Ck.u j)‖ := by abel_nf
                    _ ≤ ‖Ck.u j‖ + ‖(x.1 : Euc 2) - Ck.u j‖ := norm_add_le _ _
                linarith [hx2, Ck.size_half (δ k) j]
              have hnoq : Wk.core x.1 ≠ Qv.Q.q k := fun hq => by
                linarith [Ck.private_hit_clear x.1 hq j, hx2, ((δ k).2 j).2]
              exact hZ_clear k x.1 hxn hnoq (fun he => by
                have hh := hExcl_rad k j
                rw [he] at hx2
                exact (not_le_of_gt hh) (hx2.trans ((δ k).2 j).2))
          refine ⟨ρh / 2, half_pos hρh_pos, fun h => (ht h).elim, fun h => (ht h).elim,
            fun h => (ht h).elim, fun _ p hp hv => hρh_ok ⟨p.1, hp⟩ p.2 (by linarith)⟩
      choose rj hrj_pos hrj_rmax hrj_d hrj_f hrj_h using hper_j
      have hne : (Finset.univ : Finset (Fin Ck.g)).Nonempty :=
        ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Ck.hg⟩, Finset.mem_univ _⟩
      let rMin : ℝ := Finset.univ.inf' hne rj
      have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff hne).mpr fun j _ => hrj_pos j
      let ρVal : ℝ := min (min (B.base k).ρmax (ρ_g / 2)) rMin
      have hρVal_pos : 0 < ρVal := lt_min (lt_min (B.base k).ρmax_pos (half_pos hρg_pos)) hrMin_pos
      have hρVal_le_max : ρVal ≤ (B.base k).ρmax := (min_le_left _ _).trans (min_le_left _ _)
      have hρVal_lt_g : ρVal < ρ_g :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      have hρVal_le_j : ∀ j, ρVal ≤ rj j := fun j =>
        (min_le_right _ _).trans (Finset.inf'_le rj (Finset.mem_univ j))
      exact ⟨⟨ρVal, hρVal_pos, hρVal_le_max⟩,
        fun j ht => (hρVal_le_j j).trans (hrj_rmax j ht),
        fun p _ hv => hρg_ok p.1 p.2 (hv.trans_lt hρVal_lt_g),
        fun j ht p _ hp hv => hrj_d j ht p hp (hv.trans (hρVal_le_j j)),
        fun j ht q v hq hv => hrj_f j ht q v hq (hv.trans (hρVal_le_j j)),
        fun j hf p hp hv => hrj_h j hf p hp (hv.trans (hρVal_le_j j))⟩
    choose ρ' hρ'_rmax hρ'_glob hρ'_ownFar hρ'_mid hρ'_keptZ using hρ_ex
    have hρ'_le1 : ∀ k, (ρ' k).1 ≤ 1 := fun k => (ρ' k).2.2.trans (B.base k).ρmax_le
    -- Helper: kept puncture local fills via `exists_swarm_local_puncture_fill`!
    let VkOf (k : Qv.Q.S.κ) : Set Euc4 := Classical.choose (hKept k (ρ' k)).2.2
    have hVk_spec (k : Qv.Q.S.κ) := Classical.choose_spec (hKept k (ρ' k)).2.2
    let Vkj (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) : Set Euc4 :=
      VkOf k ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
        ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
          (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖}
    have hVkj_open (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) : IsOpen (Vkj k j) := by
      refine IsOpen.inter (s := VkOf k) (hVk_spec k).1 (IsOpen.inter
        (s := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1})
        (t := {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
          (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖})
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const) ?_)
      have hEq : {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
          (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖} =
          ⋂ l : {l : Fin (swarmS1Choice Qv k).g // l ≠ j},
            {z : Euc4 | (δ k).1 l.1 < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l.1‖} := by
        ext z; simp
      change IsOpen {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
          (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖}
      rw [hEq]
      exact isOpen_iInter_of_finite fun l =>
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
    have hball_sub_kept : ∀ (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g),
        plan.isTubed ⟨k, j⟩ = false →
        {p : StandardHandle | ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j} ⊆
          swarmS1KeptDom Qv plan δ k := by
      intro k j hf p hp j' hj'
      change ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j at hp
      have hne : j' ≠ j := fun h => by rw [h, hf] at hj'; exact Bool.false_ne_true hj'
      have hgap : (δ k).1 j + (δ k).1 j' < ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖ :=
        (swarmS1Choice Qv k).size_gap (δ k) hne.symm
      have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖ ≤
          ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j'‖ := by
        calc ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖
            = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j')‖ := by abel_nf
          _ ≤ ‖(swarmS1Choice Qv k).u j - p.1.1‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j'‖ := norm_add_le _ _
          _ = ‖p.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j'‖ := by rw [norm_sub_rev]
      linarith
    have hfill_ex (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (hf : plan.isTubed ⟨k, j⟩ = false) :
        Nonempty (SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F')
          ((B.base k).F (ρ' k)) (Vkj k j) ((swarmS1Choice Qv k).u j) ((δ k).1 j)
          ((swarmS1Choice Qv k).size_pos (δ k) j) ((swarmS1Choice Qv k).size_in (δ k) j)) := by
      refine exists_swarm_local_puncture_fill (hVkj_open k j)
        ((hVk_spec k).2.1.mono Set.inter_subset_left)
        (fun z hz => (hVk_spec k).2.2.1 z hz.1)
        ((hVk_spec k).2.2.2.1.mono Set.inter_subset_left)
        ((swarmS1Choice Qv k).size_pos (δ k) j) ((swarmS1Choice Qv k).size_in (δ k) j)
        ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
        refine ⟨(hVk_spec k).2.2.2.2 ⟨p, hball_sub_kept k j hf hp, rfl⟩, ?_, ?_⟩
        · rw [euc4ToEuc2Prod_handleToEuc4]
          have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ := by
            calc ‖(p.1 : Euc 2)‖ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
              _ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := norm_add_le _ _
          linarith [hp', (swarmS1Choice Qv k).size_in (δ k) j]
        · intro l hlj
          rw [euc4ToEuc2Prod_handleToEuc4]
          have hgap : (δ k).1 j + (δ k).1 l < ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
            (swarmS1Choice Qv k).size_gap (δ k) hlj.symm
          have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
              ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
            calc ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖
                = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
              _ ≤ ‖(swarmS1Choice Qv k).u j - p.1.1‖ + ‖p.1.1 - (swarmS1Choice Qv k).u l‖ := norm_add_le _ _
              _ = ‖p.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u l‖ := by rw [norm_sub_rev]
          linarith [hp', hgap, htri]
      · exact (B.N_clear k).mono_left
          ((Set.image_mono (Set.image_mono (hball_sub_kept k j hf))).trans
            ((hKept k (ρ' k)).2.1.trans interior_subset))
    let fillOf (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (hf : plan.isTubed ⟨k, j⟩ = false) :=
      Classical.choice (hfill_ex k j hf)
    -- Helper: sharp subset of a tubed `torusMap` into `K_neck ∪ T_of '' s1nParPuncSet r`
    have htub_sub : ∀ (t : TIdx),
        (BN t).G.torusMap (ρ' t.1.1).1 '' modelPuncturedTorus4D ⊆
          (BN t).G.K_neck ∪ (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r := fun t => by
      have hsh := (BN t).G.himg_sub_sharp (ρ' t.1.1).2.1 (hρ'_rmax t.1.1 t.1.2 t.2)
      refine hsh.trans ?_
      rintro y ((hK | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · exact Or.inl hK
      · exact Or.inr ⟨w, s1n_parPuncSet_mono (BN t).G.hr_pos.le
          ((BN t).G.hr_le_16.trans (by norm_num)) hw, rfl⟩
      · exact Or.inr ⟨w, s1n_parTorus_mid_sub_parPuncSet (BN t).G.hr_pos.le (hρ'_le1 t.1.1) hw, rfl⟩
    -- Helper: pairwise disjointness of ANY two distinct tubed torus images (same OR different `k`!)
    have htub_pw : ∀ (t₁ t₂ : TIdx), t₁ ≠ t₂ →
        Disjoint ((BN t₁).G.torusMap (ρ' t₁.1.1).1 '' modelPuncturedTorus4D)
          ((BN t₂).G.torusMap (ρ' t₂.1.1).1 '' modelPuncturedTorus4D) := fun t₁ t₂ hne => by
      have hK_vs_T : ∀ (a b : TIdx), a ≠ b →
          Disjoint (BN a).G.K_neck
            ((T_of b (BN b).G.sgnV1).torusMap '' s1nParPuncSet (3 / 8) ∪
             (T_of b (BN b).G.sgnV1).torusMap '' (torusChordMap '' {w : Euc4 |
               (BN b).G.r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
               ‖(euc4ToEuc2Prod w).2‖ ≤ (ρ' b.1.1).1})) := fun a b hab => by
        refine Disjoint.union_right ?_ ?_
        · by_cases hl : lOf b = lOf a
          · have hr_ne : (hl ▸ rOf b : Fin (nFib (lOf a))) ≠ rOf a := fun hr =>
              hab (((s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf b)).trans
                (heFib_rOf b)).symm.trans (by rw [hr]; exact heFib_rOf a)).symm
            have hmemL : mkOtherEntry (lOf a) (hl ▸ rOf b) ∈ otherT a :=
              List.mem_map.mpr ⟨hl ▸ rOf b, List.mem_filter.mpr
                ⟨List.mem_finRange _, decide_eq_true hr_ne⟩, rfl⟩
            have hd := (BN a).hK_disj_other_far _ hmemL
            cases hs : (BN b).G.sgnV1
            · have heq : (T_of b false).torusMap =
                  (mkOtherEntry (lOf a) (hl ▸ rOf b)).2.2.2.2.2.1.torusMap :=
                (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.1.torusMap) hl (rOf b)).symm
              rw [heq]; exact hd.1
            · have heq : (T_of b true).torusMap =
                  (mkOtherEntry (lOf a) (hl ▸ rOf b)).2.2.2.2.2.2.torusMap :=
                (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.2.torusMap) hl (rOf b)).symm
              rw [heq]; exact hd.2
          · exact ((BN a).hK_disj_foreign_tor (lOf b) hl).mono_right
              ((Set.image_mono Set.inter_subset_left).trans (T_of b _).subset_body_union_puncture)
        · rw [Set.disjoint_left]
          rintro y hyK ⟨_, ⟨w, ⟨_, hqhi, hvle⟩, rfl⟩, rfl⟩
          have hw_eq : w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) :=
            (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
          rw [hw_eq] at hyK
          exact hρ'_mid b.1.1 b.1.2 b.2 _ _ hqhi hvle (Set.mem_iUnion₂.mpr ⟨a, hab, hyK⟩)
      have hT_vs_T : Disjoint ((T_of t₁ (BN t₁).G.sgnV1).torusMap '' swarmFullThickTorus4D)
          ((T_of t₂ (BN t₂).G.sgnV1).torusMap '' swarmFullThickTorus4D) := by
        let sFn : ∀ l, Fin (nFib l) → Bool := fun l r => (BN (eFib l r).1).G.sgnV1
        have hne_sig : (⟨lOf t₁, rOf t₁⟩ : Σ l, Fin (nFib l)) ≠ ⟨lOf t₂, rOf t₂⟩ := fun h =>
          hne ((heFib_rOf t₁).symm.trans
            ((congrArg (fun p : Σ l, Fin (nFib l) => (eFib p.1 p.2).1) h).trans (heFib_rOf t₂)))
        have hd := hPar_pw sFn hne_sig
        dsimp only at hd
        have hs1 : sFn (lOf t₁) (rOf t₁) = (BN t₁).G.sgnV1 := by
          dsimp only [sFn]; rw [heFib_rOf t₁]
        have hs2 : sFn (lOf t₂) (rOf t₂) = (BN t₂).G.sgnV1 := by
          dsimp only [sFn]; rw [heFib_rOf t₂]
        rw [hs1, hs2] at hd
        exact hd
      have hsh1 := (BN t₁).G.himg_sub_sharp (ρ' t₁.1.1).2.1 (hρ'_rmax t₁.1.1 t₁.1.2 t₁.2)
      have hsh2 := (BN t₂).G.himg_sub_sharp (ρ' t₂.1.1).2.1 (hρ'_rmax t₂.1.1 t₂.1.2 t₂.2)
      rw [Set.disjoint_left]
      intro y hy1 hy2
      rcases hsh1 hy1 with (h1K | h1T) | h1M <;> rcases hsh2 hy2 with (h2K | h2T) | h2M
      · exact Set.disjoint_left.mp (hV_pw hne)
          (interior_subset ((BN t₁).hK_sub_V h1K)) (interior_subset ((BN t₂).hK_sub_V h2K))
      · exact Set.disjoint_left.mp (hK_vs_T t₁ t₂ hne) h1K (Or.inl h2T)
      · exact Set.disjoint_left.mp (hK_vs_T t₁ t₂ hne) h1K (Or.inr h2M)
      · exact Set.disjoint_left.mp (hK_vs_T t₂ t₁ hne.symm) h2K (Or.inl h1T)
      · exact Set.disjoint_left.mp hT_vs_T
          (Set.image_mono Set.inter_subset_left h1T) (Set.image_mono Set.inter_subset_left h2T)
      · exact Set.disjoint_left.mp hT_vs_T (Set.image_mono Set.inter_subset_left h1T)
          ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₂).G.hr_pos.le (hρ'_le1 t₂.1.1)).trans
            Set.inter_subset_left)) h2M)
      · exact Set.disjoint_left.mp (hK_vs_T t₂ t₁ hne.symm) h2K (Or.inr h1M)
      · exact Set.disjoint_left.mp hT_vs_T
          ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₁).G.hr_pos.le (hρ'_le1 t₁.1.1)).trans
            Set.inter_subset_left)) h1M)
          (Set.image_mono Set.inter_subset_left h2T)
      · exact Set.disjoint_left.mp hT_vs_T
          ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₁).G.hr_pos.le (hρ'_le1 t₁.1.1)).trans
            Set.inter_subset_left)) h1M)
          ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₂).G.hr_pos.le (hρ'_le1 t₂.1.1)).trans
            Set.inter_subset_left)) h2M)
    -- Helper: any `p : StandardHandle` on label `m` avoids `tubed t` when `m ≠ t.1.1`
    have hbase_disj_foreign_tub : ∀ (m : Qv.Q.S.κ) (t : TIdx), m ≠ t.1.1 →
        ∀ (p : StandardHandle),
          (B.base m).F (ρ' m) (handleToEuc4 p) ∉
            (BN t).G.torusMap (ρ' t.1.1).1 '' modelPuncturedTorus4D := fun m t hmt p hmem => by
      rcases htub_sub t hmem with hK | hT
      · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a m
        · rw [show (B.base m).F (ρ' m) = (Qv.Q.S.whitney m).extMap ∘ preparedThinMap (ρ' m).1 (B.a m) from rfl,
            s1n_thin_lt_band (ρ' m).2.1 (hρ'_le1 m) (B.a_room m).2 p hlt] at hK
          have hvn : ‖(ρ' m).1 • (p.2 : Euc 2)‖ ≤ (ρ' m).1 := by
            rw [norm_smul, Real.norm_of_nonneg (ρ' m).2.1.le]
            exact mul_le_of_le_one_right (ρ' m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
          exact hρ'_glob m (p.1, ⟨(ρ' m).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 m))⟩)
            hlt.le hvn (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨t, hmt.symm, hK⟩)))
        · have hband_m := s1n_thin_ge_band (W := Qv.Q.S.whitney m) (ρ' m).2.1 (hρ'_le1 m) p (le_of_not_gt hlt)
          rcases hband_m with ⟨q, hq, hqEq⟩
          exact Set.disjoint_left.mp (hV_K t) (interior_subset ((BN t).hK_sub_V hK))
            (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, q, (hBa_ge m).trans hq, hqEq⟩)))
      · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a m
        · rw [show (B.base m).F (ρ' m) = (Qv.Q.S.whitney m).extMap ∘ preparedThinMap (ρ' m).1 (B.a m) from rfl,
            s1n_thin_lt_band (ρ' m).2.1 (hρ'_le1 m) (B.a_room m).2 p hlt] at hT
          have hvn : ‖(ρ' m).1 • (p.2 : Euc 2)‖ ≤ (ρ' m).1 := by
            rw [norm_smul, Real.norm_of_nonneg (ρ' m).2.1.le]
            exact mul_le_of_le_one_right (ρ' m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
          exact hρ'_glob m (p.1, ⟨(ρ' m).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 m))⟩)
            hlt.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hT⟩)))
        · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney m) (ρ' m).2.1 (hρ'_le1 m) p (le_of_not_gt hlt)
            with ⟨q, hq, hqEq⟩
          exact Set.disjoint_left.mp (hab_tor m (lOf t)) ⟨q, (hBa_ge m).trans hq, hqEq⟩
            ((T_of t _).subset_body_union_puncture (Set.image_mono Set.inter_subset_left hT))
    -- Helper: any `p` on label `k` with `r_H / 2 ≤ ‖p.1 - u j‖` avoids own tubed `t = ⟨⟨k, j⟩, ht⟩`
    have hbase_far_disj_own_tub : ∀ (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g)
        (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
        (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ →
        (B.base k).F (ρ' k) (handleToEuc4 p) ∉
          (BN ⟨⟨k, j⟩, ht⟩).G.torusMap (ρ' k).1 '' modelPuncturedTorus4D := fun k j ht p hfar hmem => by
      let t : TIdx := ⟨⟨k, j⟩, ht⟩
      rcases htub_sub t hmem with hK | hT
      · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
        · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
            s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hK
          have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
            rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
            exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
          exact hρ'_ownFar k j ht
            (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
            hlt.le hfar hvn hK
        · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt)
            with ⟨q, hq, hqEq⟩
          exact Set.disjoint_left.mp (hV_K t) (interior_subset ((BN t).hK_sub_V hK))
            (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, q, (hBa_ge k).trans hq, hqEq⟩)))
      · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
        · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
            s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hT
          have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
            rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
            exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
          exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
            hlt.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hT⟩)))
        · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt)
            with ⟨q, hq, hqEq⟩
          exact Set.disjoint_left.mp (hab_tor k (lOf t)) ⟨q, (hBa_ge k).trans hq, hqEq⟩
            ((T_of t _).subset_body_union_puncture (Set.image_mono Set.inter_subset_left hT))
  ))

end SwarmV5
end Poincare4DModern.Core




