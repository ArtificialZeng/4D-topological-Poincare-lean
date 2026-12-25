import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_43_ProtectedRawThinning4D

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

/- Native Stage-1 proof fragment 3: the protected selection is verified in module 46. -/
set_option hygiene false in
macro "cdx24P2_raw_stage_3" : tactic => `(tactic| (
    -- Step 11: Assemble `tPieces k : P1ATorusChartPieces_piece_v5` and `S1 : SwarmTorusStage1NeckHandoff`!
    let tPieces (k : Qv.Q.S.κ) : P1ATorusChartPieces_piece_v5 (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) :=
      { torusMap := fun j =>
          if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.torusMap (ρ' k).1
          else (fillOf k j (Bool.eq_false_iff.mpr h)).torusMap
        torusOpenDom := fun j =>
          if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.torusOpenDom (ρ' k).1
          else (fillOf k j (Bool.eq_false_iff.mpr h)).torusOpenDom
        htor_open := fun j => by
          split_ifs with h
          · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_open (ρ' k).2.1 (hρ'_rmax k j h)
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_open
        htor_cd := fun j => by
          split_ifs with h
          · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_cd (ρ' k).2.1 (hρ'_rmax k j h)
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_cd
        htor_bij := fun j => by
          split_ifs with h
          · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_bij (ρ' k).2.1 (hρ'_rmax k j h)
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_bij
        htor_dom := fun j => by
          split_ifs with h
          · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_dom (ρ' k).2.1 (hρ'_rmax k j h)
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_dom
        htor_inj := fun j => by
          split_ifs with h
          · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_inj (ρ' k).2.1 (hρ'_rmax k j h)
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_inj
        htor_pw := fun j₁ j₂ hne => by
          dsimp only
          by_cases h1 : plan.isTubed ⟨k, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨k, j₂⟩ = true
          · rw [dite_eq_left h1, dite_eq_left h2]
            exact htub_pw ⟨⟨k, j₁⟩, h1⟩ ⟨⟨k, j₂⟩, h2⟩ (fun he => hne (by cases he; rfl))
          · rw [dite_eq_left h1, dite_eq_right h2]
            refine Set.disjoint_right.mpr fun y hy2 hy1 => ?_
            rcases (fillOf k j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ ≤ (δ k).1 j₂ := hp
            have hfar : (BN ⟨⟨k, j₁⟩, h1⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ := by
              have hgap : (swarmS1Choice Qv k).radiusMax j₂ + (swarmS1Choice Qv k).radiusMax j₁ <
                  ‖(swarmS1Choice Qv k).u j₂ - (swarmS1Choice Qv k).u j₁‖ :=
                (swarmS1Choice Qv k).gap hne.symm
              have htri : ‖(swarmS1Choice Qv k).u j₂ - (swarmS1Choice Qv k).u j₁‖ ≤
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ +
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ := by
                calc _ = ‖((swarmS1Choice Qv k).u j₂ - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j₁)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
                  _ = _ := by rw [norm_sub_rev]
              linarith [hp', hgap, htri, ((δ k).2 j₂).2, (BN ⟨⟨k, j₁⟩, h1⟩).hrH_le_rad, (BN ⟨⟨k, j₁⟩, h1⟩).hrH_pos]
            exact hbase_far_disj_own_tub k j₁ h1 p hfar hy1
          · rw [dite_eq_right h1, dite_eq_left h2]
            refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
            rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ ≤ (δ k).1 j₁ := hp
            have hfar : (BN ⟨⟨k, j₂⟩, h2⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
              have hgap : (swarmS1Choice Qv k).radiusMax j₁ + (swarmS1Choice Qv k).radiusMax j₂ <
                  ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ :=
                (swarmS1Choice Qv k).gap hne
              have htri : ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ ≤
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ +
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
                calc _ = ‖((swarmS1Choice Qv k).u j₁ - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j₂)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
                  _ = _ := by rw [norm_sub_rev]
              linarith [hp', hgap, htri, ((δ k).2 j₁).2, (BN ⟨⟨k, j₂⟩, h2⟩).hrH_le_rad, (BN ⟨⟨k, j₂⟩, h2⟩).hrH_pos]
            exact hbase_far_disj_own_tub k j₂ h2 p hfar hy2
          · rw [dite_eq_right h1, dite_eq_right h2]
            refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
            rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩
            rcases (fillOf k j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
            have hp_eq := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
              ⟨p₁, hball_sub_kept k j₁ (Bool.eq_false_iff.mpr h1) hp₁, rfl⟩
              ⟨p₂, hball_sub_kept k j₂ (Bool.eq_false_iff.mpr h2) hp₂, rfl⟩ hEq.symm)
            rw [← hp_eq] at hp₂
            have hp1' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ ≤ (δ k).1 j₁ := hp₁
            have hp2' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ ≤ (δ k).1 j₂ := hp₂
            have hgap : (δ k).1 j₁ + (δ k).1 j₂ <
                ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ :=
              (swarmS1Choice Qv k).size_gap (δ k) hne
            have htri : ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ ≤
                ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ +
                ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
              calc _ = ‖((swarmS1Choice Qv k).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u j₂)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp1', hp2', hgap, htri]
        htor_K := fun j => by
          dsimp only; split_ifs with h
          · refine (Disjoint.union_left
              ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
                (Set.subset_union_left.trans (Set.subset_union_left.trans
                  (Set.subset_union_left.trans Set.subset_union_left))))
              (T_of ⟨⟨k, j⟩, h⟩ _).disjoint_obstacle).mono_left
              ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_K
        seamParam := fun j =>
          if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.seamParam
          else (fillOf k j (Bool.eq_false_iff.mpr h)).seamParam
        hseam_glue := fun j p => by
          dsimp only; split_ifs with h
          · have hδ_eq : (δ k).1 j = (BN ⟨⟨k, j⟩, h⟩).G.r := by dsimp only [δ]; rw [dite_eq_left h]
            have hlt_a : ‖(swarmS1Choice Qv k).u j + (δ k).1 j • (p.1.1 : Euc 2)‖ < B.a k := by
              have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • (p.1.1 : Euc 2))
              rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                mem_sphere_zero_iff_norm.mp p.2, mul_one] at htri
              linarith [htri, ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
            have hp_u_mem : (swarmS1Choice Qv k).u j + (δ k).1 j • (p.1.1 : Euc 2) ∈ ClosedD2 :=
              mem_closedBall_zero_iff.mpr (hlt_a.le.trans (by linarith [(B.a_room k).2]))
            have hp_v_mem : (ρ' k).1 • (p.1.2 : Euc 2) ∈ ClosedD2 :=
              mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                exact (mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.1.2.2)).trans
                  (hρ'_le1 k))
            have hlhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
              (B.a_room k).2 (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • p.1.1.1, hp_u_mem⟩, p.1.2) hlt_a
            change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 _) = _
            rw [hlhs, ← (Qv.Q.S.whitney k).extMap_eq]
            have hadd : handleToEuc4 (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • p.1.1.1, hp_u_mem⟩,
                ⟨(ρ' k).1 • p.1.2.1, hp_v_mem⟩) =
                euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                euc2ProdToEuc4 ((BN ⟨⟨k, j⟩, h⟩).G.r • p.1.1.1, (ρ' k).1 • p.1.2.1) := by
              ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hδ_eq]
            rw [hadd]
            exact (BN ⟨⟨k, j⟩, h⟩).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) p
          · exact (fillOf k j (Bool.eq_false_iff.mpr h)).hseam_glue p
        hbase_inter_torus := fun j => by
          ext y; constructor
          · rintro ⟨⟨_, ⟨p, hpR, rfl⟩, rfl⟩, hyT⟩
            dsimp only at hyT
            split_ifs at hyT with h
            · let t : TIdx := ⟨⟨k, j⟩, h⟩
              have hδ_eq : (δ k).1 j = (BN t).G.r := by dsimp only [δ]; rw [dite_eq_left h]
              by_cases hfar : (BN t).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖
              · exact (hbase_far_disj_own_tub k j h p hfar hyT).elim
              · push Not at hfar
                have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
                  have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ +
                      ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ := by
                    calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                      _ ≤ _ := norm_add_le _ _
                  linarith [hfar, (BN t).hrH_le_rad, (BN t).hrH_pos, hRg_u k j, hab_gt_Rg k, hBa_ge k]
                rcases hyT with ⟨z, hz, hzEq⟩
                by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
                · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, _⟩, rfl⟩
                  have hv := mem_closedBall_zero_iff.mp v.2
                  obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open
                    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
                    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
                    (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
                  have hsq := torusChordInv_fst_norm_sq h1.1; rw [k1, k2] at hsq
                  have hqge : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
                    have h16 : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
                    nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
                  rcases eq_or_lt_of_le hqge with hqeq | hqgt
                  · have hbdry : (θ, φ) ∈ torusPuncturedBdry := by
                      change ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16
                      rw [← hsq, ← hqeq]; norm_num
                    let s : BoundaryS1 := (BN t).G.seamParam.symm ⟨(θ, φ), hbdry⟩
                    have hss := (BN t).G.seamParam.apply_symm_apply ⟨(θ, φ), hbdry⟩
                    let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr
                      (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
                    let qH : StandardHandle :=
                      (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • s.1, by
                        rw [mem_closedBall_zero_iff]
                        have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • s.1)
                        rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                          mem_sphere_zero_iff_norm.mp s.2, mul_one] at htri
                        linarith [htri, (swarmS1Choice Qv k).size_in (δ k) j]⟩, v)
                    refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
                    · change ‖(swarmS1Choice Qv k).u j + (δ k).1 j • s.1 - (swarmS1Choice Qv k).u j‖ = (δ k).1 j
                      rw [add_sub_cancel_left, norm_smul,
                        Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                        mem_sphere_zero_iff_norm.mp s.2, mul_one]
                    · have hlt_q : ‖(qH.1 : Euc 2)‖ < B.a k := by
                        have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • s.1)
                        rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                          mem_sphere_zero_iff_norm.mp s.2, mul_one] at htri
                        linarith [htri, ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
                      have hgl := (BN t).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) ar
                      have hq_lhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                        (B.a_room k).2 qH hlt_q
                      have hv_mem : (ρ' k).1 • (v : Euc 2) ∈ ClosedD2 :=
                        mem_closedBall_zero_iff.mpr (by
                          rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                          exact (mul_le_of_le_one_right (ρ' k).2.1.le
                            (mem_closedBall_zero_iff.mp v.2)).trans (hρ'_le1 k))
                      have hadd : handleToEuc4 (qH.1, ⟨(ρ' k).1 • v.1, hv_mem⟩) =
                          euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                          euc2ProdToEuc4 ((BN t).G.r • s.1, (ρ' k).1 • v.1) := by
                        dsimp only [qH]; ext i; fin_cases i <;>
                          simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hδ_eq]
                      change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 qH) = _
                      rw [hq_lhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
                      have hst : ((BN t).G.seamParam s).1.1.1 = θ.1 ∧ ((BN t).G.seamParam s).1.2.1 = φ.1 :=
                        ⟨congrArg (fun x : torusPuncturedBdry => x.1.1.1) hss,
                         congrArg (fun x : torusPuncturedBdry => x.1.2.1) hss⟩
                      calc (Qv.Q.S.whitney k).extMap _ =
                              (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) := by
                            simpa only [ar, hst.1, hst.2] using hgl
                        _ = _ := hzEq
                  · exfalso
                    have hp_lhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                      (B.a_room k).2 p hlt_a
                    have hpv_mem : (ρ' k).1 • (p.2 : Euc 2) ∈ ClosedD2 :=
                      mem_closedBall_zero_iff.mpr (by
                        rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                        exact (mul_le_of_le_one_right (ρ' k).2.1.le
                          (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 k))
                    have hadd : handleToEuc4 (p.1, ⟨(ρ' k).1 • p.2.1, hpv_mem⟩) =
                        euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                        euc2ProdToEuc4 (p.1.1 - (swarmS1Choice Qv k).u j, (ρ' k).1 • p.2.1) := by
                      ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4]
                    have hEq_s : (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) =
                        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                          euc2ProdToEuc4 (p.1.1 - (swarmS1Choice Qv k).u j, (ρ' k).1 • p.2.1)) := by
                      have hzEq' : (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) =
                          (B.base k).F (ρ' k) (handleToEuc4 p) := hzEq
                      rw [hzEq']; change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) _ = _
                      rw [hp_lhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
                    exact (BN t).G.hstart_local_disj (ρ' k).2.1 (hρ'_rmax k j h) _
                      ⟨((θ, φ), v), ⟨hθφ, Set.mem_univ _⟩, rfl⟩
                      ⟨h1.1, hqgt, h1.2.le⟩ (p.1.1 - (swarmS1Choice Qv k).u j) ((ρ' k).1 • p.2.1)
                      (hδ_eq ▸ hpR j) hfar.le
                      (by rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                          exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2))
                      hEq_s
                · exfalso
                  have hout := (BN t).G.houter_torus_sub (ρ' k).2.1 (hρ'_rmax k j h) z hz h1
                  change (BN t).G.torusMap (ρ' k).1 z = _ at hzEq
                  rw [hzEq] at hout
                  have hTmem : (B.base k).F (ρ' k) (handleToEuc4 p) ∈
                      (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r := by
                    rcases hout with ⟨w, hw, hwEq⟩ | ⟨w, hw, hwEq⟩
                    · exact ⟨w, s1n_parPuncSet_mono (BN t).G.hr_pos.le
                        ((BN t).G.hr_le_16.trans (by norm_num)) hw, hwEq⟩
                    · exact ⟨w, s1n_parTorus_mid_sub_parPuncSet (BN t).G.hr_pos.le (hρ'_le1 k) hw, hwEq⟩
                  rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
                    s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hTmem
                  have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
                    rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                    exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
                  exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
                    hlt_a.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hTmem⟩)))
            · rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hyT with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
              have hpq := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
                ⟨p, fun l _ => hpR l, rfl⟩
                ⟨q, hball_sub_kept k j (Bool.eq_false_iff.mpr h) hq, rfl⟩ hEq.symm)
              rw [← hpq] at hq
              exact ⟨handleToEuc4 p, ⟨p, le_antisymm hq (hpR j), rfl⟩, rfl⟩
          · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ = (δ k).1 j := hp
            refine ⟨⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩, ?_⟩
            · by_cases hlj : l = j
              · subst hlj; exact hp'.ge
              · have hgap : (δ k).1 j + (δ k).1 l <
                    ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
                  (swarmS1Choice Qv k).size_gap (δ k) (Ne.symm hlj)
                have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                    ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ +
                    ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
                  calc _ = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                    _ ≤ _ := norm_add_le _ _
                    _ = _ := by rw [norm_sub_rev]
                linarith [hp', hgap, htri]
            · let s : BoundaryS1 := ⟨((δ k).1 j)⁻¹ • (p.1.1 - (swarmS1Choice Qv k).u j), by
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
                  (inv_nonneg.mpr ((swarmS1Choice Qv k).size_pos (δ k) j).le), hp',
                  inv_mul_cancel₀ ((swarmS1Choice Qv k).size_pos (δ k) j).ne']⟩
              have hps : (swarmS1Choice Qv k).u j + (δ k).1 j • s.1 = p.1.1 := by
                dsimp only [s]; rw [smul_smul, mul_inv_cancel₀
                  ((swarmS1Choice Qv k).size_pos (δ k) j).ne', one_smul, add_sub_cancel]
              let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr
                (mem_sphere_zero_iff_norm.mp s.2).le⟩, p.2), s.2⟩
              dsimp only; split_ifs with h
              · have hδ_eq : (δ k).1 j = (BN ⟨⟨k, j⟩, h⟩).G.r := by dsimp only [δ]; rw [dite_eq_left h]
                have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
                  have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
                    calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                      _ ≤ _ := norm_add_le _ _
                  linarith [hp', ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
                let sp := (BN ⟨⟨k, j⟩, h⟩).G.seamParam s
                refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1,
                  ⟨(sp.1, p.2), ⟨sp.2.ge, Set.mem_univ _⟩, rfl⟩, ?_⟩
                have hgl := (BN ⟨⟨k, j⟩, h⟩).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) ar
                have hlhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                  (B.a_room k).2 p hlt_a
                have hpv_mem : (ρ' k).1 • (p.2 : Euc 2) ∈ ClosedD2 :=
                  mem_closedBall_zero_iff.mpr (by
                    rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                    exact (mul_le_of_le_one_right (ρ' k).2.1.le
                      (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 k))
                have hps0 : (swarmS1Choice Qv k).u j 0 + (δ k).1 j * s.1 0 = p.1.1 0 :=
                  by simpa using congrArg (fun u : Euc 2 => u 0) hps
                have hps1 : (swarmS1Choice Qv k).u j 1 + (δ k).1 j * s.1 1 = p.1.1 1 :=
                  by simpa using congrArg (fun u : Euc 2 => u 1) hps
                have hadd : handleToEuc4 (p.1, ⟨(ρ' k).1 • p.2.1, hpv_mem⟩) =
                    euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                    euc2ProdToEuc4 ((BN ⟨⟨k, j⟩, h⟩).G.r • s.1, (ρ' k).1 • p.2.1) := by
                  rw [← hδ_eq]; ext i; fin_cases i <;>
                    simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hps0, hps1]
                change (BN ⟨⟨k, j⟩, h⟩).G.torusMap (ρ' k).1 _ =
                  ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 p)
                rw [hlhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
                exact hgl.symm
              · let fl := fillOf k j (Bool.eq_false_iff.mpr h)
                let sp := fl.seamParam s
                refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1,
                  ⟨(sp.1, p.2), ⟨sp.2.ge, Set.mem_univ _⟩, rfl⟩, ?_⟩
                have hgl := fl.hseam_glue ar
                change fl.torusMap _ = (B.base k).F (ρ' k) (handleToEuc4 p)
                rw [← hgl]; congr 1; apply congrArg handleToEuc4
                exact Prod.ext (Subtype.ext hps) rfl
        hseam_open := fun j p hpr hpv => by
          dsimp only; split_ifs with h
          · let t : TIdx := ⟨⟨k, j⟩, h⟩
            have hδ_eq : (δ k).1 j = (BN t).G.r := by dsimp only [δ]; rw [dite_eq_left h]
            exact swarmS1_seam_open_of_outer_collar
              ((swarmS1Choice Qv k).size_pos (δ k)) ((swarmS1Choice Qv k).size_in (δ k))
              ((swarmS1Choice Qv k).size_gap (δ k))
              ((BN t).G.htor_open (ρ' k).2.1 (hρ'_rmax k j h))
              ((BN t).G.htor_cd (ρ' k).2.1 (hρ'_rmax k j h))
              ((BN t).G.htor_bij (ρ' k).2.1 (hρ'_rmax k j h))
              (b_q := (BN t).G.b_q) (j := j) (a_thr := B.a k)
              (by linarith [((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k])
              (fun q v hq1 hq2 hv => by
                obtain ⟨hdom, heq⟩ := (BN t).G.houter_collar (ρ' k).2.1 (hρ'_rmax k j h) q v hq1 hq2 hv
                refine ⟨hdom, fun hxa => ?_⟩
                rw [heq, hδ_eq]
                change (Qv.Q.S.whitney k).extMap _ =
                  (Qv.Q.S.whitney k).extMap (preparedThinMap (ρ' k).1 (B.a k) _)
                rw [preparedThinMap_product_eq_v3,
                  thinNormalScale_eq_rho (by linarith [(B.a_room k).2] : 2 * B.a k < 1)
                    (by rw [← hδ_eq]; linarith)]
                congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4, t])
              p hpr hpv
          · obtain ⟨W, hW_open, hpW, hW_sub⟩ := (fillOf k j (Bool.eq_false_iff.mpr h)).hseam_open_local p hpr hpv
            refine ⟨W, hW_open, hpW, hW_sub.trans ?_⟩
            rintro x ((⟨z, ⟨hzV, hzd, hzv⟩, rfl⟩ | hT) | hS)
            · left; left
              let q : StandardHandle :=
                (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzV.2.1.le⟩,
                 ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzv.le⟩)
              refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzV.2.1, mem_ball_zero_iff.mpr hzv⟩,
                fun l => by
                  by_cases hlj : l = j
                  · subst hlj; exact hzd
                  · exact hzV.2.2 l hlj⟩, rfl⟩, ?_⟩
              rw [show handleToEuc4 q = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
            · left; right; exact hT
            · right; exact hS }
    let kindPar (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (h : plan.isTubed ⟨k, j⟩ = true) :
        SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
        let t : TIdx := ⟨⟨k, j⟩, h⟩
        .parallelTorus (lOf t) (BN t).G.sgnV1 (αBand (lOf t) (rOf t)) (ρPar (lOf t))
          (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
          (fun p => by
            dsimp only [tPieces]; rw [dite_eq_left h]
            exact ((BN t).G.hbasisA_eq (ρ' k).2.1 (hρ'_rmax k j h) p).trans ((T_of t _).basisA_eq p))
          (fun p => by
            dsimp only [tPieces]; rw [dite_eq_left h]
            exact ((BN t).G.hbasisB_eq (ρ' k).2.1 (hρ'_rmax k j h) p).trans ((T_of t _).basisB_eq p))
    let kindLoc (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (h : ¬plan.isTubed ⟨k, j⟩ = true) :
        SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
        have hf : plan.isTubed ⟨k, j⟩ = false := Bool.eq_false_iff.mpr h
        .localFill (Vkj k j) (fillOf k j hf)
          (by change (if h' : plan.isTubed ⟨k, j⟩ = true then _ else _) = _; rw [dite_eq_right h])
          (by
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
            have hp := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
              ⟨p₁, hball_sub_kept k j hf hp₁.le, rfl⟩ ⟨p₂, fun l _ => hp₂ l, rfl⟩ hEq.symm)
            rw [← hp] at hp₂; linarith [hp₂ j])
          (fun l hlj => by
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ hyT
            change _ ∈ (if h' : plan.isTubed ⟨k, l⟩ = true then _ else _) '' _ at hyT
            split_ifs at hyT with hl
            · have hfar : (BN ⟨⟨k, l⟩, hl⟩).r_H / 2 ≤ ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
                have hgap : (swarmS1Choice Qv k).radiusMax j + (swarmS1Choice Qv k).radiusMax l <
                    ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
                  (swarmS1Choice Qv k).gap hlj.symm
                have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                    ‖p₁.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv k).u l‖ := by
                  calc _ = ‖((swarmS1Choice Qv k).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                    _ ≤ _ := norm_add_le _ _
                    _ = _ := by rw [norm_sub_rev]
                linarith [hp₁, hgap, htri, ((δ k).2 j).2, (BN ⟨⟨k, l⟩, hl⟩).hrH_le_rad, (BN ⟨⟨k, l⟩, hl⟩).hrH_pos]
              exact hbase_far_disj_own_tub k l hl p₁ hfar hyT
            · rcases (fillOf k l (Bool.eq_false_iff.mpr hl)).htor_sub hyT with ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
              have hp := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
                ⟨p₁, hball_sub_kept k j hf hp₁.le, rfl⟩
                ⟨p₂, hball_sub_kept k l (Bool.eq_false_iff.mpr hl) hp₂, rfl⟩ hEq.symm)
              rw [← hp] at hp₂
              have hp2' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ ≤ (δ k).1 l := hp₂
              have hgap : (δ k).1 j + (δ k).1 l <
                  ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
                (swarmS1Choice Qv k).size_gap (δ k) hlj.symm
              have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                  ‖p₁.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv k).u l‖ := by
                calc _ = ‖((swarmS1Choice Qv k).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
                  _ = _ := by rw [norm_sub_rev]
              linarith [hp₁, hp2', hgap, htri])
          (by
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, rfl⟩ hcol
            have hlt1 : ‖(p.1 : Euc 2)‖ < 1 := by
              have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
                calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
              linarith [hp, (swarmS1Choice Qv k).size_in (δ k) j]
            exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).1 p hlt1 hcol)
          (fun m hmk => by
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hcol
            exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).2 m hmk.symm p hcol)
          ((B.N_small k).mono ((Set.image_mono (Set.image_mono (by exact fun p hp =>
            hball_sub_kept k j hf hp.1.le))).trans ((hKept k (ρ' k)).2.1.trans interior_subset)))
    let kindFn (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) :
        SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
      dite (plan.isTubed ⟨k, j⟩ = true) (kindPar k j) (kindLoc k j)
  ))

end SwarmV5
end Poincare4DModern.Core



