/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1BaseCapPushA3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6_NativeCollarAndDockClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam D: 3-Way `D_1` Core Classification & Unmoved/Cross-Cap Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private flipCoord4 from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D

section PreSlideSeamD

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev S1PSDCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

lemma s1pssD_snd_norm_sq (w : Euc4) : ‖euc4SndCLM w‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2; simp only [Real.norm_eq_abs, sq_abs]

lemma s1pssD_pair_norm_le {a b r : ℝ} (h : ‖WithLp.toLp 2 ![a, b]‖ ≤ r) : |a| ≤ r ∧ |b| ≤ r := by
  have h0 : |a| ≤ ‖WithLp.toLp 2 ![a, b]‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![a, b]) 0
  have h1 : |b| ≤ ‖WithLp.toLp 2 ![a, b]‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 ![a, b]) 1
  exact ⟨h0.trans h, h1.trans h⟩

/-- 3-way classification of `(D_1 x).disc.core u'` outside `k_exp * (1/64)` puncture disks. -/
theorem s1pssD_classify_D1_core
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSDCap R false i} {CB_ext : ∀ i, S1PSDCap R true i}
    {Z_out_env : Set M}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot δ_lo : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Z_flank Z_ramp : Set M}
    {S_route S_pre : S2BPuncIdx Sel → Set M} {K_seam : S2BPuncIdx Sel → Set Euc4}
    {Φ_route Φ_seam Φ_pre Φ_flat Φ_shift Φ_exp Φ_drop : S2BPuncIdx Sel → SmoothDiffeo4D M}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {d_germ : S2BPuncIdx Sel → ℝ}
    {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    (B : S1PSSPreFlatBundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a t_p lam c_tot δ_lo W_cross Φ_sub Φ_ch Z_flank Z_ramp
      S_route S_pre K_seam Φ_route Φ_seam Φ_pre Φ_flat τ_u σ_n d_germ)
    (hk_bd : ∀ x i, 0 < k_exp x i ∧ k_exp x i ≤ 1 ∧ k_exp x i * (3 / 80 : ℝ) < a x i / 2)
    (h1B_out : ∀ p y, y ∉ Φ_ch p '' s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p) →
      Φ_drop p (Φ_exp p (Φ_shift p y)) = y)
    (h1B_map : ∀ p, ∀ w ∈ swFinalGroupA4Usub, ∃ w' ∈ swFinalGroupA4Usub,
      Φ_drop p (Φ_exp p (Φ_shift p (Φ_ch p w))) = Φ_ch p w' ∧
      ((w' 1 = swFinalGroupA4CenterZ1 Sel p ∧ w' 3 = 0) ↔ (w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0)) ∧
      (w 2 ≤ 45 / 32 → w' 2 ≤ 45 / 32) ∧ (w' 2 ≤ 39 / 32 → w' 1 = w 1 ∧ w' 2 = w 2 ∧ w' 3 = w 3))
    (hD1_in : ∀ x (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      ‖u'.1 - p.2.1.1‖ < a x i →
      (D_1 x).disc.core u' = Φ_drop p (Φ_exp p (Φ_shift p (Φ_flat p (Φ_pre p ((G.C x.1).disc.core u'))))))
    (hD1_out : ∀ x (u' : ClosedD2), (∀ i, a x i ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) →
      (D_1 x).disc.core u' = (G.C x.1).disc.core u')
    (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2)
    (hu_far : ∀ i : Fin (swFinalGroupF_n Sel x), k_exp x i * (1 / 64 : ℝ) ≤ ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖) :
    ((D_1 x).disc.core u' = (G.C x.1).disc.core u' ∧ u' ∉ Sel.P x.1) ∨
    (∃ i : Fin (swFinalGroupF_n Sel x),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      0 < ‖u'.1 - p.2.1.1‖ ∧ ‖u'.1 - p.2.1.1‖ < a x i ∧
      (D_1 x).disc.core u' = Φ_route p ((G.C x.1).disc.core u') ∧ (D_1 x).disc.core u' ∈ S_route p) ∨
    (∃ i : Fin (swFinalGroupF_n Sel x),
      let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      0 < ‖u'.1 - p.2.1.1‖ ∧ ‖u'.1 - p.2.1.1‖ < a x i ∧
      ∃ w' ∈ swFinalGroupA4Usub, (D_1 x).disc.core u' = Φ_ch p w' ∧
        1 + δ_lo p ≤ w' 2 ∧ w' 2 ≤ 45 / 32 ∧ |w' 0| ≤ 1 / 8 ∧
        |w' 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 3 / 32 ∧ |w' 3| ≤ 3 / 32 ∧
        Φ_ch p w' ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧
        (17 / 16 < ‖euc4SndCLM w'‖ ∨ |w' 1| < 3 / 8)) := by
  let pOf (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let Φ_1B (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := (Φ_shift p).trans ((Φ_exp p).trans (Φ_drop p))
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have hu_notP : u' ∉ Sel.P x.1 := fun hP => by
    let i := (swFinalGroupF_puncEquiv Sel x).symm ⟨u', hP⟩
    have hi := hu_far i
    have heq : (pOf i).2.1 = u' := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [heq, sub_self, norm_zero] at hi; linarith [(hk_bd x i).1]
  by_cases hAll : ∀ i, a x i ≤ ‖u'.1 - (pOf i).2.1.1‖
  · exact Or.inl ⟨hD1_out x u' hAll, hu_notP⟩
  · push Not at hAll; obtain ⟨i, hi_lt⟩ := hAll
    let p := pOf i; let c₁ := swFinalGroupA4CenterZ1 Sel p
    have hpos : 0 < ‖u'.1 - p.2.1.1‖ := lt_of_lt_of_le (by linarith [(hk_bd x i).1]) (hu_far i)
    let m₀ := (G.C x.1).disc.core u'
    let m₁ := Φ_route p m₀; let m₂ := Φ_seam p m₁; let m₃ := Φ_flat p m₂
    have hm_eq : (D_1 x).disc.core u' = Φ_1B p m₃ := by
      have h1 := hD1_in x i u' hi_lt; rw [B.hPre_eq p] at h1; exact h1
    by_cases hm3 : m₃ ∈ Φ_ch p '' s1bpKShiftCore c₁
    · right; right
      rcases hm3 with ⟨w, hwK, hwEq⟩
      have hwU : w ∈ swFinalGroupA4Usub := s1bp_KShiftTall_sub_Usub (hc1_bd p) (s1bp_KShiftCore_sub_KShiftTall c₁ hwK)
      obtain ⟨w', hw'U, hw'Eq, hAx, hw'45, hw'39⟩ := h1B_map p w hwU
      have hm4_in : Φ_1B p m₃ ∈ Φ_ch p '' s1bpKShiftCore c₁ := by
        by_contra hno
        have hfx : Φ_1B p (Φ_1B p m₃) = Φ_1B p m₃ := h1B_out p _ hno
        exact hno (((Φ_1B p).toHomeomorph.injective hfx).symm ▸ ⟨w, hwK, hwEq⟩)
      rcases hm4_in with ⟨w_c, hw_cK, hw_cEq⟩
      have hw'_eq_c : w' = w_c := B.hΦch_inj p hw'U (s1bp_KShiftTall_sub_Usub (hc1_bd p) (s1bp_KShiftCore_sub_KShiftTall c₁ hw_cK))
        (hw'Eq.symm.trans (by rw [hwEq]; exact hw_cEq.symm))
      rw [hw'_eq_c] at hw'Eq hAx hw'45 hw'39
      have hw_cU := s1bp_KShiftTall_sub_Usub (hc1_bd p) (s1bp_KShiftCore_sub_KShiftTall c₁ hw_cK)
      obtain ⟨hc1', hc3'⟩ := s1pssD_pair_norm_le hw_cK.2.1
      have hw_c_noCore : Φ_ch p w_c ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
        intro hmem
        have h12 : |w_c 1| ≤ 21 / 32 := by
          have := abs_add_le (w_c 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hc1_bd p]
        have hgu := B.hΦch_graphUniq p w_c hw_cU (by linarith [hw_cK.1]) h12
          (by linarith [(B.hδ_lo p).2, hw_cK.2.2.1]) hw_cK.2.2.2 hmem
        exact B.hPre_noCore x i u' hpos hi_lt.le w hwU (by linarith [hwK.1])
          (by linarith [(B.hδ_lo p).2, hwK.2.2.1]) hwK.2.2.2
          (by rw [B.hPre_eq p]; exact hwEq.symm) (hAx.mp hgu)
      have hflk : 17 / 16 < ‖euc4SndCLM w_c‖ ∨ |w_c 1| < 3 / 8 := by
        by_cases h39 : w_c 2 ≤ 39 / 32
        · right
          obtain ⟨he1, he2, _⟩ := hw'39 h39
          by_cases hdg : d_germ p ≤ ‖u'.1 - p.2.1.1‖
          · have hsm := B.hD0_small_on_core x i u' hdg hi_lt.le w hwU (by rw [B.hPre_eq p]; exact hwEq.symm) (Or.inl hwK)
            have hw1 := (s1pssD_pair_norm_le hsm.2.1).1
            have htri := abs_add_le (w 1 - c₁) c₁; rw [sub_add_cancel] at htri
            rw [he1]; linarith [hc1_bd p]
          · push Not at hdg
            let z : Euc4 := euc2ProdToEuc4 (u'.1 - p.2.1.1, 0)
            have hz_n : ‖z‖ = ‖u'.1 - p.2.1.1‖ := by
              have hsq : ‖z‖ ^ 2 = ‖u'.1 - p.2.1.1‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
                simp [z, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg z, norm_nonneg (u'.1 - p.2.1.1)]
            have hzB : z ∈ Metric.ball (0 : Euc4) (d_germ p) := by rw [mem_ball_zero_iff, hz_n]; exact hdg
            have hgm := B.hFlat_germ p z hzB
            have hex : (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1, 0) + z) = m₀ := by
              have hadd : euc2ProdToEuc4 (p.2.1.1, 0) + z = handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩) := by
                ext k; fin_cases k <;> simp [z, handleToEuc4, euc2ProdToEuc4]
              rw [hadd, (G.C p.1).disc.extMap_eq]; rfl
            rw [hex] at hgm
            let z_u : Euc4 := WithLp.toLp 2 ![(if τ_u p then (-1 : ℝ) else 1) * z 0, z 1, z 2, z 3]
            have hzn_lt : ‖cdxAstraV3B_normalFlip (σ_n p) z_u‖ < 1 / 32 := by
              have hfc (i : Fin 4) (x : Euc4) (k : Fin 4) : (flipCoord4 i x) k = if k = i then -x k else x k := rfl
              have hsq : ‖cdxAstraV3B_normalFlip (σ_n p) z_u‖ ^ 2 = ‖z‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
                cases τ_u p <;> cases σ_n p <;> simp [z_u, cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip, hfc, Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (cdxAstraV3B_normalFlip (σ_n p) z_u), norm_nonneg z, (B.hd0 p).2, hz_n]
            have hL_in := (s1bp_a3_frontChart_props (hc1_bd p) (B.hΦch_cd p) (B.hΦch_bij p) (B.hΦch_inj p)).2.2.2
              (mem_ball_zero_iff.mpr (by linarith : ‖cdxAstraV3B_normalFlip (σ_n p) z_u‖ < 1 / 16))
            have hw_eq_L : w = s1bpA3Lhi c₁ (cdxAstraV3B_normalFlip (σ_n p) z_u) :=
              B.hΦch_inj p hwU hL_in (hwEq.trans (by
                have h1 : m₃ = ((Φ_pre p).trans (Φ_flat p)) m₀ := by
                  dsimp only [m₃, m₂, m₁]; rw [B.hPre_eq p]; rfl
                exact h1.trans hgm))
            have h2_eq : w 2 = 11 / 8 + (1 / 512 : ℝ) * (cdxAstraV3B_normalFlip (σ_n p) z_u) 3 := by rw [hw_eq_L]; rfl
            have h3_lt : |(cdxAstraV3B_normalFlip (σ_n p) z_u) 3| < 1 / 32 :=
              lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cdxAstraV3B_normalFlip (σ_n p) z_u) (3 : Fin 4)) hzn_lt
            linarith [(abs_lt.mp h3_lt).1]
        · left; push Not at h39
          have hsq := s1pssD_snd_norm_sq w_c; nlinarith [norm_nonneg (euc4SndCLM w_c), sq_nonneg (w_c 3)]
      exact ⟨i, hpos, hi_lt, w_c, hw_cU, by rw [hm_eq, ← hwEq]; exact hw'Eq,
        by linarith [(B.hδ_lo p).2, hw_cK.2.2.1], hw_cK.2.2.2, hw_cK.1, hc1', hc3', hw_c_noCore, hflk⟩
    · have hm4_eq : (D_1 x).disc.core u' = m₃ := hm_eq.trans (h1B_out p m₃ hm3)
      have hm2_notFl : m₂ ∉ (Φ_ch p ∘ s1bpA3Lhi c₁) '' Metric.ball (0 : Euc4) (1 / 32) := by
        intro hfl
        have hfl3 : m₃ ∈ (Φ_ch p ∘ s1bpA3Lhi c₁) '' Metric.ball (0 : Euc4) (1 / 32) := by
          by_contra hno
          have heq : m₃ = m₂ := (Φ_flat p).toHomeomorph.injective (B.hFlat_out p m₃ hno)
          rw [heq] at hno; exact hno hfl
        rcases hfl3 with ⟨z, hzB, hzEq⟩
        exact hm3 ⟨s1bpA3Lhi c₁ z, s1bp_Lhi_closedBall_sub_KShiftCore c₁ ((mem_ball_zero_iff.mp hzB).le.trans (by norm_num)), hzEq⟩
      have hm3_eq : m₃ = m₂ := B.hFlat_out p m₂ hm2_notFl
      by_cases hm1 : m₁ ∈ Φ_ch p '' K_seam p
      · right; right
        rcases B.hSeam_maps p hm1 with ⟨w', hw'K, hw'Eq⟩
        obtain ⟨hw'U, hw'0, hw'1, hw'2l, hw'2h, hw'3⟩ := B.hKseam_box p w' hw'K
        have hlt38 : |w' 1| < 3 / 8 := by
          have := abs_add_le (w' 1 - c₁) c₁; rw [sub_add_cancel] at this; linarith [hc1_bd p]
        have hnoCore : Φ_ch p w' ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := fun hmem => by
          have hgu := B.hΦch_graphUniq p w' hw'U (by linarith) (by linarith) hw'2l hw'2h hmem
          exact B.hPre_noCore x i u' hpos hi_lt.le w' hw'U (by linarith) hw'2l hw'2h
            (by rw [B.hPre_eq p]; exact hm3_eq.trans hw'Eq.symm) hgu
        exact ⟨i, hpos, hi_lt, w', hw'U, hm4_eq.trans (hm3_eq.trans hw'Eq.symm),
          hw'2l, hw'2h, by linarith, by linarith, by linarith, hnoCore, Or.inr hlt38⟩
      · have hm2_eq : m₂ = m₁ := B.hSeam_out p m₁ hm1
        by_cases hm0 : m₀ ∈ S_route p
        · exact Or.inr (Or.inl ⟨i, hpos, hi_lt, hm4_eq.trans (hm3_eq.trans hm2_eq),
            (hm4_eq.trans (hm3_eq.trans hm2_eq)).symm ▸ B.hSroute_maps p hm0⟩)
        · exact Or.inl ⟨hm4_eq.trans (hm3_eq.trans (hm2_eq.trans (B.hSroute_fix p m₀ hm0))), hu_notP⟩

/-- Unmoved `(G.C x.1).disc.core u'` with `u' ∉ Sel.P x.1` and `‖u'.1‖ < 1` lies in `UbaseExact x`. -/
theorem s1pssD_unmoved_in_Ubase
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSDCap R false i} {CB_ext : ∀ i, S1PSDCap R true i}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M}
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hN_br : ∀ x : SwFinalGroupFPosIdx Sel, Set.range (G.C x.1).disc.framing ⊆ swFinalRoom01_N_br Sel R x)
    (x : SwFinalGroupFPosIdx Sel) (u' : ClosedD2) (hu_notP : u' ∉ Sel.P x.1) (hlt1 : ‖u'.1‖ < 1) :
    (G.C x.1).disc.core u' ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x := by
  refine ⟨⟨⟨⟨⟨hN_br x ((G.C x.1).disc.range_core_subset ⟨u', rfl⟩), ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro (((((hForT | hLoc) | hOwnCol) | hForCol) | hDual) | hCresc)
    · rcases mem_iUnion.mp hForT with ⟨⟨l, _⟩, hl⟩
      exact G.open_disj x.1 u' (mem_ball_zero_iff.mpr hlt1) (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hl⟩)))
    · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩
        (Or.inl (Or.inl (Or.inr (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1 hLoc))))
    · rcases s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 x.1.1 (Set.image_subset_range _ _ hOwnCol) with hhalf | hret
      · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inl (Or.inr (Or.inl hhalf)))
      · exact G.open_disj x.1 u' (mem_ball_zero_iff.mpr hlt1)
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1.1, by rw [S1.stage1_thickening_eq]; exact Or.inl hret⟩)))
    · rcases mem_iUnion.mp hForCol with ⟨⟨l, hlne⟩, hl⟩
      exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hlne⟩, hl⟩))))
    · rcases mem_iUnion.mp hDual with ⟨m_d, hm_d⟩
      exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inr (mem_iUnion.mpr ⟨m_d, Or.inr hm_d⟩))
    · exact G.open_disj x.1 u' (mem_ball_zero_iff.mpr hlt1) (Or.inr hCresc)
  · rintro hZ; rcases mem_iUnion.mp hZ with ⟨⟨z, hzP⟩, v, hvEq⟩
    have hne : x.1 ≠ z := fun h => x.2 (h ▸ hzP)
    exact Sel.pair_disj_off_P x.1 z hne u' v hu_notP (fun hv => by rw [hzP] at hv; exact Finset.notMem_empty v hv) hvEq.symm
  · exact fun hT => Set.disjoint_left.mp (swV3BSub32_04B_topAll_isClosed_and_clear h04A).2 hT (Or.inr (mem_iUnion.mpr ⟨x.1, u', rfl⟩))
  · rintro hD; rcases mem_iUnion.mp hD with ⟨i, z, hz, hzEq⟩
    exact Set.disjoint_left.mp (h04A.hDon i).2.2.2.2.2.2.1
      ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), hzEq⟩
      (mem_iUnion.mpr ⟨x.1, u', rfl⟩)
  · exact fun hZ => Set.disjoint_left.mp (hZout_allCores x.1) hZ ⟨u', rfl⟩

end PreSlideSeamD

#print axioms Poincare4DModern.Core.s1pssD_classify_D1_core
#print axioms Poincare4DModern.Core.s1pssD_unmoved_in_Ubase

end Poincare4DModern.Core
