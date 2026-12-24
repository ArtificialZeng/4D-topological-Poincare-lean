/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC3_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C: Complete `s1pssC_build_preFlat_bundle` Assembly -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamC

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

private abbrev S1PSCCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Master Pre-Slide + Seam + Flat-Germ Builder (`s1pssC_build_preFlat_bundle`)**. -/
theorem s1pssC_build_preFlat_bundle
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSCCap R false i} {CB_ext : ∀ i, S1PSCCap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (t_p lam c_tot δ_lo : S2BPuncIdx Sel → ℝ)
      (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M)
      (Z_flank Z_ramp : Set M)
      (S_route S_pre : S2BPuncIdx Sel → Set M) (K_seam : S2BPuncIdx Sel → Set Euc4)
      (Φ_route Φ_seam Φ_pre Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (τ_u σ_n : S2BPuncIdx Sel → Bool) (d_germ : S2BPuncIdx Sel → ℝ),
      S1PSSPreFlatBundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env R_src a t_p lam c_tot δ_lo W_cross Φ_sub Φ_ch Z_flank Z_ramp
        S_route S_pre K_seam Φ_route Φ_seam Φ_pre Φ_flat τ_u σ_n d_germ := by
  classical
  obtain ⟨R_src, a, d, t_max, s_ring, d_ch, t_p, lam, c_tot, r_turn, _r_dock, r_self,
    W_cross, Φ_sub, Z_flank, Z_ramp, S_route, Φ_route, w_arr, R3⟩ :=
    s1pssC3_build_routes hFull h04A hZout_cl hZout_allCores hZout_tori
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel :=
    ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  have hc1_bd (p : S2BPuncIdx Sel) : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by
    unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  let δ_lo (p : S2BPuncIdx Sel) : ℝ := min (1 / 32) ((w_arr p 2 - 1) / 4)
  have hδ_lo (p : S2BPuncIdx Sel) : 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32 :=
    ⟨lt_min (by norm_num) (by linarith [(R3.hw_arr p).2.2.2.1]), min_le_left _ _⟩
  obtain ⟨Ψ_sig, hΨ_maps, hΨ_coord, hΨ_fix, hΦch_cd, hΦch_bij, hΦch_inj, hΦch_img, hΦch_mod,
    hΦch_wall5, hΦch_ext, hΦch_graphIn, hΦch_graphUniq, hΦch_sig17⟩ := R3.hSigAll δ_lo hδ_lo
  let Φ_ch (p : S2BPuncIdx Sel) : Euc4 → M := Φ_sub p ∘ (Ψ_sig p).toEquiv
  have hSeamEx (p : S2BPuncIdx Sel) := by
    let z_arr : Euc4 := (Ψ_sig p).toEquiv.symm (w_arr p)
    have hzU : z_arr ∈ swFinalGroupA4Usub := (hΨ_maps p).2 (R3.hw_arr p).1
    have hzw : (Ψ_sig p).toEquiv z_arr = w_arr p := Equiv.apply_symm_apply _ _
    have hz0 : z_arr 0 = w_arr p 0 := (hΨ_coord p z_arr).1.symm.trans (by rw [hzw])
    have hz2 : z_arr 2 = w_arr p 2 := (hΨ_coord p z_arr).2.1.symm.trans (by rw [hzw])
    have hzd1 : |w_arr p 1 - z_arr 1| ≤ 1 / 4096 := by simpa [hzw] using (hΨ_coord p z_arr).2.2.1
    have hz1_le : |z_arr 1| ≤ 21 / 32 := by
      have htri1 := abs_add_le (z_arr 1 - w_arr p 1) (w_arr p 1 - swFinalGroupA4CenterZ1 Sel p)
      rw [sub_add_sub_cancel, abs_sub_comm (z_arr 1) (w_arr p 1)] at htri1
      have htri2 := abs_add_le (z_arr 1 - swFinalGroupA4CenterZ1 Sel p) (swFinalGroupA4CenterZ1 Sel p)
      rw [sub_add_cancel] at htri2; linarith [hc1_bd p, (R3.hw_arr p).2.2.1]
    have hch_core : Φ_ch p z_arr ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
      have hmem : Φ_ch p z_arr = Φ_route p ((G.C (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) := by
        change Φ_sub p ((Ψ_sig p).toEquiv z_arr) = _; rw [hzw, (R3.hw_arr p).2.2.2.2.2.2.1]
      rw [hmem]; exact (R3.hw_arr p).2.2.2.2.2.2.2
    have hz_uniq := hΦch_graphUniq p z_arr hzU (by rw [hz0]; linarith [(R3.hw_arr p).2.1]) hz1_le
      (by rw [hz2]; linarith [min_le_right (1 / 32 : ℝ) ((w_arr p 2 - 1) / 4), (R3.hw_arr p).2.2.2.1])
      (by rw [hz2]; linarith [(R3.hw_arr p).2.2.2.2.1]) hch_core
    exact s1pf_seam_hi_coreInv (hc1_bd p) (hδ_lo p).1 (hδ_lo p).2 (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)
      (by rw [hz0]; exact (R3.hw_arr p).2.1) hz_uniq.1
      (by rw [hz2]; linarith [min_le_right (1 / 32 : ℝ) ((w_arr p 2 - 1) / 4), (R3.hw_arr p).2.2.2.1])
      (by rw [hz2]; linarith [(R3.hw_arr p).2.2.2.2.1]) hz_uniq.2
  obtain ⟨Φ_seam, hSm⟩ := Classical.axiomOfChoice hSeamEx
  let K_seam (p : S2BPuncIdx Sel) : Set Euc4 :=
    {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}
  let Φ_pre (p : S2BPuncIdx Sel) : SmoothDiffeo4D M := (Φ_route p).trans (Φ_seam p)
  let S_pre (p : S2BPuncIdx Sel) : Set M := S_route p ∪ Φ_ch p '' K_seam p
  have hHitF (p : S2BPuncIdx Sel) :
      Φ_pre p ((G.C p.1).disc.core p.2.1) = (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) 0 := by
    have h0 : s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p) 0 = WithLp.toLp 2 ![0, swFinalGroupA4CenterZ1 Sel p, 11 / 8, 0] := by
      ext k; fin_cases k <;> simp [s1bpA3Lhi]
    change Φ_seam p (Φ_route p ((G.C p.1).disc.core p.2.1)) = Φ_ch p (s1bpA3Lhi _ 0)
    rw [h0, Sel.partner_hit p.1 p.2, ← (R3.hw_arr p).2.2.2.2.2.2.1]
    have hEq_z : Φ_sub p (w_arr p) = Φ_ch p ((Ψ_sig p).toEquiv.symm (w_arr p)) := by
      change Φ_sub p (w_arr p) = Φ_sub p ((Ψ_sig p).toEquiv ((Ψ_sig p).toEquiv.symm (w_arr p))); rw [Equiv.apply_symm_apply]
    rw [hEq_z]; exact (hSm p).2.2.2.2.2
  have hΦch_graphIn' (p : S2BPuncIdx Sel) (w : Euc4) (h0 : |w 0| ≤ 1 / 8)
      (h1 : w 1 = swFinalGroupA4CenterZ1 Sel p) (h2lo : 1 + δ_lo p ≤ w 2) (h2hi : w 2 ≤ 45 / 32) (h3 : w 3 = 0) :
      Φ_ch p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧ Φ_ch p w ∉ v6StepDKbB Qv := by
    obtain ⟨hmem, hwU⟩ := hΦch_graphIn p w h0 h1 h2lo h2hi h3
    refine ⟨hmem, hΦch_wall5 p w hwU ?_ (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h3, abs_zero]; norm_num)))))⟩
    have hsq := s1sg_snd_norm_sq w
    nlinarith only [hsq, norm_nonneg (euc4SndCLM w), sq_nonneg (w 3), h2lo, (hδ_lo p).1]
  have hFl_raw (p : S2BPuncIdx Sel) :=
    s1pssC1_flatGerm_of_preSlideSeam R3.ha0 R3.ha_R R3.hIso R3.hdch0 R3.hdch R3.hr_turn R3.hrself_ge hδ_lo
      hΦch_cd hΦch_bij hΦch_inj hΦch_img hΦch_graphIn' R3.hInner R3.hCoreInv
      (fun q => (hSm q).2.1) (fun q => (hSm q).2.2.1) (fun q => (hSm q).2.2.2.2.1) hHitF p
  obtain ⟨τ_u, hFl1⟩ := Classical.axiomOfChoice hFl_raw
  obtain ⟨σ_n, hFl2⟩ := Classical.axiomOfChoice hFl1
  obtain ⟨Φ_flat, hFl3⟩ := Classical.axiomOfChoice hFl2
  obtain ⟨d_germ, hFl⟩ := Classical.axiomOfChoice hFl3
  have hΦch_cleanK (p) : Disjoint (Φ_ch p '' swFinalGroupA4Usub) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [hΦch_img p]; rw [Set.disjoint_left]; intro m hm hK
    exact (R3.hW_base p (R3.hΦW p hm)).2 (Or.inl (Or.inl (Or.inr (Or.inr hK))))
  have hParBdry_gt1 (p : S2BPuncIdx Sel) (S_box : Set Euc4) (hS_U : S_box ⊆ swFinalGroupA4Usub)
      (hS_gt1 : ∀ w ∈ S_box, 1 < ‖euc4SndCLM w‖) :
      Disjoint (Φ_ch p '' S_box) (Set.range (extra05E_sub25_parBdry p.1).map) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hwS, rfl⟩ ⟨q, hqEq⟩
    have hSame : p.1 = (Sel.partner p.1 p.2).1 := by
      by_contra hne
      exact (R3.hW_base p (R3.hΦW p (hΦch_img p ▸ ⟨w, hS_U hwS, rfl⟩))).2
        (Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨p.1, hne⟩, q, hqEq⟩)))))
    have hm := swFinalA0C6_parBdry_mem_torus sep p.1 q
    have hqEq' : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) p.1).map q = Φ_ch p w := hqEq
    rw [hqEq'] at hm
    have hm_tor : Φ_ch p w ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
      unfold swFinalGroupA4Tor; rw [← hSame]; exact hm
    linarith [hS_gt1 w hwS, (hΦch_mod p w (hS_U hwS)).mp hm_tor]
  have hΨ_fix4 : ∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1) → (Ψ_sig p).toEquiv w = w :=
    fun p w hc => (hΨ_fix p w (hc.imp id fun h => h.imp id fun h => h.imp id fun h2 => Or.inl (by linarith [(hδ_lo p).1]))).1
  apply Exists.intro R_src; apply Exists.intro a
  apply Exists.intro t_p; apply Exists.intro lam; apply Exists.intro c_tot; apply Exists.intro δ_lo
  apply Exists.intro W_cross; apply Exists.intro Φ_sub; apply Exists.intro Φ_ch
  apply Exists.intro Z_flank; apply Exists.intro Z_ramp
  apply Exists.intro S_route; apply Exists.intro S_pre; apply Exists.intro K_seam
  apply Exists.intro Φ_route; apply Exists.intro Φ_seam; apply Exists.intro Φ_pre; apply Exists.intro Φ_flat
  apply Exists.intro τ_u; apply Exists.intro σ_n; apply Exists.intro d_germ
  exact
    { hR := R3.hR, ha0 := R3.ha0, ha_R := R3.ha_R, ha_sep := R3.ha_sep, hIso := R3.hIso,
      hlam := R3.hlam, hct := R3.hct, hδ_lo := hδ_lo, htp := R3.htp, hsep := R3.hsep,
      hW_base := R3.hW_base, hΦW := R3.hΦW, hcd := R3.hcd, hbij := R3.hbij, hinj := R3.hinj, hpw := R3.hpw, hlf := R3.hlf,
      hMod := R3.hMod, hWall := R3.hWall, hAwall := R3.hAwall, hEval := R3.hEval, hExt := R3.hExt,
      hRampClear := R3.hRampClear, hStrip_otherTor := R3.hStrip_otherTor, hZf := R3.hZf,
      hZf_ch_lt38 := fun p w hwU hlt => by
        apply R3.hZf_lt38 p ((Ψ_sig p).toEquiv w) ((hΨ_maps p).1 hwU)
        by_contra hge; push Not at hge
        have heq := (Ψ_sig p).toEquiv.injective (hΨ_fix p ((Ψ_sig p).toEquiv w) (Or.inr (Or.inl hge))).1
        rw [heq] at hge; linarith,
      hFlankC := R3.hFlankC, hFlankS := R3.hFlankS, hParEq := R3.hParEq,
      hΦch_cd := hΦch_cd, hΦch_bij := hΦch_bij, hΦch_inj := hΦch_inj, hΦch_img := hΦch_img,
      hΦch_cleanK := hΦch_cleanK,
      hΦch_eq := fun p w _ hc => (hΨ_fix p w (hc.imp id (fun h => h.imp id Or.inl))).2,
      hΦch_wall5 := hΦch_wall5, hΦch_ext := hΦch_ext, hΦch_graphUniq := hΦch_graphUniq, hΦch_sig17 := hΦch_sig17,
      hInner_rcol := fun q i => (R3.hInner q i).mono_right (Set.image_mono fun _ hu => hu.trans (R3.hr_turn i).1.le),
      hZr_cores := R3.hZr_cores, hZr_in := R3.hZr_in,
      hSpre_cl := fun p => (R3.hSroute_cpt p).isClosed.union ((((hSm p).1).image_of_continuousOn
        ((hΦch_cd p).continuousOn.mono (hSm p).2.1)).isClosed),
      hSpre_cleanK := fun p => ((R3.hSroute_Zopen p).mono_right s1pssC_stage3Whitney_sub_s2bZopen).union_left
        ((hΦch_cleanK p).mono_left (Set.image_mono (hSm p).2.1)),
      hSpre_fix := fun p x hx => by
        change Φ_seam p (Φ_route p x) = x
        rw [R3.hSroute_fix p x fun h => hx (Or.inl h), (hSm p).2.2.1 x fun h => hx (Or.inr h)],
      hSpre_disj_otherCh := fun p q hpq => by
        rw [Set.disjoint_union_left]; constructor
        · rw [Set.disjoint_left]; intro m hmS hmC
          have hmSub : m ∈ Φ_sub q '' swFinalGroupA4Usub := by rwa [← hΦch_img q]
          exact Set.disjoint_left.mp (R3.hSroute_disj_obs p) hmS (Or.inr (mem_iUnion.mpr ⟨⟨q, hpq.symm⟩, subset_closure hmSub⟩))
        · rw [Set.disjoint_left]; rintro _ ⟨w, hwK, rfl⟩ hm
          have hpSub : Φ_ch p w ∈ Φ_sub p '' swFinalGroupA4Usub := by rw [← hΦch_img p]; exact ⟨w, (hSm p).2.1 hwK, rfl⟩
          have hqSub : Φ_ch p w ∈ Φ_sub q '' swFinalGroupA4Usub := by rwa [← hΦch_img q]
          exact Set.disjoint_left.mp (R3.hpw hpq) hpSub hqSub,
      hd0 := fun p => ⟨(hFl p).1, (hFl p).2.1⟩, hFlat_out := fun p => (hFl p).2.2.1, hFlat_germ := fun p => (hFl p).2.2.2.1,
      hAnn_1 := fun x i u' hlo hhi hmem => by
        let p := pOf x i
        have hu_rcol : ‖u'.1‖ ≤ G.r_col x.1 := by
          have htri := norm_add_le (u'.1 - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
          linarith [R3.ha_R x i, (R3.hR x).2.1, R3.ha0 x i]
        rcases hmem with (hSr | hKs) | hKt
        · exact R3.hSroute_ann x i u' hlo hhi hSr
        · rcases hKs with ⟨w, hwK, hwEq⟩
          have hwSub : (G.C x.1).disc.core u' ∈ Φ_sub p '' swFinalGroupA4Usub := by
            rw [← hΦch_img p]; exact ⟨w, (hSm p).2.1 hwK, hwEq⟩
          exact Set.disjoint_left.mp (R3.hInner p x.1) (subset_closure hwSub)
            ⟨u', hu_rcol.trans (R3.hr_turn x.1).1.le, rfl⟩
        · rcases hKt with ⟨w, hwT, hwEq⟩
          have hwSub : (G.C x.1).disc.core u' ∈ Φ_sub p '' swFinalGroupA4Usub := by
            rw [← hΦch_img p]; exact ⟨w, s1bp_KShiftTall_sub_Usub (hc1_bd p) hwT, hwEq⟩
          exact Set.disjoint_left.mp (R3.hInner p x.1) (subset_closure hwSub)
            ⟨u', hu_rcol.trans (R3.hr_turn x.1).1.le, rfl⟩,
      hSpre_bdy := fun p => Set.disjoint_union_left.mpr ⟨by
        rw [Set.disjoint_left]; rintro m hm ⟨q, rfl⟩
        exact Set.disjoint_left.mp (R3.hSroute_Zopen p) hm (Or.inl (Or.inl (mem_iUnion.mpr ⟨p.1.1, by
          rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨_, swFinalA0C6_parBdry_mem_torus sep p.1 q⟩)⟩))),
        hParBdry_gt1 p (K_seam p) (hSm p).2.1 fun w hw => by
          have hsq := s1sg_snd_norm_sq w; nlinarith only [hsq, norm_nonneg (euc4SndCLM w), sq_nonneg (w 3), hw.2.2.1, (hδ_lo p).1]⟩,
      hCh_bdy := fun p => hParBdry_gt1 p (s1bpKShiftTall _) (s1bp_KShiftTall_sub_Usub (hc1_bd p)) fun w hw => by
        have hsq := s1sg_snd_norm_sq w; nlinarith only [hsq, norm_nonneg (euc4SndCLM w), sq_nonneg (w 3), hw.2.2.1],
      hPre_noCore := fun x i u' hpos hle w hwU hw0 hw2_lo hw2_hi hEq =>
        s1pssC1_pre_noCore R3.ha0 R3.ha_R R3.ha_led R3.hIso R3.hdch0 R3.hdch R3.hr_turn R3.hrself_ge hδ_lo
          hΦch_cd hΦch_bij hΦch_inj hΦch_img hΦch_graphIn' R3.hInner R3.hCoreInv R3.hCoreAll
          (fun q => (hSm q).2.1) (fun q => (hSm q).2.2.1) (fun q => (hSm q).2.2.2.2.1)
          (fun q => (hFl q).2.2.1) (fun q => (hFl q).2.2.2.2) x i u' hpos hle w hwU hw0 hw2_lo hw2_hi hEq,
      hD0_small_on_core := fun x i u' _ hle w hwU hEq hcond =>
        s1pssC2_D0_small_on_core R3.hR R3.ha0 R3.ha_R R3.hr_turn hδ_lo (fun q => (hΨ_maps q).1) hΨ_coord hΨ_fix4
          hΦch_cd hΦch_bij hΦch_inj hΦch_img R3.hInner R3.hSroute_fix R3.hSroute_maps R3.hSroute_Zbad
          (R3.hZbad_small Ψ_sig (fun q => (hΨ_maps q).1) hΨ_coord hΨ_fix4)
          (fun q => (hSm q).2.1) (fun q => (hSm q).2.2.1) (fun q => (hSm q).2.2.2.1)
          (fun q => (hFl q).2.2.1) x i u' hle w hwU hEq hcond,
      hCore_out_clear := fun x i u' _ w hwU hw0 hw2 hw17 hnotSig _ =>
        s1pssC2_core_out_clear R3.hW_base R3.hΦW R3.hEval (fun q z h38 => (hΨ_fix q z (Or.inr (Or.inl h38))).2)
          hΦch_img hΦch_sig17 R3.hRim_ex x i u' w hwU hw0 hw2 hw17 hnotSig,
      hSroute_pw := R3.hSroute_pw, hSroute_fix := R3.hSroute_fix, hSroute_maps := R3.hSroute_maps,
      hSroute_disj_Zopen := R3.hSroute_Zopen, hSroute_disj_obs := R3.hSroute_disj_obs,
      hRoute_coreAll := R3.hCoreAll, hRoute_noHit_ownOut := R3.hRoute_noHit_ownOut,
      hPre_eq := fun _ => rfl, hSeam_out := fun p => (hSm p).2.2.1, hSeam_maps := fun p => (hSm p).2.2.2.1,
      hKseam_box := fun p w hw => ⟨(hSm p).2.1 hw, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩ }

end PreSlideSeamC

#print axioms Poincare4DModern.Core.s1pssC_build_preFlat_bundle

end Poincare4DModern.Core
