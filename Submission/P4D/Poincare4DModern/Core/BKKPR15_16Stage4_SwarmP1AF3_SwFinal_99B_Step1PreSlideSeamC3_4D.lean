/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC3A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C3: Dock, Tight Flank, Ramp, Routes & Arrival Point Builder -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamC3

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

private abbrev S1PSC3Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Builds docks, tight flank, ramp, 2-stage routes, and arrival points `w_arr`. -/
theorem s1pssC3_build_routes
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSC3Cap R false i} {CB_ext : ∀ i, S1PSC3Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hZout_allCores : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_out_env (Set.range (G.C y).disc.core))
    (hZout_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_out_env) :
    ∃ (R_src : SwFinalGroupFPosIdx Sel → ℝ)
      (a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ)
      (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
      (t_max s_ring d_ch t_p lam c_tot : S2BPuncIdx Sel → ℝ)
      (r_turn r_dock r_self : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (W_cross : S2BPuncIdx Sel → Set M) (Φ_sub : S2BPuncIdx Sel → Euc4 → M)
      (Z_flank Z_ramp : Set M)
      (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (w_arr : S2BPuncIdx Sel → Euc4),
      S1PSSC3RouteBundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
        Z_out_env R_src a d t_max s_ring d_ch t_p lam c_tot r_turn r_dock r_self
        W_cross Φ_sub Z_flank Z_ramp S_route Φ_route w_arr := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let xOf (p : S2BPuncIdx Sel) : SwFinalGroupFPosIdx Sel := ⟨p.1, Finset.ne_empty_of_mem p.2.2⟩
  let iOf (p : S2BPuncIdx Sel) : Fin (swFinalGroupF_n Sel (xOf p)) := (swFinalGroupF_puncEquiv Sel (xOf p)).symm p.2
  let pOf (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let y (p : S2BPuncIdx Sel) := (Sel.partner p.1 p.2).1
  let v₀ (p : S2BPuncIdx Sel) := (Sel.partner p.1 p.2).2
  obtain ⟨R_src, a₀, hR, ha0_0, haR_0, hasep_0, hIso_0⟩ := s1pssB1_choose_Rsrc_a0 Sel
  obtain ⟨d, t_max, ε_t, Ψ_aff, s_ring, α_ring, t_p, lam, hd, ht0, hε0, haxis, hinj_t, hpw_t, _hlf_t, _hZc_t,
    hthird, hs_ring, hα_ring, hlam, htp, hsep_all⟩ :=
    s1pr_monotone_dockAngles_A50 hFull G Sel (fun p => a₀ (xOf p) (iOf p) / 2) (fun _ => 1)
      (fun p => half_pos (ha0_0 (xOf p) (iOf p))) (fun _ => zero_lt_one)
  have htp_w : ∀ p, if (y p).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := fun p => by
    have h := htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h
  obtain ⟨W_cross, c_tot, Φ_sub, U_entry, Z_flank₀, _hW_open, hW_base, _hW_pw, _hW_lf, hct, hcd, hbij, hinj, hΦW, hpw, hlf,
    hMod, hWall, _hWall5, hAwall, hEval, hU_ent, hMem_ent, hExt, hZf₀, hFlankC, hFlankS, hParEq,
    hSigAll, hInner, hRay, hEntry, hRampClear, hStrip_otherTor, hOuterRim, hOwnRay, hDom⟩ :=
    s1pss_docks_clearRays_and_entryBox hFull h04A hZout_cl hZout_tori t_p lam hlam htp_w
      (fun p q hpq hy => (hsep_all p q hpq hy).2.2.1)
  let r_turn (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : ℝ := (G.r_col i + (G.r_col i + 1) / 2) / 2
  have hr_turn (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : G.r_col i < r_turn i ∧ r_turn i < 1 := by
    dsimp only [r_turn]; constructor <;> linarith [(G.hr_col i).1, (G.hr_col i).2]
  let Z_flank : Set M := Z_flank₀ ∩ (⋃ q : S2BPuncIdx Sel, Φ_sub q '' {w ∈ swFinalGroupA4Usub | |w 1| < 3 / 8})ᶜ
  obtain ⟨_hZf_sub, hZf, hZf_lt38⟩ := s1pssC0_tight_Zflank hcd hbij hinj hpw hZf₀
  have hdch_ex (p : S2BPuncIdx Sel) : ∃ d_ch : ℝ, 0 < d_ch ∧
      (y p = p.1 → ∀ s ∈ Set.Icc (0 : ℝ) (s_ring p), d_ch ≤ ‖((v₀ p).1 + (s * t_max p) • d (y p)) - p.2.1.1‖) := by
    by_cases hS : y p = p.1
    · obtain ⟨dc, hdc0, hdc⟩ := s1pssC0_chord_min_dist hε0 haxis hinj_t hs_ring p hS
      exact ⟨dc, hdc0, fun _ => hdc⟩
    · exact ⟨1, zero_lt_one, fun h => (hS h).elim⟩
  obtain ⟨d_ch, hdch_all⟩ := Classical.axiomOfChoice hdch_ex
  have hdch0 p := (hdch_all p).1; have hdch p := (hdch_all p).2
  let a (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) : ℝ := min (a₀ x i) (d_ch (pOf x i) / 4)
  have ha_le0 (x i) : a x i ≤ a₀ x i := min_le_left _ _
  have ha_led (x i) : a x i ≤ d_ch (pOf x i) / 4 := min_le_right _ _
  have ha0 (x i) : 0 < a x i := lt_min (ha0_0 x i) (div_pos (hdch0 _) (by norm_num))
  have ha_R (x i) : ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x := by linarith [haR_0 x i, ha_le0 x i]
  have ha_sep (x) : Pairwise fun i j : Fin (swFinalGroupF_n Sel x) =>
      Disjoint (Metric.ball (swFinalGroupF_puncEquiv Sel x i).1.1 (2 * a x i))
        (Metric.ball (swFinalGroupF_puncEquiv Sel x j).1.1 (2 * a x j)) :=
    (hasep_0 x).mono fun i j h => h.mono (Metric.ball_subset_ball (by linarith [ha_le0 x i]))
      (Metric.ball_subset_ball (by linarith [ha_le0 x j]))
  have hIso (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
      (hpos : 0 < ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖)
      (hle : ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i) :=
    hIso_0 x i u' hpos (hle.trans (ha_le0 x i))
  have hSig32_ex : ∃ Ψ_sig₀ : S2BPuncIdx Sel → SmoothEucDiffeo 4,
      let Φ_ch₀ : S2BPuncIdx Sel → Euc4 → M := fun p => Φ_sub p ∘ (Ψ_sig₀ p).toEquiv
      (∀ p, MapsTo (Ψ_sig₀ p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub ∧
        MapsTo (Ψ_sig₀ p).toEquiv.symm swFinalGroupA4Usub swFinalGroupA4Usub) ∧
      (∀ p w, (Ψ_sig₀ p).toEquiv w 0 = w 0 ∧ (Ψ_sig₀ p).toEquiv w 2 = w 2 ∧
        |(Ψ_sig₀ p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig₀ p).toEquiv w 3 - w 3| ≤ 1 / 4096) ∧
      (∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1 + (1 / 32 : ℝ) / 2 ∨ 47 / 32 ≤ w 2) →
        (Ψ_sig₀ p).toEquiv w = w ∧ Φ_ch₀ p w = Φ_sub p w) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → 1 + 1 / 32 ≤ w 2 → w 2 ≤ 45 / 32 →
        Φ_ch₀ p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core → w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0) ∧
      (∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 → 17 / 16 ≤ ‖euc4SndCLM w‖ →
        Φ_ch₀ p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2) := by
    obtain ⟨Ψ₀, hM₀, hC₀, hF₀, _, _, _, _, _, _, _, _, _, _, hU₀, hS₀⟩ :=
      hSigAll (fun _ => 1 / 32) (fun _ => ⟨by norm_num, le_rfl⟩)
    exact ⟨Ψ₀, hM₀, hC₀, hF₀, hU₀, hS₀⟩
  have hRim_ex (p : S2BPuncIdx Sel) (s₁ s₂ r_v : ℝ) (u : Euc 2) (h1 : |s₁| ≤ 1 / 8) (h2 : |s₂| ≤ 11 / 16)
      (h3 : 1 ≤ r_v) (h4 : r_v ≤ 2) (h5 : ‖u‖ = 1) (h6 : |r_v * u 0| ≤ 45 / 32) (h7 : 21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) :
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
        Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
    have h := hOuterRim p s₁ s₂ r_v u h1 h2 h3 h4 h5 h6 h7
    by_cases hb : swFinalGroupA4IsB Sel p = true <;> simpa [hb] using h
  have hOwn_ex (p : S2BPuncIdx Sel) (s₁ s₂ r_v : ℝ) (u : Euc 2) (h0 : 1 / 64 ≤ |s₁|) (h1 : |s₁| ≤ 1 / 8)
      (h2 : |s₂| ≤ 11 / 16) (h3 : 1 ≤ r_v) (h4 : r_v ≤ 2) (h5 : ‖u‖ = 1) :
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
        (G.C (Sel.partner p.1 p.2).1).disc.core ''
          {u' : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1, u'.1 = r' • rotAngle2D (t_p p) torusBaseE0} := by
    have h := hOwnRay p s₁ s₂ r_v u h0 h1 h2 h3 h4 h5
    by_cases hb : swFinalGroupA4IsB Sel p = true <;> simpa [hb] using h
  obtain ⟨hZbad_cl, _hZbad_sub, hZbad_inner, hZbad_ray, hZbad_small⟩ :=
    s1pssB2_ZsubBad_closed_clear_and_small hEval hDom hInner hSig32_ex hRim_ex hOwn_ex
  let Z_ramp : Set M := ⋃ q : S2BPuncIdx Sel, Φ_sub q '' s1pssB2KRamp
  obtain ⟨hZr_cl, hZr_cores, hZr_in⟩ :=
    s1pssB2_Zramp_closed_and_clear_cores hlam htp hW_base hΦW hcd hlf hMod hEval hRampClear
  obtain ⟨hZex_cl, hZex_ch, hZex_sp1, hZex_ray⟩ :=
    s1pssB2_Zextra_closed_and_clear hFull h04A hZout_cl hZout_allCores hZf.1 hZf.2.1 hZr_cl hZr_cores
      hlf hZbad_cl hε0 haxis (fun p i q hq => (hthird p i q hq).imp And.left And.left) hs_ring hr_turn
      hInner hRay hZbad_inner hZbad_ray hR ha_R (fun x i u' hlo hhi s hs hEq => by
        have hpt_le : ‖(v₀ (pOf x i)).1 + (s * t_max (pOf x i)) • d (y (pOf x i))‖ ≤ G.r_col (y (pOf x i)) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt; exact (hs_ring _).2.2.1.le; exact ((hs_ring _).2.2.2 s ⟨hs.1, hlt⟩).le
        let pt : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (hpt_le.trans (G.hr_col _).2.le)⟩
        have hc : (G.C (y (pOf x i))).disc.extMap
            (euc2ProdToEuc4 ((v₀ (pOf x i)).1 + (s * t_max (pOf x i)) • d (y (pOf x i)), 0)) =
            (G.C (y (pOf x i))).disc.core pt :=
          (G.C (y (pOf x i))).disc.extMap_eq (pt, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hc] at hEq
        by_cases hS : y (pOf x i) = x.1
        · obtain ⟨hy_eq, hq_eq⟩ := hIso x i u' (lt_of_lt_of_le (half_pos (ha0 x i)) hlo) (hhi hS) (y (pOf x i)) pt hEq
          have hd_le := hdch (pOf x i) hy_eq s hs
          have hu_eq : pt.1 = u'.1 := congrArg Subtype.val hq_eq
          have hhi' := hhi hS; rw [← hu_eq] at hhi'; linarith [ha_led x i, hdch0 (pOf x i)]
        · have hEx : ∃ q_idx : S2BPuncIdx Sel, q_idx ≠ pOf x i ∧
              (G.C q_idx.1).disc.core q_idx.2.1 = (G.C (y (pOf x i))).disc.core pt := by
            by_cases huP : u' ∈ Sel.P x.1
            · exact ⟨⟨x.1, ⟨u', huP⟩⟩, fun h => by
                have hu_p : u'.1 = (swFinalGroupF_puncEquiv Sel x i).1.1 := congrArg (fun a : S2BPuncIdx Sel => a.2.1.1) h
                rw [hu_p, sub_self, norm_zero] at hlo; linarith [ha0 x i], hEq⟩
            · have hptP : pt ∈ Sel.P (y (pOf x i)) := by
                by_contra hnot; exact Sel.pair_disj_off_P x.1 (y (pOf x i)) (Ne.symm hS) u' pt huP hnot hEq
              exact ⟨⟨y (pOf x i), ⟨pt, hptP⟩⟩, fun h => hS (congrArg (fun a : S2BPuncIdx Sel => a.1) h), rfl⟩
          obtain ⟨q_idx, hqp, hqEq⟩ := hEx
          have hmem_q : (G.C (y (pOf x i))).disc.core pt ∈ ((G.C (y q_idx)).disc.extMap ∘ (Ψ_aff q_idx).toEquiv) ''
              Metric.thickening (ε_t q_idx) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
            ⟨WithLp.toLp 2 ![0, 0, 0, 0], Metric.self_subset_thickening (hε0 q_idx) _ ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩,
              by change (G.C (y q_idx)).disc.extMap ((Ψ_aff q_idx).toEquiv _) = _
                 rw [haxis q_idx 0, zero_mul, zero_smul, add_zero]
                 exact ((G.C (y q_idx)).disc.extMap_eq (v₀ q_idx, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
                   ((Sel.partner_hit q_idx.1 q_idx.2).symm.trans hqEq)⟩
          have hmem_p : (G.C (y (pOf x i))).disc.core pt ∈ ((G.C (y (pOf x i))).disc.extMap ∘ (Ψ_aff (pOf x i)).toEquiv) ''
              Metric.thickening (ε_t (pOf x i)) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} :=
            ⟨WithLp.toLp 2 ![s, 0, 0, 0], Metric.self_subset_thickening (hε0 _) _ ⟨⟨hs.1, hs.2.trans (hs_ring _).2.1.le⟩, rfl, rfl, rfl⟩,
              by change (G.C (y (pOf x i))).disc.extMap ((Ψ_aff (pOf x i)).toEquiv _) = _
                 rw [haxis (pOf x i) s, hc]⟩
          exact Set.disjoint_left.mp (hpw_t hqp) hmem_q hmem_p)
  obtain ⟨δ_ent, hδent_all⟩ := Classical.axiomOfChoice hEntry
  have hδent0 p := (hδent_all p).1; have hEntry_pt p := (hδent_all p).2.2.2
  let W_tgt (p : S2BPuncIdx Sel) : Set M :=
    U_entry p ∩ ((G.C (y p)).disc.core '' {u : ClosedD2 | ‖u.1‖ ≤ 1 - δ_ent p})ᶜ
  have hWtgt_open (p : S2BPuncIdx Sel) : IsOpen (W_tgt p) :=
    (hU_ent p).1.inter (((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (G.C (y p)).disc.core.continuous).isClosed.isOpen_compl)
  have hWtgt_mem (p : S2BPuncIdx Sel) :
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (y p)).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, s1pr_rotBase_norm]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩),
          by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
             rw [mem_sphere_zero_iff_norm, s1pr_rotBase_norm]⟩ ∈ W_tgt p := by
    refine ⟨hMem_ent p, ?_⟩
    rintro ⟨u, hu_le, huEq⟩
    exact Set.disjoint_left.mp (G.C (y p)).open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (by linarith [hδent0 p, show ‖u.1‖ ≤ 1 - δ_ent p from hu_le]), rfl⟩ ⟨_, huEq.symm⟩
  let r_self_min (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : ℝ :=
    if h : Sel.P i ≠ ∅ then R_src ⟨i, h⟩ else G.r_col i / 2
  have hrself_min (i) : r_self_min i < G.r_col i := by
    dsimp only [r_self_min]; split_ifs with h; exact (hR ⟨i, h⟩).2.1; linarith [(G.hr_col i).1]
  have hrfar (p : S2BPuncIdx Sel) : 0 < a (xOf p) (iOf p) ∧ ‖p.2.1.1‖ + a (xOf p) (iOf p) < G.r_col p.1 ∧
      ((Sel.partner p.1 p.2).1 = p.1 → a (xOf p) (iOf p) ≤ ‖(Sel.partner p.1 p.2).2.1 - p.2.1.1‖) := by
    have hp2 : (swFinalGroupF_puncEquiv Sel (xOf p) (iOf p)).1.1 = p.2.1.1 := by simp [iOf]
    refine ⟨ha0 (xOf p) (iOf p), ?_, fun hS => ?_⟩
    · have h1 := ha_R (xOf p) (iOf p); rw [hp2] at h1; linarith [(hR (xOf p)).2.1, ha0 (xOf p) (iOf p)]
    · have hd0 := hdch p hS 0 ⟨le_rfl, (hs_ring p).1.le⟩
      simp only [zero_mul, zero_smul, add_zero] at hd0
      have hle := ha_led (xOf p) (iOf p); have hpeq : pOf (xOf p) (iOf p) = p := by simp [pOf, xOf, iOf]
      rw [hpeq] at hle; linarith [hdch0 p]
  obtain ⟨r_dock, r_self, S_route, Φ_route, δ_loc, hrd_bd, hrself_bd, hSroute_cpt, hSroute_pw, _hSroute_lf,
    hSroute_Zopen, _hSroute_Zcore, hSroute_Zex, hSroute_fix, hSroute_maps, hCoreInv, hCoreAll, hCoreSelf, hδloc0, hRoute_arr⟩ :=
    s1pr_simultaneous_2stage_spiralRadial_slides_coreInv hFull G Sel hd ht0 hε0 haxis hinj_t hpw_t hs_ring hα_ring
      (fun p q hpq hy => ⟨(hsep_all p q hpq hy).1, (hsep_all p q hpq hy).2.1, (hsep_all p q hpq hy).2.2.2⟩)
      r_turn r_self_min hr_turn hrself_min (fun p => d_ch p / 4) (fun p => div_pos (hdch0 p) (by norm_num))
      (fun p => a (xOf p) (iOf p)) hrfar
      _ hZex_cl hZex_ch hZex_sp1 hZex_ray W_tgt hWtgt_open hWtgt_mem
  have hw_arr_ex (p : S2BPuncIdx Sel) :
      ∃ w ∈ swFinalGroupA4Usub, |w 0| < 1 / 4096 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| < 1 / 4096 ∧
        1 < w 2 ∧ w 2 < 1 + 1 / 32 ∧ |w 3| < 1 / 4096 ∧
        Φ_sub p w = Φ_route p ((G.C (y p)).disc.core (v₀ p)) ∧
        Φ_route p ((G.C (y p)).disc.core (v₀ p)) ∈ Set.range (G.C (y p)).disc.core := by
    have harr := hRoute_arr p 0 (by simp [(hδloc0 p).le])
    have hrd_pos : 0 < r_dock (y p) := by linarith [(G.hr_col (y p)).1, (hr_turn (y p)).1, (hrd_bd (y p)).1]
    have hnorm_rd : ‖r_dock (y p) • rotAngle2D (t_p p) torusBaseE0‖ = r_dock (y p) := by
      rw [norm_smul, Real.norm_of_nonneg hrd_pos.le, s1pr_rotBase_norm, mul_one]
    let u_arr : ClosedD2 := ⟨r_dock (y p) • rotAngle2D (t_p p) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [hnorm_rd]; exact (hrd_bd (y p)).2.le)⟩
    change Φ_route p ((G.C (y p)).disc.extMap (handleToEuc4 (v₀ p, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      (G.C (y p)).disc.extMap (handleToEuc4 (u_arr, ⟨0, mem_closedBall_self zero_le_one⟩)) ∧ _ at harr
    rw [(G.C (y p)).disc.extMap_eq, (G.C (y p)).disc.extMap_eq] at harr
    have hrd_ge : 1 - δ_ent p ≤ r_dock (y p) := by
      by_contra hlt; push Not at hlt
      exact harr.2.2 ⟨u_arr, by show ‖u_arr.1‖ ≤ _; rw [hnorm_rd]; exact hlt.le,
        harr.1.symm.trans (congrArg (Φ_route p) ((G.C (y p)).disc.extMap_eq (v₀ p, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)⟩
    obtain ⟨w, hwU, hw0, hw1, hw2_1, hw2_32, hw3, hwEq⟩ := hEntry_pt p (r_dock (y p)) ⟨hrd_ge, (hrd_bd (y p)).2⟩
    exact ⟨w, hwU, hw0, hw1, hw2_1, hw2_32, hw3, hwEq.trans harr.1.symm, ⟨u_arr, harr.1.symm⟩⟩
  obtain ⟨w_arr, hw_arr⟩ := Classical.axiomOfChoice hw_arr_ex
  apply Exists.intro R_src; apply Exists.intro a; apply Exists.intro d
  apply Exists.intro t_max; apply Exists.intro s_ring; apply Exists.intro d_ch
  apply Exists.intro t_p; apply Exists.intro lam; apply Exists.intro c_tot
  apply Exists.intro r_turn; apply Exists.intro r_dock; apply Exists.intro r_self
  apply Exists.intro W_cross; apply Exists.intro Φ_sub
  apply Exists.intro Z_flank; apply Exists.intro Z_ramp
  apply Exists.intro S_route; apply Exists.intro Φ_route; apply Exists.intro w_arr
  constructor
  · exact hR
  · exact ha0
  · exact ha_R
  · exact ha_led
  · exact ha_sep
  · exact hIso
  · exact hdch0
  · exact hdch
  · exact hr_turn
  · exact hrd_bd
  · intro x; have h := (hrself_bd x.1).2.1; dsimp only [r_self_min] at h; split_ifs at h with hne; exact h; exact (hne x.2).elim
  · exact hlam
  · exact hct
  · exact htp
  · exact fun p q hpq hy => (hsep_all p q hpq hy).2.2.1
  · exact hW_base
  · exact hΦW
  · exact hcd
  · exact hbij
  · exact hinj
  · exact hpw
  · exact hlf
  · exact hMod
  · exact hWall
  · exact hAwall
  · exact hEval
  · exact hExt
  · exact hRampClear
  · exact hStrip_otherTor
  · exact hZf
  · exact hZf_lt38
  · exact hFlankC
  · exact hFlankS
  · exact hParEq
  · exact hInner
  · exact hZr_cores
  · exact hZr_in
  · exact hRim_ex
  · intro δ hδ
    obtain ⟨Ψ, h1, h2, h3, h4, h5, h6, h7, h8, _, h10, _, h12, h13, h14, h15⟩ := hSigAll δ hδ
    refine ⟨Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h10, h12, fun p w h0 h1w h2lo h2hi h3w => ?_, h14, h15⟩
    have hc1 : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
    have hsq : ‖euc4SndCLM w‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖w 2‖ ^ 2 + ‖w 3‖ ^ 2 = _; simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨(h13 p w h0 h1w h2lo h2hi h3w).1,
      ⟨by linarith, by rw [h1w]; linarith, by nlinarith [norm_nonneg (euc4SndCLM w), (hδ p).1]⟩⟩
  · exact hZbad_small
  · exact hSroute_cpt
  · exact hSroute_pw
  · exact hSroute_fix
  · exact hSroute_maps
  · exact hSroute_Zopen
  · exact fun p => (hSroute_Zex p).mono_right fun _ h => Or.inr (Or.inr (Or.inr h))
  · intro p; exact (hSroute_Zex p).mono_right fun m hm => by
      rcases hm with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
  · exact fun x i u' hlo hhi hSr => Set.disjoint_left.mp (hSroute_Zex (pOf x i)) hSr
      (Or.inr (Or.inr (Or.inl ⟨u', by simpa [pOf, xOf, iOf] using And.intro hlo (fun _ => hhi), rfl⟩)))
  · exact hCoreInv
  · exact hCoreAll
  · intro x i u₁ u₂ p hpos hlt hge hEq
    have ha_eq : a (xOf p) (iOf p) = a x i := by simp [p, xOf, iOf]
    by_cases hS : y p = p.1
    · rcases hCoreSelf p hS ((G.C x.1).disc.core u₁) ⟨u₂, by rw [ha_eq]; exact hge, hEq.symm⟩ with
        ⟨q, hqp, hql, hqE⟩ | ⟨q, hqg, hqE⟩ | ⟨q, ⟨s, hs, hd'⟩, hqE⟩
      · rw [ha_eq] at hql; have := (hIso x i q hqp hql.le x.1 u₂ (hqE.symm.trans hEq)).2; rw [this] at hge; linarith
      · rw [ha_eq] at hqg; have hqu := (hIso x i u₁ hpos hlt.le x.1 q hqE.symm).2
        have hqg' : a x i ≤ ‖u₁.1 - p.2.1.1‖ := hqu ▸ hqg; linarith
      · have hqu := (hIso x i u₁ hpos hlt.le x.1 q hqE.symm).2; have := hdch p hS s hs
        rw [hqu, dist_eq_norm, norm_sub_rev] at hd'
        have := norm_sub_le_norm_sub_add_norm_sub ((v₀ p).1 + (s * t_max p) • d (y p)) u₁.1 p.2.1.1
        linarith [ha_led x i, hdch0 p]
    · have hnot : (G.C x.1).disc.core u₂ ∉ S_route p := fun hm => Set.disjoint_left.mp (hSroute_Zex p) hm
        (Or.inr (Or.inr (Or.inl ⟨u₂, ⟨by rw [ha_eq]; linarith [ha0 x i], fun h => (hS h).elim⟩, rfl⟩)))
      have := (hIso x i u₁ hpos hlt.le x.1 u₂ ((Φ_route p).toHomeomorph.injective (hEq.trans (hSroute_fix p _ hnot).symm))).2
      rw [this] at hge; linarith
  · exact hw_arr

end PreSlideSeamC3

#print axioms Poincare4DModern.Core.s1pssC3_build_routes

end Poincare4DModern.Core
