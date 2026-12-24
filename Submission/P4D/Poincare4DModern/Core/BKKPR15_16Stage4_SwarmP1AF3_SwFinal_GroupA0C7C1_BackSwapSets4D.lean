/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1B_ZFlankTight4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7C1: Two-Step `δ₀ → δ₁` Back-Arc Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1_BackSwapSets4D`)

Runs the two-step `δ₀ → δ₁` clearance scheme (`B`-partners first, then `A`-partners avoiding fixed
`B` end-flanks) so that the lifted back-arc swap supports in `GroupA0C7C` are globally pairwise
disjoint across all `p ≠ q`, including opposite-partner crossings on the same torus.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GroupA0C7C1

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

private abbrev A0C7C1Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Two-Step `δ₀ → δ₁` Back-Arc Clearance (`swA0C7C_twoStep_delta_back`)**:
Step 1 avoids `Z_core`, `Z_flank_tight`, and `K_end_closed q` for `q ≠ p ∧ (isB q = false ∨ isB p = true)`;
Step 2 fixes B-partner `δ₀` and avoids `K_end_B_fixed q` for A-partners, giving globally pairwise disjoint
back-arc middle shells that also clear all other crossings' end-flanks. -/
theorem swA0C7C_twoStep_delta_back
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7C1Cap R false i} {CB_ext : ∀ i, A0C7C1Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_flank_tight Z_core : Set M} {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Z_flank : Set M} {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (hZout_cl : IsClosed Z_out_env)
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1)
    (hZft_cl : IsClosed Z_flank_tight)
    (hZft_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_flank_tight)
    (hZcore_cl : IsClosed Z_core)
    (hZcore_S1 : ∀ l : Qv.Q.S.κ, Disjoint Z_core (S1.T l).stage.toThickened.thickening) :
    ∃ δ_back : S2BPuncIdx Sel → ℝ,
      (∀ p, 0 < δ_back p ∧ δ_back p ≤ 1 / 64) ∧
      (∀ p, ∀ z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p),
        let m := swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z
        m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env (swFinalGroupF_owner Sel (true, p)) ∧
        m ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p ∧
        m ∉ v6StepDKbB Qv ∧
        (∀ l : Qv.Q.S.κ, m ∉ (S1.T l).stage.toThickened.thickening) ∧
        m ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core ∧
        m ∉ Z_core ∧ m ∉ Z_flank_tight ∧
        m ∉ Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8} ∧
        (∀ q, q ≠ p → swFinalGroupA4IsB Sel q = false ∨ swFinalGroupA4IsB Sel p = true →
          m ∉ Φ_sub q '' swA0C7CEndDomClosed) ∧
        (swFinalGroupA4IsB Sel p = false → ∀ q, swFinalGroupA4IsB Sel q = true →
          m ∉ Φ_sub q '' swA0C7CEndDomBFixed (δ_back q))) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
        swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ''
          swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel =>
        swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) ''
          swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p)) := by
  have htp_half (p : S2BPuncIdx Sel) :
      if ((Sel.partner p.1 p.2).1).2.1.isLeft then -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := by
    have h := B1.htp p; split_ifs at h ⊢; exact ⟨h.1, by linarith [h.2]⟩; exact h
  have htp_isB (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16) := by
    have h := B1.htp p; cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simpa [swFinalGroupA4IsB, hS] using h
  have htp_isB_half (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2) := by
    have h := htp_isB p; split_ifs at h ⊢; exact h; exact ⟨h.1, by linarith [h.2]⟩
  have hEnd_sub_U : swA0C7CEndDomClosed ⊆ swFinalGroupA4Usub := fun _ hw =>
    ⟨by linarith [hw.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2.2]⟩
  have hEnd_cl (q : S2BPuncIdx Sel) : IsClosed (Φ_sub q '' swA0C7CEndDomClosed) :=
    (swA0C7C_endDom_isCompact.image_of_continuousOn ((B1.hcd q).continuousOn.mono hEnd_sub_U)).isClosed
  have hArc_sub_S1 (p : S2BPuncIdx Sel) :
      swA0C7BackArc S1 Sel t_p lam c_tot p ⊆ (S1.T (swFinalGroupA4Tor Sel p).1).stage.toThickened.thickening := by
    intro m hm; rw [S1.stage1_thickening_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨_, swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) B1.hlam B1.hct htp_isB_half p hm⟩)
  have hZout_arc (p : S2BPuncIdx Sel) : Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_out_env :=
    (B1.hZout_tori _ _).mono_left (swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) B1.hlam B1.hct htp_isB_half p)
  have hZcore_arc (p : S2BPuncIdx Sel) : Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_core :=
    (hZcore_S1 _).symm.mono_left (hArc_sub_S1 p)
  have hEnd_disj_arc (p q : S2BPuncIdx Sel) (hpq : q ≠ p)
      (hAB : swFinalGroupA4IsB Sel q = false ∨ swFinalGroupA4IsB Sel p = true) :
      Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Φ_sub q '' swA0C7CEndDomClosed) := by
    rw [Set.disjoint_left]; rintro m ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    by_cases htor : swFinalGroupA4Tor Sel q = swFinalGroupA4Tor Sel p
    · have hpar_q : S1.isParTorus (swFinalGroupA4Tor Sel q).1 (swFinalGroupA4Tor Sel q).2 :=
        (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).2.2
      cases hk_q : S1.kind (swFinalGroupA4Tor Sel q).1 (swFinalGroupA4Tor Sel q).2 with
      | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk_q] at hpar_q
      | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
        have hk : ∃ hAp hBp, S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hAp hBp := by
          suffices ∀ t₁ t₂ : Σ k, Fin (S1.C k).g, t₁ = t₂ →
              ∀ hA₁ hB₁, S1.kind t₁.1 t₁.2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA₁ hB₁ →
              ∃ hA₂ hB₂, S1.kind t₂.1 t₂.2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA₂ hB₂ from
            this _ _ htor hA hB hk_q
          rintro t _ rfl hA₁ hB₁ h; exact ⟨hA₁, hB₁, h⟩
        obtain ⟨hAp, hBp_k, hk⟩ := hk
        have hr0 : 0 < ‖euc4SndCLM w‖ := by linarith [hw.2.2.2.1]
        let u := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
        have hu1 : ‖u‖ = 1 := by dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
        have hrec : euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], ‖euc4SndCLM w‖ • u) = w := by
          have h1 : ‖euc4SndCLM w‖ • u = euc4SndCLM w := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
          rw [h1]; ext i; fin_cases i <;> rfl
        have hPhi_eq_S : Φ_sub q w = swA0C7CStripMap S1 Sel t_p lam c_tot q w := by
          have hEv := B1.hEval q (w 0) (w 1) ‖euc4SndCLM w‖ u (by linarith [hw.2.2.2.1]) hu1; rw [hrec] at hEv
          unfold swA0C7CStripMap swA0B5F1StripPt; cases hBq' : swFinalGroupA4IsB Sel q <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hEv.1 hBq'
          · exact hEv.2 hBq'
        obtain ⟨hv_ct, hv54, hfarw, hmw, hSmap⟩ :=
          swA0C7C_stripPt_far_and_v B1.hlam B1.hct htp_isB q (hw.1.trans (by norm_num)) hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
        have hPhi_par := (hPhi_eq_S.trans hSmap).trans (B1.hParEq q l sgn α ρ hα hρ0 hρ hA hB hk_q _ _ _ hfarw hv_ct)
        obtain ⟨_, _, hnvz54, hnvz_ct, hfarz, _⟩ := swA0C7_backCoord_mem_and_far _ (B1.hlam p) (B1.hct p) (htp_isB_half p) (swA0C7_backArcDom_sub_Uback _ hz)
        set wz := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z
        let θz : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod wz).1 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        let φz : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod wz).1 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        have hPsi_par : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z =
            (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θz.1 φz.1 (euc4ToEuc2Prod wz).2)) := by
          rw [swA0C7_psiBack_eq_torAngleChart]; exact B1.hParEq p l sgn α ρ hα hρ0 hρ hAp hBp_k hk θz φz _ hfarz hnvz_ct
        have hmz : torusThickMap θz.1 φz.1 (euc4ToEuc2Prod wz).2 ∈ swarmParTorusOpenDom := by
          have h0 : |(euc4ToEuc2Prod wz).2 0| < 5 / 4 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (0 : Fin 2)).trans_lt hnvz54
          have h1 : |(euc4ToEuc2Prod wz).2 1| < 5 / 4 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (1 : Fin 2)).trans_lt hnvz54
          obtain ⟨_, _, h3, hm⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θz.2) (mem_sphere_zero_iff_norm.mp φz.2)
            (h0.trans (by norm_num)) (h1.trans (by norm_num))
          exact ⟨hm, by change |(torusThickInvV _) 0| < _ ∧ _; rw [h3]; exact ⟨h0, h1⟩⟩
        have hpar_eq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmw))
          (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmz))
          (hPhi_par.symm.trans (hEq.trans hPsi_par))
        have hinj := swA0C7_swarmParTorusMap_inj_thick sgn hα hρ0 hρ
          (mem_sphere_zero_iff_norm.mp (Subtype.property _)) (mem_sphere_zero_iff_norm.mp (Subtype.property _))
          (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hv54)
          (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hv54)
          (mem_sphere_zero_iff_norm.mp θz.2) (mem_sphere_zero_iff_norm.mp φz.2)
          (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (0 : Fin 2)).trans_lt hnvz54)
          (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (1 : Fin 2)).trans_lt hnvz54) hpar_eq
        cases hBp : swFinalGroupA4IsB Sel p <;> cases hBq : swFinalGroupA4IsB Sel q
        · have hθ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
            have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
              simpa [θz, wz, swA0C7BackCoord, hBp, hBq] using hinj.1
            rwa [swA0C7_rotAngle2D_add] at h1
          have htpP := htp_isB p; rw [hBp] at htpP; simp only [Bool.false_eq_true, ↓reduceIte] at htpP
          have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [Bool.false_eq_true, ↓reduceIte] at htpQ
          have h1 : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (B1.hlam p).1]; nlinarith [(B1.hlam p).1, hz.1]
          have h2 : |lam q * w 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
          have ha_eq := swA0C7C_rotBase_inj
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, htpP.1, htpP.2, (B1.hlam p).1, Real.pi_gt_three]) hθ'
          have hsep' := B1.hsep p q hpq.symm (swA0C7C_samePartner_of_tor_isB htor.symm (by rw [hBp, hBq]))
          have hd : |t_p p - t_p q| ≤ lam p / 16 + lam q / 16 := by
            rw [show t_p p - t_p q = lam q * w 0 - lam p * z 0 by linarith]; exact (abs_sub _ _).trans (by linarith)
          linarith [(B1.hlam p).1, (B1.hlam q).1]
        · simp [hBp, hBq] at hAB
        · have hθ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
            have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
              simpa [θz, wz, swA0C7BackCoord, hBp, hBq] using hinj.1
            rwa [swA0C7_rotAngle2D_add] at h1
          have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [Bool.false_eq_true, ↓reduceIte] at htpQ
          have h2 : |lam q * w 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
          have hz1 := abs_le.mp (by simpa [swA0C7BackL, hBp] using hz.2.1)
          have ha_eq := swA0C7C_rotBase_inj
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
            (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]) hθ'
          linarith [(abs_le.mp h2).1, htpQ.1, (B1.hlam q).1, Real.pi_lt_d2]
        · have hφ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
            have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
              simpa [φz, wz, swA0C7BackCoord, hBp, hBq] using hinj.2.1
            rwa [swA0C7_rotAngle2D_add] at h1
          have htpP := htp_isB p; rw [hBp] at htpP; simp only [↓reduceIte] at htpP
          have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [↓reduceIte] at htpQ
          have h1 : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (B1.hlam p).1]; nlinarith [(B1.hlam p).1, hz.1]
          have h2 : |lam q * w 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
          have ha_eq := swA0C7C_rotBase_inj
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, htpP.1, htpP.2, (B1.hlam p).1, Real.pi_gt_three]) hφ'
          have hsep' := B1.hsep p q hpq.symm (swA0C7C_samePartner_of_tor_isB htor.symm (by rw [hBp, hBq]))
          have hd : |t_p p - t_p q| ≤ lam p / 16 + lam q / 16 := by
            rw [show t_p p - t_p q = lam q * w 0 - lam p * z 0 by linarith]; exact (abs_sub _ _).trans (by linarith)
          linarith [(B1.hlam p).1, (B1.hlam q).1]
    · rcases eq_or_lt_of_le hw.2.2.2.1 with h1 | hgt1
      · have hq_tor := (B1.hMod q w (hEnd_sub_U hw)).mpr h1.symm.le; rw [hEq] at hq_tor
        have hp_tor := swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) B1.hlam B1.hct htp_isB_half p ⟨z, hz, rfl⟩
        rcases htp' : swFinalGroupA4Tor Sel p with ⟨kp, jp⟩; rcases htq' : swFinalGroupA4Tor Sel q with ⟨kq, jq⟩
        rw [htp'] at hp_tor; rw [htq'] at hq_tor
        by_cases hk : kp = kq
        · subst hk; exact Set.disjoint_left.mp ((S1.t kp).htor_pw fun h => htor (by rw [htp', htq']; exact congrArg (Sigma.mk kp) h)) hq_tor hp_tor
        · exact Set.disjoint_left.mp (S1.torus_pw_cross (Ne.symm hk))
            (Set.mem_iUnion.mpr ⟨jq, hq_tor⟩) (Set.mem_iUnion.mpr ⟨jp, hp_tor⟩)
      · exact (B1.hExt q w (hEnd_sub_U hw) hgt1).1 (swFinalGroupA4Tor Sel p).1 (hEq.symm ▸ hArc_sub_S1 p ⟨z, hz, rfl⟩)
  let Z_step1 (p : S2BPuncIdx Sel) : Set M :=
    Z_core ∪ ⋃ q : {q : S2BPuncIdx Sel // q ≠ p ∧ (swFinalGroupA4IsB Sel q = false ∨ swFinalGroupA4IsB Sel p = true)},
      Φ_sub q.1 '' swA0C7CEndDomClosed
  have hZs1_cl (p : S2BPuncIdx Sel) : IsClosed (Z_step1 p) :=
    hZcore_cl.union (((B1.hlf.comp_injective Subtype.val_injective).subset fun q =>
      Set.image_mono hEnd_sub_U).isClosed_iUnion fun q => hEnd_cl q.1)
  have hZs1_arc (p : S2BPuncIdx Sel) : Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Z_step1 p) :=
    (hZcore_arc p).union_right (Set.disjoint_iUnion_right.mpr fun q => hEnd_disj_arc p q.1 q.2.1 q.2.2)
  obtain ⟨δ₀, hδ0_bd, hδ0_cl, hδ0_pw, hδ0_lf⟩ := swA0C7_backArc_clear_pw_lf_baseRoom hFull h04A
    B1.hlam B1.hct htp_half B1.hsep B1.hMod B1.hEval B1.hParEq
    hZout_cl hZout_arc hZft_cl hZft_arc hZs1_cl hZs1_arc
  have hBfix_sub_end (q : S2BPuncIdx Sel) : swA0C7CEndDomBFixed (δ₀ q) ⊆ swA0C7CEndDomClosed := fun w hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith [hw.2.2.2.1, (hδ0_bd q).1, norm_nonneg (euc4SndCLM w)], hw.2.2.2.2⟩
  have hBfix_cl (q : S2BPuncIdx Sel) : IsClosed (Φ_sub q '' swA0C7CEndDomBFixed (δ₀ q)) := by
    have hcl : IsClosed (swA0C7CEndDomBFixed (δ₀ q)) :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).inter
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
            ((isClosed_le continuous_const (euc4SndCLM.continuous.norm.pow 2)).inter
              (isClosed_le euc4SndCLM.continuous.norm continuous_const))))
    exact ((swA0C7C_endDom_isCompact.of_isClosed_subset hcl (hBfix_sub_end q)).image_of_continuousOn
      ((B1.hcd q).continuousOn.mono ((hBfix_sub_end q).trans hEnd_sub_U))).isClosed
  let Z_Bfix : Set M := ⋃ q : {q : S2BPuncIdx Sel // swFinalGroupA4IsB Sel q = true}, Φ_sub q.1 '' swA0C7CEndDomBFixed (δ₀ q.1)
  have hZBfix_cl : IsClosed Z_Bfix :=
    ((B1.hlf.comp_injective Subtype.val_injective).subset fun q =>
      Set.image_mono ((hBfix_sub_end q.1).trans hEnd_sub_U)).isClosed_iUnion fun q => hBfix_cl q.1
  have hZBfix_arc (p : S2BPuncIdx Sel) : Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_Bfix :=
    Set.disjoint_iUnion_right.mpr fun q => Set.disjoint_left.mpr fun m hmA ⟨w, hw, hEq⟩ =>
      (B1.hExt q.1 w (hEnd_sub_U (hBfix_sub_end q.1 hw))
        (by nlinarith [hw.2.2.2.1, (hδ0_bd q.1).1, norm_nonneg (euc4SndCLM w)])).1
        (swFinalGroupA4Tor Sel p).1 (hEq.symm ▸ hArc_sub_S1 p hmA)
  obtain ⟨δ₁, hδ1_bd, hδ1_cl, _, _⟩ := swA0C7_backArc_clear_pw_lf_baseRoom hFull h04A
    B1.hlam B1.hct htp_half B1.hsep B1.hMod B1.hEval B1.hParEq
    hZout_cl hZout_arc hZft_cl hZft_arc (fun _ => hZBfix_cl) hZBfix_arc
  let δ_back : S2BPuncIdx Sel → ℝ := fun p => if swFinalGroupA4IsB Sel p then δ₀ p else min (δ₀ p) (δ₁ p)
  have hδ_le0 (p : S2BPuncIdx Sel) : δ_back p ≤ δ₀ p := by dsimp only [δ_back]; split_ifs; exact le_rfl; exact min_le_left _ _
  have hSub0 (p : S2BPuncIdx Sel) : swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ_back p) ⊆
      swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ₀ p) := fun _ hz =>
    ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, hδ_le0 p]⟩
  refine ⟨δ_back, fun p => by dsimp only [δ_back]; split_ifs; exact hδ0_bd p; exact ⟨lt_min (hδ0_bd p).1 (hδ1_bd p).1, (min_le_left _ _).trans (hδ0_bd p).2⟩,
    fun p z hz => ?_, fun p q hpq => (hδ0_pw hpq).mono (Set.image_mono (hSub0 p)) (Set.image_mono (hSub0 q)),
    hδ0_lf.subset fun p => Set.image_mono (hSub0 p)⟩
  have h0 := hδ0_cl p z (hSub0 p hz)
  refine ⟨h0.1, h0.2.2.2.2.2.2.2, h0.2.1, h0.2.2.1, h0.2.2.2.1,
    fun h => h0.2.2.2.2.1 (Or.inl h), h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1,
    fun q hqp hAB hm => h0.2.2.2.2.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨q, hqp, hAB⟩, hm⟩)), fun hBp q hBq hm => ?_⟩
  have hδ_le1 : δ_back p ≤ δ₁ p := by simp [δ_back, hBp]
  have hz1 : z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) (δ₁ p) := ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
  have hδq : δ_back q = δ₀ q := by simp [δ_back, hBq]
  rw [hδq] at hm
  exact (hδ1_cl p z hz1).2.2.2.2.1 (Set.mem_iUnion.mpr ⟨⟨q, hBq⟩, hm⟩)

end GroupA0C7C1

#print axioms Poincare4DModern.Core.swA0C7C_twoStep_delta_back

end Poincare4DModern.Core
