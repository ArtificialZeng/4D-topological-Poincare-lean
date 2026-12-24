/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1A_StripAux4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7C1B: Tight Flank Closed Set `Z_flank_tight` & Back-Arc Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1B_ZFlankTight4D`)

Proves `swA0C7C_zflankTight_props`: `Z_flank_tight ⊆ Z_flank`, `IsClosed Z_flank_tight`,
interior flank containment, and disjointness from every `swA0C7BackArc p`.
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

section GroupA0C7C1B

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev A0C7C1BCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- **Tight Flank Closed Set (`swA0C7C_zflankTight_props`)**:
Constructs `Z_flank_tight := Z_flank ∩ ⋃ q, swA0C7CStripMap q '' swA0C7CStripDomEuc`, proving
closedness, interior strip containment, and disjointness from every `swA0C7BackArc p`. -/
theorem swA0C7C_zflankTight_props
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7C1BCap R false i} {CB_ext : ∀ i, A0C7C1BCap R true i}
    {Z_out_env : Set M} {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a k_exp : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub Φ_ch : S2BPuncIdx Sel → Euc4 → M}
    {Z_flank : Set M} {D_1 : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {τ_u σ_n : S2BPuncIdx Sel → Bool} {scale_1 : S2BPuncIdx Sel → ℝ}
    (B1 : SwFinalA0B5Stage1Bundle (sep := sep) (R := R) (CA_ext := CA_ext) (CB_ext := CB_ext)
      Z_out_env R_src a k_exp t_p lam c_tot W_cross Φ_sub Φ_ch Z_flank D_1 τ_u σ_n scale_1) :
    let Z_flank_tight : Set M := Z_flank ∩ ⋃ q : S2BPuncIdx Sel, swA0C7CStripMap S1 Sel t_p lam c_tot q '' swA0C7CStripDomEuc
    Z_flank_tight ⊆ Z_flank ∧ IsClosed Z_flank_tight ∧
    (∀ p, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 < |w 1| → |w 1| < 5 / 8 →
      1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ < 17 / 16 → Φ_sub p w ∈ Z_flank_tight) ∧
    (∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_flank_tight) := by
  intro Z_flank_tight
  have htp_isB (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16) := by
    have h := B1.htp p; cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simpa [swFinalGroupA4IsB, hS] using h
  have htp_half (p : S2BPuncIdx Sel) :
      if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2) := by
    have h := htp_isB p; split_ifs at h ⊢; exact h; exact ⟨h.1, by linarith [h.2]⟩
  have hStrip_eq_Phi (q : S2BPuncIdx Sel) {w : Euc4} (hwU : w ∈ swFinalGroupA4Usub) (hr1 : 1 ≤ ‖euc4SndCLM w‖) :
      swA0C7CStripMap S1 Sel t_p lam c_tot q w = Φ_sub q w := by
    have hr0 : 0 < ‖euc4SndCLM w‖ := by linarith
    let u := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
    have hu1 : ‖u‖ = 1 := by dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    have hrec : euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], ‖euc4SndCLM w‖ • u) = w := by
      have h1 : ‖euc4SndCLM w‖ • u = euc4SndCLM w := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [h1]; ext i; fin_cases i <;> rfl
    have hEv := B1.hEval q (w 0) (w 1) ‖euc4SndCLM w‖ u (by linarith) hu1; rw [hrec] at hEv
    unfold swA0C7CStripMap swA0B5F1StripPt; cases hB : swFinalGroupA4IsB Sel q <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hEv.1 hB).symm
    · exact (hEv.2 hB).symm
  have hStrip_cont (q : S2BPuncIdx Sel) : ContinuousOn (swA0C7CStripMap S1 Sel t_p lam c_tot q) swA0C7CStripDomEuc := by
    have hpar : S1.isParTorus (swFinalGroupA4Tor Sel q).1 (swFinalGroupA4Tor Sel q).2 :=
      (s2bParBranchTorusIdx (Sel.partner q.1 q.2).1).2.2
    cases hk : S1.kind (swFinalGroupA4Tor Sel q).1 (swFinalGroupA4Tor Sel q).2 with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      let g_raw : Euc4 → Euc4 := fun w =>
        let u := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
        if swFinalGroupA4IsB Sel q then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
            (rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (‖euc4SndCLM w‖ - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0))
            (rotAngle2D (w 1) torusAntiE0) ((1 + c_tot q * (‖euc4SndCLM w‖ - 1)) • u)
      have hEq : Set.EqOn (swA0C7CStripMap S1 Sel t_p lam c_tot q)
          ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap sgn α ρ ∘ g_raw) swA0C7CStripDomEuc := fun w hw => by
        obtain ⟨hv_ct, _, hfar, _, hmap⟩ := swA0C7C_stripPt_far_and_v B1.hlam B1.hct htp_isB q hw.1 (hw.2.2.1.trans (by norm_num)) hw.2.2.2.1 (hw.2.2.2.2.trans (by norm_num))
        rw [hmap, B1.hParEq q l sgn α ρ hα hρ0 hρ hA hB hk _ _ _ hfar hv_ct]
        dsimp only [Function.comp_apply, g_raw]; cases swFinalGroupA4IsB Sel q <;> rfl
      have hg_cont : ContinuousOn g_raw swA0C7CStripDomEuc := by
        have hrot_c (f : Euc4 → ℝ) (hf : Continuous f) (v₀ : Euc 2) : Continuous (fun w => rotAngle2D (f w) v₀) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
            fin_cases i
            · exact ((Real.continuous_cos.comp hf).mul continuous_const).sub ((Real.continuous_sin.comp hf).mul continuous_const)
            · exact ((Real.continuous_sin.comp hf).mul continuous_const).add ((Real.continuous_cos.comp hf).mul continuous_const))
        have hu_c : ContinuousOn (fun w : Euc4 => ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w) swA0C7CStripDomEuc :=
          (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun w hw => by linarith [hw.2.2.2.1]).smul euc4SndCLM.continuous.continuousOn
        have hsc_c : ContinuousOn (fun w : Euc4 => 1 + c_tot q * (‖euc4SndCLM w‖ - 1)) swA0C7CStripDomEuc :=
          (continuous_const.add (continuous_const.mul (euc4SndCLM.continuous.norm.sub continuous_const))).continuousOn
        have ht_c (f₁ f₂ f₃ : Euc4 → Euc 2) (h1 : ContinuousOn f₁ swA0C7CStripDomEuc) (h2 : ContinuousOn f₂ swA0C7CStripDomEuc)
            (h3 : ContinuousOn f₃ swA0C7CStripDomEuc) : ContinuousOn (fun w => torusThickMap (f₁ w) (f₂ w) (f₃ w)) swA0C7CStripDomEuc := by
          unfold torusThickMap
          have hv0 : ContinuousOn (fun w => (f₃ w) 0) swA0C7CStripDomEuc := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn h3
          have hv1 : ContinuousOn (fun w => (f₃ w) 1) swA0C7CStripDomEuc := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn h3
          exact euc2ProdToEuc4CLM.continuous.comp_continuousOn
            (((continuousOn_const.add (continuousOn_const.mul hv0)).smul h1).prodMk
              ((continuousOn_const.add (continuousOn_const.mul hv1)).smul h2))
        dsimp only [g_raw]; split_ifs
        · exact ht_c _ _ _
            (hrot_c _ (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)) _).continuousOn
            (hrot_c _ (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous) _).continuousOn
            (hsc_c.smul ((tgReflX2D false).continuous.comp_continuousOn hu_c))
        · exact ht_c _ _ _
            (hrot_c _ (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous) _).continuousOn
            (hrot_c _ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous _).continuousOn
            (hsc_c.smul hu_c)
      have hgm : ∀ w ∈ swA0C7CStripDomEuc, g_raw w ∈ swarmParTorusOpenDom := fun w hw => by
        have h := (swA0C7C_stripPt_far_and_v B1.hlam B1.hct htp_isB q hw.1 (hw.2.2.1.trans (by norm_num)) hw.2.2.2.1 (hw.2.2.2.2.trans (by norm_num))).2.2.2.1
        dsimp only [g_raw]; cases hB' : swFinalGroupA4IsB Sel q <;> simpa [hB'] using h
      exact ((((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).comp
        ((contDiffOn_swarmParTorusMap sgn hα hρ0 hρ).continuousOn.comp hg_cont hgm)
        fun w hw => ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ (hgm w hw)))).congr hEq
  have hK_cl (q : S2BPuncIdx Sel) : IsClosed (swA0C7CStripMap S1 Sel t_p lam c_tot q '' swA0C7CStripDomEuc) :=
    (swA0C7C_stripDom_isCompact.image_of_continuousOn (hStrip_cont q)).isClosed
  have hK_sub_cl (q : S2BPuncIdx Sel) :
      swA0C7CStripMap S1 Sel t_p lam c_tot q '' swA0C7CStripDomEuc ⊆ closure (Φ_sub q '' swFinalGroupA4Usub) := by
    rintro _ ⟨w, hw, rfl⟩
    let wn : ℕ → Euc4 := fun n => WithLp.toLp 2 ![((1 : ℝ) - ((n : ℝ) + 2)⁻¹) * w 0, w 1, w 2, w 3]
    have hwn_dom (n : ℕ) : wn n ∈ swA0C7CStripDomEuc := by
      have h01 : 0 ≤ (1 : ℝ) - ((n : ℝ) + 2)⁻¹ ∧ (1 : ℝ) - ((n : ℝ) + 2)⁻¹ < 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact ⟨by rw [sub_nonneg, inv_le_one_iff₀]; right; linarith, by linarith [inv_pos.mpr hpos]⟩
      have hs : euc4SndCLM (wn n) = euc4SndCLM w := by ext i; fin_cases i <;> rfl
      refine ⟨?_, by change 3 / 8 ≤ |w 1|; exact hw.2.1, by change |w 1| ≤ 5 / 8; exact hw.2.2.1,
        by rw [hs]; exact hw.2.2.2.1, by rw [hs]; exact hw.2.2.2.2⟩
      change |((1 : ℝ) - ((n : ℝ) + 2)⁻¹) * w 0| ≤ 3 / 16
      rw [abs_mul, abs_of_nonneg h01.1]; nlinarith [hw.1, abs_nonneg (w 0)]
    have hwn_U (n : ℕ) : wn n ∈ swFinalGroupA4Usub := by
      have h01 : 0 ≤ (1 : ℝ) - ((n : ℝ) + 2)⁻¹ ∧ (1 : ℝ) - ((n : ℝ) + 2)⁻¹ < 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact ⟨by rw [sub_nonneg, inv_le_one_iff₀]; right; linarith, by linarith [inv_pos.mpr hpos]⟩
      have hs : euc4SndCLM (wn n) = euc4SndCLM w := by ext i; fin_cases i <;> rfl
      refine ⟨?_, by change |w 1| < 11 / 16; linarith [hw.2.2.1], by rw [hs]; linarith [hw.2.2.2.2]⟩
      change |((1 : ℝ) - ((n : ℝ) + 2)⁻¹) * w 0| < 3 / 16
      rw [abs_mul, abs_of_nonneg h01.1]
      rcases eq_or_lt_of_le (abs_nonneg (w 0)) with h0 | h0
      · rw [← h0, mul_zero]; norm_num
      · nlinarith [hw.1]
    have hwn_lim : Tendsto wn atTop (𝓝 w) := by
      have hcoord : Tendsto (fun n (i : Fin 4) => (wn n) i) atTop (𝓝 (fun i : Fin 4 => w i)) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [wn] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (w 0))
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.tendsto _).comp hcoord
    have hlim_m : Tendsto (fun n => swA0C7CStripMap S1 Sel t_p lam c_tot q (wn n)) atTop
        (𝓝 (swA0C7CStripMap S1 Sel t_p lam c_tot q w)) :=
      ((hStrip_cont q).continuousWithinAt hw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hwn_lim (Eventually.of_forall hwn_dom))
    exact mem_closure_of_tendsto hlim_m (Eventually.of_forall fun n =>
      ⟨wn n, hwn_U n, (hStrip_eq_Phi q (hwn_U n) (hwn_dom n).2.2.2.1).symm⟩)
  refine ⟨inter_subset_left, B1.hZf.1.inter ((B1.hlf.closure.subset hK_sub_cl).isClosed_iUnion hK_cl),
    fun p w hwU h38 h58 h1 h17 => ⟨B1.hZf.2.2.2 p w hwU h38.le h58.le h1.le, Set.mem_iUnion.mpr ⟨p, w,
      ⟨hwU.1.le, h38.le, h58.le, h1.le, h17.le⟩, hStrip_eq_Phi p hwU h1.le⟩⟩, fun p => ?_⟩
  rw [Set.disjoint_left]; rintro m ⟨z, hz, rfl⟩ ⟨_, hU⟩
  rcases Set.mem_iUnion.mp hU with ⟨q, w, hw, hEq⟩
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
      obtain ⟨hv_ct, hv54, hfarw, hmw, hSmap⟩ :=
        swA0C7C_stripPt_far_and_v B1.hlam B1.hct htp_isB q hw.1 (hw.2.2.1.trans (by norm_num)) hw.2.2.2.1 (hw.2.2.2.2.trans (by norm_num))
      have hS_par := hSmap.trans (B1.hParEq q l sgn α ρ hα hρ0 hρ hA hB hk_q _ _ _ hfarw hv_ct)
      have hz_U := swA0C7_backArcDom_sub_Uback _ hz
      obtain ⟨_, _, hnvz54, hnvz_ct, hfarz, _⟩ := swA0C7_backCoord_mem_and_far _ (B1.hlam p) (B1.hct p) (htp_half p) hz_U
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
        (hS_par.symm.trans (hEq.trans hPsi_par))
      have hinj := swA0C7_swarmParTorusMap_inj_thick sgn hα hρ0 hρ
        (mem_sphere_zero_iff_norm.mp (Subtype.property _)) (mem_sphere_zero_iff_norm.mp (Subtype.property _))
        (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hv54)
        (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hv54)
        (mem_sphere_zero_iff_norm.mp θz.2) (mem_sphere_zero_iff_norm.mp φz.2)
        (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (0 : Fin 2)).trans_lt hnvz54)
        (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (1 : Fin 2)).trans_lt hnvz54) hpar_eq
      have hθEq := hinj.1; have hφEq := hinj.2.1
      cases hBp : swFinalGroupA4IsB Sel p <;> cases hBq : swFinalGroupA4IsB Sel q
      · by_cases hpq : p = q
        · subst hpq
          have hφ' : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (z 1) torusBaseE0 := by
            simpa [φz, wz, swA0C7BackCoord, hBp] using hφEq
          have hpi_eq : rotAngle2D (z 1) torusBaseE0 = rotAngle2D (z 1 + Real.pi) torusAntiE0 := by
            ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
          rw [hpi_eq] at hφ'
          have hdiff : rotAngle2D (z 1 - w 1 + Real.pi) torusAntiE0 = torusAntiE0 := by
            have h1 := congrArg (rotAngle2D (-(w 1))) hφ'
            rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
          have hcos : Real.cos (z 1 - w 1) = -1 := by
            have h0 := congrArg (fun v : Euc 2 => v 0) hdiff; simp [rotAngle2D, torusAntiE0, Real.cos_add_pi] at h0; linarith
          have hz1 := abs_le.mp (by simpa [swA0C7BackL, hBp] using hz.2.1)
          have hzw : |z 1 - w 1| < Real.pi := by have := abs_le.mp hw.2.2.1; rw [abs_lt]; constructor <;> linarith
          have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, hzw.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hzw
          rw [Real.cos_abs, Real.cos_pi] at hlt; linarith
        · have hθ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
            have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
              simpa [θz, wz, swA0C7BackCoord, hBp, hBq] using hθEq
            rwa [swA0C7_rotAngle2D_add] at h1
          have htpP := htp_isB p; rw [hBp] at htpP; simp only [Bool.false_eq_true, ↓reduceIte] at htpP
          have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [Bool.false_eq_true, ↓reduceIte] at htpQ
          have h1 : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (B1.hlam p).1]; nlinarith [(B1.hlam p).1, hz.1]
          have h2 : |lam q * w 0| ≤ 3 * lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
          have ha_eq := swA0C7C_rotBase_inj
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, htpP.1, htpP.2, (B1.hlam p).1, Real.pi_gt_three]) hθ'
          have hsep' := B1.hsep p q hpq (swA0C7C_samePartner_of_tor_isB htor.symm (by rw [hBp, hBq]))
          have hd : |t_p p - t_p q| ≤ lam p / 16 + 3 * lam q / 16 := by
            rw [show t_p p - t_p q = lam q * w 0 - lam p * z 0 by linarith]; exact (abs_sub _ _).trans (by linarith)
          linarith [(B1.hlam p).1, (B1.hlam q).1]
      · have hθ' : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
          simpa [θz, wz, swA0C7BackCoord, hBp, hBq] using hθEq
        have htpP := htp_isB p; rw [hBp] at htpP; simp only [Bool.false_eq_true, ↓reduceIte] at htpP
        have h1 : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (B1.hlam p).1]; nlinarith [(B1.hlam p).1, hz.1]
        have hz_bd : -(3 / 4 : ℝ) ≤ t_p p + lam p * z 0 ∧ t_p p + lam p * z 0 ≤ -(11 / 16) :=
          ⟨by linarith [(abs_le.mp h1).1, htpP.1, (B1.hlam p).1], by linarith [(abs_le.mp h1).2, htpP.2, (B1.hlam p).1]⟩
        rcases le_abs.mp hw.2.1 with hpos | hneg
        · have hrot : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 =
              rotAngle2D (swV3BGlue06ThetaAng (w 1) - Real.pi) torusBaseE0 := by
            ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_sub_pi, Real.sin_sub_pi]
          rw [hrot] at hθ'
          have hw1_le : w 1 ≤ 5 / 8 := (abs_le.mp hw.2.2.1).2
          have ha_eq := swA0C7C_rotBase_inj
            (by unfold swV3BGlue06ThetaAng; rw [abs_lt]; constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2])
            (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]) hθ'
          unfold swV3BGlue06ThetaAng at ha_eq; linarith [Real.pi_gt_d2]
        · have hrot : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 =
              rotAngle2D (swV3BGlue06ThetaAng (w 1) + Real.pi) torusBaseE0 := by
            ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add_pi, Real.sin_add_pi]
          rw [hrot] at hθ'
          have hw1_lo : -(5 / 8 : ℝ) ≤ w 1 := (abs_le.mp hw.2.2.1).1
          have ha_eq := swA0C7C_rotBase_inj
            (by unfold swV3BGlue06ThetaAng; rw [abs_lt]; constructor <;> linarith [Real.pi_gt_d2, Real.pi_lt_d2])
            (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]) hθ'
          unfold swV3BGlue06ThetaAng at ha_eq; linarith [Real.pi_gt_d2]
      · have hθ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
          have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
            simpa [θz, wz, swA0C7BackCoord, hBp, hBq] using hθEq
          rwa [swA0C7_rotAngle2D_add] at h1
        have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [Bool.false_eq_true, ↓reduceIte] at htpQ
        have h2 : |lam q * w 0| ≤ 3 * lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
        have hz1 := abs_le.mp (by simpa [swA0C7BackL, hBp] using hz.2.1)
        have ha_eq := swA0C7C_rotBase_inj
          (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
          (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]) hθ'
        linarith [(abs_le.mp h2).1, htpQ.1, (B1.hlam q).1, Real.pi_lt_d2]
      · by_cases hpq : p = q
        · subst hpq
          have hθ' : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 = rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
            simpa [θz, wz, swA0C7BackCoord, hBp] using hθEq
          have hpi_eq : rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 = rotAngle2D (-(19 / 16) + (25 / 6) * z 1 + Real.pi) torusAntiE0 := by
            ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
          rw [hpi_eq] at hθ'
          have hdiff : rotAngle2D ((25 / 6) * (z 1 - w 1) + Real.pi) torusAntiE0 = torusAntiE0 := by
            have h1 := congrArg (rotAngle2D (-swV3BGlue06ThetaAng (w 1))) hθ'
            rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
            have hsub : -(19 / 16) + (25 / 6) * z 1 + Real.pi + -swV3BGlue06ThetaAng (w 1) = (25 / 6) * (z 1 - w 1) + Real.pi := by
              unfold swV3BGlue06ThetaAng; ring
            rw [hsub] at h1; exact h1.symm
          have hcos : Real.cos ((25 / 6) * (z 1 - w 1)) = -1 := by
            have h0 := congrArg (fun v : Euc 2 => v 0) hdiff; simp [rotAngle2D, torusAntiE0, Real.cos_add_pi] at h0; linarith
          have hz1 := abs_le.mp (by simpa [swA0C7BackL, hBp] using hz.2.1)
          have hzw : |(25 / 6) * (z 1 - w 1)| < Real.pi := by have := abs_le.mp hw.2.2.1; rw [abs_lt]; constructor <;> linarith
          have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, hzw.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hzw
          rw [Real.cos_abs, Real.cos_pi] at hlt; linarith
        · have hφ' : rotAngle2D (t_p q + lam q * w 0) torusBaseE0 = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
            have h1 : rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0) = rotAngle2D (t_p p + lam p * z 0) torusBaseE0 := by
              simpa [φz, wz, swA0C7BackCoord, hBp, hBq] using hφEq
            rwa [swA0C7_rotAngle2D_add] at h1
          have htpP := htp_isB p; rw [hBp] at htpP; simp only [↓reduceIte] at htpP
          have htpQ := htp_isB q; rw [hBq] at htpQ; simp only [↓reduceIte] at htpQ
          have h1 : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (B1.hlam p).1]; nlinarith [(B1.hlam p).1, hz.1]
          have h2 : |lam q * w 0| ≤ 3 * lam q / 16 := by rw [abs_mul, abs_of_pos (B1.hlam q).1]; nlinarith [(B1.hlam q).1, hw.1]
          have ha_eq := swA0C7C_rotBase_inj
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, htpQ.1, htpQ.2, (B1.hlam q).1, Real.pi_gt_three])
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, htpP.1, htpP.2, (B1.hlam p).1, Real.pi_gt_three]) hφ'
          have hsep' := B1.hsep p q hpq (swA0C7C_samePartner_of_tor_isB htor.symm (by rw [hBp, hBq]))
          have hd : |t_p p - t_p q| ≤ lam p / 16 + 3 * lam q / 16 := by
            rw [show t_p p - t_p q = lam q * w 0 - lam p * z 0 by linarith]; exact (abs_sub _ _).trans (by linarith)
          linarith [(B1.hlam p).1, (B1.hlam q).1]
  · have hm_tor := swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) B1.hlam B1.hct htp_half p ⟨z, hz, rfl⟩
    have hr0 : 0 < ‖euc4SndCLM w‖ := by linarith [hw.2.2.2.1]
    have hu1 : ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    exact B1.hStrip_otherTor q (w 0) (w 1) ‖euc4SndCLM w‖ (‖euc4SndCLM w‖⁻¹ • euc4SndCLM w)
      hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hu1 (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2
      (Ne.symm htor) (by change swA0C7CStripMap S1 Sel t_p lam c_tot q w ∈ _; rw [hEq]; exact hm_tor)

end GroupA0C7C1B

#print axioms Poincare4DModern.Core.swA0C7C_zflankTight_props

end Poincare4DModern.Core
