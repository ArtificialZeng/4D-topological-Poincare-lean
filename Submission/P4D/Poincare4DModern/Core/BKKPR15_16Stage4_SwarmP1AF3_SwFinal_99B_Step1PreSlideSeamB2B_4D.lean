/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamB2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam B2B: `#719` `Z_ramp` Core Clearance & Local Sheet-Lift via IFT -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamB2B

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

private abbrev B2BCap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- `#719` transition-ramp preimage `{|w 0| ≤ 1/16, 5/8 ≤ |w 1| ≤ 21/32, 1 ≤ ‖snd4 w‖ ≤ 17/16}`. -/
def s1pssB2KRamp : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 16 ∧ 5 / 8 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧ 1 ≤ ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ ≤ 17 / 16}

/-- Proves `Z_ramp := ⋃ q, Φ_sub q '' s1pssB2KRamp` is closed and disjoint from every `G.C z` core
without any circular dependence on `Φ_ch`! -/
theorem s1pssB2_Zramp_closed_and_clear_cores
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, B2BCap R false i} {CB_ext : ∀ i, B2BCap R true i}
    {Z_out_env : Set M} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p)
    (hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p)
    (hcd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hlf : LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub))
    (hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))))
    (hRampClear : ∀ p, ∀ z ∈ swFinalGroupA4Usub, |z 0| ≤ 5 / 32 → 3 / 8 ≤ |z 1| → |z 1| ≤ 21 / 32 →
      1 < ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 47 / 32 → Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core) :
    let Z_ramp : Set M := ⋃ q : S2BPuncIdx Sel, Φ_sub q '' s1pssB2KRamp
    IsClosed Z_ramp ∧
    (∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Disjoint Z_ramp (Set.range (G.C z).disc.core)) ∧
    (∀ q, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 16 → 5 / 8 < |w 1| → |w 1| ≤ 21 / 32 →
      1 < ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 17 / 16 → Φ_sub q w ∈ Z_ramp) := by
  intro Z_ramp
  have hKR_sub : s1pssB2KRamp ⊆ swFinalGroupA4Usub := fun _ hw =>
    ⟨by linarith [hw.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2.2]⟩
  have hKR_cpt : IsCompact s1pssB2KRamp := by
    have hcl : IsClosed s1pssB2KRamp :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).inter
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
            ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
              (isClosed_le euc4SndCLM.continuous.norm continuous_const))))
    exact (s1pss_isCompact_Kext 1).of_isClosed_subset hcl fun w hw =>
      ⟨by linarith [hw.1], by linarith [hw.2.2.1], hw.2.2.2.1, by linarith [hw.2.2.2.2]⟩
  have htp_w : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
      -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
    else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := fun p => by
    have h := htp p; split_ifs at h ⊢
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact h
  refine ⟨(hlf.subset fun q => Set.image_mono hKR_sub).isClosed_iUnion fun q =>
      (hKR_cpt.image_of_continuousOn ((hcd q).continuousOn.mono hKR_sub)).isClosed, ?_,
    fun q w _ h0 h58 h21 h1 h17 => mem_iUnion.mpr ⟨q, w, ⟨h0, h58.le, h21, h1.le, h17⟩, rfl⟩⟩
  intro z; rw [Set.disjoint_left]; rintro _ hm ⟨u, huEq⟩
  rcases mem_iUnion.mp hm with ⟨q, w, hw, rfl⟩
  have hwU := hKR_sub hw
  by_cases hzy : z = (Sel.partner q.1 q.2).1
  · subst hzy
    rcases eq_or_lt_of_le hw.2.2.2.1 with h1 | hgt1
    · have htor : Φ_sub q w ∈ (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 '' modelPuncturedTorus4D :=
        (hMod q w hwU).mpr h1.symm.le
      have hnotlt : ¬ ‖u.1‖ < 1 := fun hlt => G.open_disj (Sel.partner q.1 q.2).1 u (mem_ball_zero_iff.mpr hlt)
        (huEq.symm ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel q).1, by
          rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel q).2, htor⟩)⟩)))
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hnotlt)
      let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hEq_par : Φ_sub q w = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner q.1 q.2).1).map qa :=
        huEq.symm.trans ((G.C (Sel.partner q.1 q.2).1).disc.agrees_boundary qa)
      have hBdry := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner q.1 q.2).1 qa
      have hwK0 : w ∈ s1pssKext 0 := ⟨by linarith [hw.1], by linarith [hw.2.2.1], h1.le, by linarith [h1]⟩
      have hpt_mod : s1pssTarg t_p lam c_tot q w ∈ modelPuncturedTorus4D :=
        s1pss_K0_mem_model (G := G) t_p lam hlam htp_w c_tot q hwK0
      have hEv_targ : Φ_sub q w = (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2
          (s1pssTarg t_p lam c_tot q w) := (s1pssB2Eval_eq_PhiSub hEval q (by linarith)).symm
      have hnB : ‖rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0)‖ = 1 := by
        rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
      have hrot_ne_anti : ∀ θ : ℝ, 0 < |θ| → |θ| < 2 * Real.pi → rotAngle2D θ torusAntiE0 ≠ torusAntiE0 := fun θ h0 h2pi hEq => by
        have hc : Real.cos θ = 1 := by
          have := congrArg (fun v : Euc 2 => v 0) hEq; simp [rotAngle2D, torusAntiE0] at this; linarith
        have hlt : Real.cos |θ| < 1 := by
          by_cases hpi : |θ| ≤ Real.pi
          · have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩) (Set.mem_Icc.mpr ⟨h0.le, hpi⟩) h0
            simpa using this
          · push Not at hpi
            have h1' := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
              (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) (by linarith : (0 : ℝ) < 2 * Real.pi - |θ|)
            rw [Real.cos_zero, Real.cos_two_pi_sub] at h1'; exact h1'
        rw [Real.cos_abs] at hlt; linarith
      cases hB : swFinalGroupA4IsB Sel q
      · have hA_eq : (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c_tot q w) =
            (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (torusBasisAMap qa) := by
          rw [← hEv_targ, hEq_par, hBdry.1 hB]; rfl
        have hmod := (S1.t (swFinalGroupA4Tor Sel q).1).htor_inj (swFinalGroupA4Tor Sel q).2 hpt_mod (torusBasisAMap_mem_model qa) hA_eq
        unfold s1pssTarg torusBasisAMap at hmod
        simp only [hB, Bool.false_eq_true, ↓reduceIte, ← h1, inv_one, one_smul, sub_self, mul_zero, add_zero, qa,
          WithLp.ofLp_zero, Pi.zero_apply, rotAngle2D_zero] at hmod
        have hinv1 := torusThickInv_leftInverse (θ := rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0))
          (φ := rotAngle2D (w 1) torusAntiE0) (v := euc4SndCLM w) hnB (by rw [norm_rotAngle2D, norm_torusAntiE0]) h1.symm.le
        have hinv2 := torusThickInv_leftInverse (θ := u.1) (φ := torusAntiE0) (v := torusBaseE0)
          hu1 norm_torusAntiE0 norm_torusBaseE0.le
        have hφEq := congrArg torusThickInvPhi hmod
        rw [hinv1.2.1, hinv2.2.1] at hφEq
        exact hrot_ne_anti (w 1) (by linarith [hw.2.1]) (by linarith [Real.pi_gt_three, hw.2.2.1]) hφEq
      · have hB_eq : (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c_tot q w) =
            (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (torusBasisBMap qa) := by
          rw [← hEv_targ, hEq_par, hBdry.2 hB]; rfl
        have hmod := (S1.t (swFinalGroupA4Tor Sel q).1).htor_inj (swFinalGroupA4Tor Sel q).2 hpt_mod (torusBasisBMap_mem_model qa) hB_eq
        unfold s1pssTarg torusBasisBMap at hmod
        simp only [hB, ↓reduceIte, ← h1, inv_one, one_smul, sub_self, mul_zero, add_zero, qa,
          WithLp.ofLp_zero, Pi.zero_apply, rotAngle2D_zero] at hmod
        have hnr : ‖tgReflX2D false (euc4SndCLM w)‖ ≤ 1 := by
          have hsq : ‖tgReflX2D false (euc4SndCLM w)‖ ^ 2 = ‖euc4SndCLM w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
          nlinarith only [hsq, norm_nonneg (tgReflX2D false (euc4SndCLM w)), h1]
        have hinv1 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
          (φ := rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM w))
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hnB hnr
        have hinv2 := torusThickInv_leftInverse (θ := torusAntiE0) (φ := u.1) (v := torusAntiE0)
          norm_torusAntiE0 hu1 norm_torusAntiE0.le
        have hθEq := congrArg torusThickInvTheta hmod
        rw [hinv1.1, hinv2.1] at hθEq
        have hang : 0 < |swV3BGlue06ThetaAng (w 1)| ∧ |swV3BGlue06ThetaAng (w 1)| < 2 * Real.pi := by
          have hpi := Real.pi_gt_three; have h1_ge := hw.2.1; have h1_le := abs_le.mp hw.2.2.1
          unfold swV3BGlue06ThetaAng
          rcases le_or_gt 0 (w 1) with hnn | hneg
          · rw [abs_of_nonneg hnn] at h1_ge; rw [abs_of_pos (by linarith)]; constructor <;> linarith
          · rw [abs_of_neg hneg] at h1_ge; rw [abs_of_neg (by linarith)]; constructor <;> linarith
        exact hrot_ne_anti (swV3BGlue06ThetaAng (w 1)) hang.1 hang.2 hθEq
    · exact hRampClear q w hwU (by linarith [hw.1]) (by linarith [hw.2.1]) hw.2.2.1 hgt1 (by linarith [hw.2.2.2.2]) ⟨u, huEq⟩
  · have hBR := hW_base q (hΦW q ⟨w, hwU, rfl⟩)
    exact hBR.2 (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨z, hzy⟩, u, huEq⟩)))))

/-- Converts backward sheet-invariance `∀ᶠ w, Φ_pre⁻¹ (F (0, w)) ∈ C₁.disc.core '' ball v₀ δ` into
forward `hSheet` (`∀ᶠ y in 𝓝 v₀.1, ∃ z ∈ U, z 0 = 0 ∧ z 1 = 0 ∧ Φ_pre (discCoreMap4D C₁.disc y) = F z`)
via the Inverse Function Theorem on `Euc 2`. -/
theorem s1pssB2_hSheet_of_invCore
    {L₁ : Set M} {b₁ : FramedDiskBoundary M L₁}
    (C₁ : SmoothCap4D b₁) (v₀ : ClosedD2) (hv₀_lt1 : ‖v₀.1‖ < 1)
    (Φ_pre : SmoothDiffeo4D M)
    {U : Set Euc4} {F : Euc4 → M} (hU_open : IsOpen U) (h0U : (0 : Euc4) ∈ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hHit : Φ_pre (C₁.disc.core v₀) = F 0)
    (hInvCore : ∀ δ : ℝ, 0 < δ → ∀ᶠ w : Euc 2 in 𝓝 (0 : Euc 2),
      ∃ y : Euc 2, ‖y - v₀.1‖ < δ ∧ Φ_pre.symm (F (euc2ProdToEuc4 (0, w))) = discCoreMap4D C₁.disc y) :
    ∀ᶠ y : Euc 2 in 𝓝 v₀.1, ∃ z ∈ U, z 0 = 0 ∧ z 1 = 0 ∧ Φ_pre (discCoreMap4D C₁.disc y) = F z := by
  classical
  let e₀ := chartAt Euc4 (C₁.disc.core v₀)
  let pv : Euc4 := euc2ProdToEuc4 (v₀.1, 0)
  have hExt_pv : C₁.disc.extMap pv = C₁.disc.core v₀ :=
    C₁.disc.extMap_eq (v₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hE_cd : ContDiffAt ℝ ∞ (e₀ ∘ C₁.disc.extMap) pv := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e₀.open_source.mem_nhds (by rw [hExt_pv]; exact mem_chart_source Euc4 _))).comp pv C₁.disc.contMDiff_extMap.contMDiffAt
  have hE_bij : Function.Bijective (fderiv ℝ (e₀ ∘ C₁.disc.extMap) pv) := by
    have := C₁.bij_fderiv (v₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    simpa [e₀, pv, hExt_pv, handleToEuc4] using this
  let L_e : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ (e₀ ∘ C₁.disc.extMap) pv).toLinearMap hE_bij).toContinuousLinearEquiv
  have hfd_e : HasFDerivAt (e₀ ∘ C₁.disc.extMap) (L_e : Euc4 →L[ℝ] Euc4) pv := by
    have hL : (L_e : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e₀ ∘ C₁.disc.extMap) pv := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hE_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hE_cd.toOpenPartialHomeomorph (e₀ ∘ C₁.disc.extMap) hfd_e (by simp)
  have hpv_src : pv ∈ ph.source := hE_cd.mem_toOpenPartialHomeomorph_source hfd_e (by simp)
  have hph_val : ph pv = e₀ (C₁.disc.core v₀) := by change e₀ (C₁.disc.extMap pv) = _; rw [hExt_pv]
  have hph_inv : ContDiffAt ℝ ∞ ph.symm (e₀ (C₁.disc.core v₀)) := by
    have h := hE_cd.to_localInverse hfd_e (by simp)
    rwa [Function.comp_apply, hExt_pv] at h
  let inr2 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let inl2 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  let h_map : Euc 2 → Euc4 := fun w => e₀ (Φ_pre.symm (F (inr2 w)))
  have hHit_inv : Φ_pre.symm (F 0) = C₁.disc.core v₀ := by
    rw [← hHit]; exact Φ_pre.toHomeomorph.symm_apply_apply _
  have h_map0 : h_map 0 = e₀ (C₁.disc.core v₀) := by change e₀ (Φ_pre.symm (F (inr2 0))) = _; rw [map_zero, hHit_inv]
  have hh_cd : ContDiffAt ℝ ∞ h_map 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₀ ∘ Φ_pre.symm ∘ F) 0 :=
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e₀.open_source.mem_nhds (by change Φ_pre.symm (F 0) ∈ e₀.source; rw [hHit_inv]; exact mem_chart_source Euc4 _))).comp (F 0)
        Φ_pre.contMDiff_bwd.contMDiffAt).comp 0 (hF_cd.contMDiffAt (hU_open.mem_nhds h0U))
    have hinr0 : inr2 0 = 0 := map_zero inr2
    exact (hinr0.symm ▸ contMDiffAt_iff_contDiffAt.mp h1).comp (0 : Euc 2) inr2.contDiff.contDiffAt
  let q : Euc 2 → Euc 2 := fun w => euc4FstCLM (ph.symm (h_map w))
  have hq_cd : ContDiffAt ℝ ∞ q 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 ((h_map0 ▸ hph_inv).comp 0 hh_cd)
  have hq0 : q 0 = v₀.1 := by
    change euc4FstCLM (ph.symm (h_map 0)) = v₀.1
    rw [h_map0, ← hph_val, ph.left_inv hpv_src]; ext i; fin_cases i <;> rfl
  obtain ⟨δ_src, hδsrc0, hδsrc⟩ := Metric.isOpen_iff.mp ph.open_source pv hpv_src
  have hδ1 : 0 < min δ_src (1 - ‖v₀.1‖) := lt_min hδsrc0 (by linarith)
  have hEv_eq : ∀ᶠ w in 𝓝 (0 : Euc 2),
      inr2 w ∈ U ∧ Φ_pre (discCoreMap4D C₁.disc (q w)) = F (inr2 w) ∧ (e₀ ∘ C₁.disc.extMap) (inl2 (q w)) = h_map w := by
    have ht_U : ∀ᶠ w in 𝓝 (0 : Euc 2), inr2 w ∈ U :=
      inr2.continuous.continuousAt.preimage_mem_nhds (hU_open.mem_nhds (by rw [map_zero]; exact h0U))
    filter_upwards [ht_U, hInvCore (min δ_src (1 - ‖v₀.1‖)) hδ1] with w hwU ⟨y, hy_lt, hy_eq⟩
    have hy_src : inl2 y ∈ ph.source := hδsrc (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖inl2 y - pv‖ ^ 2 = ‖y - v₀.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [inl2, pv, euc2ProdToEuc4CLM, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (inl2 y - pv), norm_nonneg (y - v₀.1), hy_lt, min_le_left δ_src (1 - ‖v₀.1‖)])
    have hy_eq' : Φ_pre.symm (F (inr2 w)) = C₁.disc.extMap (inl2 y) := hy_eq
    have hph_eq : ph.symm (h_map w) = inl2 y := by
      have h1 : h_map w = ph (inl2 y) := by change e₀ (Φ_pre.symm (F (inr2 w))) = e₀ (C₁.disc.extMap (inl2 y)); rw [hy_eq']
      rw [h1, ph.left_inv hy_src]
    have hqy : q w = y := by
      change euc4FstCLM (ph.symm (h_map w)) = y; rw [hph_eq]; ext k; fin_cases k <;> rfl
    rw [hqy]
    have hfwd : Φ_pre (discCoreMap4D C₁.disc y) = F (inr2 w) := by
      change Φ_pre (C₁.disc.extMap (inl2 y)) = F (inr2 w)
      rw [← hy_eq']; exact Φ_pre.toHomeomorph.apply_symm_apply _
    exact ⟨hwU, hfwd, by change e₀ (C₁.disc.extMap (inl2 y)) = e₀ (Φ_pre.symm (F (inr2 w))); rw [hy_eq']⟩
  have hq_bij : Function.Bijective (fderiv ℝ q 0) := by
    have hchF_bij : Function.Bijective (fderiv ℝ (e₀ ∘ Φ_pre.symm ∘ F) 0) := by
      let cF := chartAt Euc4 (F 0)
      have hTr_cd : ContDiffAt ℝ ∞ (e₀ ∘ Φ_pre.symm ∘ cF.symm) (cF (F 0)) := contMDiffAt_iff_contDiffAt.mp <|
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₀.open_source.mem_nhds (by
            change Φ_pre.symm (cF.symm (cF (F 0))) ∈ e₀.source
            rw [cF.left_inv (mem_chart_source Euc4 _), hHit_inv]; exact mem_chart_source Euc4 _))).comp _
          Φ_pre.contMDiff_bwd.contMDiffAt).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (cF.open_target.mem_nhds (mem_chart_target Euc4 _)))
      have hTr_inv_cd : ContDiffAt ℝ ∞ (cF ∘ Φ_pre ∘ e₀.symm) (e₀ (C₁.disc.core v₀)) := contMDiffAt_iff_contDiffAt.mp <|
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (cF.open_source.mem_nhds (by
            change Φ_pre (e₀.symm (e₀ (C₁.disc.core v₀))) ∈ cF.source
            rw [e₀.left_inv (mem_chart_source Euc4 _), hHit]; exact mem_chart_source Euc4 _))).comp _
          Φ_pre.contMDiff_fwd.contMDiffAt).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e₀.open_target.mem_nhds (mem_chart_target Euc4 _)))
      have hEv_id : ((cF ∘ Φ_pre ∘ e₀.symm) ∘ (e₀ ∘ Φ_pre.symm ∘ cF.symm)) =ᶠ[𝓝 (cF (F 0))] id := by
        let O_id : Set Euc4 := cF.target ∩ (Φ_pre.symm ∘ cF.symm) ⁻¹' e₀.source
        have hOid_open : IsOpen O_id :=
          (Φ_pre.contMDiff_bwd.continuous.comp_continuousOn cF.continuousOn_symm).isOpen_inter_preimage cF.open_target e₀.open_source
        have hOid_mem : cF (F 0) ∈ O_id := ⟨mem_chart_target Euc4 _, by
          change Φ_pre.symm (cF.symm (cF (F 0))) ∈ e₀.source
          rw [cF.left_inv (mem_chart_source Euc4 _), hHit_inv]; exact mem_chart_source Euc4 _⟩
        filter_upwards [hOid_open.mem_nhds hOid_mem] with x ⟨hx1, hx2⟩
        change cF (Φ_pre (e₀.symm (e₀ (Φ_pre.symm (cF.symm x))))) = x
        rw [e₀.left_inv (show Φ_pre.symm (cF.symm x) ∈ e₀.source from hx2),
          show Φ_pre (Φ_pre.symm (cF.symm x)) = cF.symm x from Φ_pre.toHomeomorph.apply_symm_apply _,
          cF.right_inv hx1]
      have hTr_bij : Function.Bijective (fderiv ℝ (e₀ ∘ Φ_pre.symm ∘ cF.symm) (cF (F 0))) := by
        have hpt : (e₀ ∘ Φ_pre.symm ∘ cF.symm) (cF (F 0)) = e₀ (C₁.disc.core v₀) := by
          simp only [Function.comp_apply]; rw [cF.left_inv (mem_chart_source Euc4 _), hHit_inv]
        have hc := fderiv_comp _ (hpt ▸ hTr_inv_cd.differentiableAt (by simp)) (hTr_cd.differentiableAt (by simp))
        rw [hEv_id.fderiv_eq, fderiv_id] at hc
        have hinj : Function.Injective (fderiv ℝ (e₀ ∘ Φ_pre.symm ∘ cF.symm) (cF (F 0))) := fun a b hab => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hc; have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hc
          simpa [ContinuousLinearMap.comp_apply] using ha.trans ((congrArg _ hab).trans hb.symm)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hEv_c : (e₀ ∘ Φ_pre.symm ∘ F) =ᶠ[𝓝 (0 : Euc4)] ((e₀ ∘ Φ_pre.symm ∘ cF.symm) ∘ (cF ∘ F)) := by
        filter_upwards [(hF_cd.continuousOn.continuousAt (hU_open.mem_nhds h0U)).preimage_mem_nhds
          (cF.open_source.mem_nhds (mem_chart_source Euc4 _))] with x hx
        simp only [Function.comp_apply]; rw [cF.left_inv hx]
      have hcF_diff : DifferentiableAt ℝ (cF ∘ F) 0 :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (cF.open_source.mem_nhds (mem_chart_source Euc4 _))).comp 0 (hF_cd.contMDiffAt (hU_open.mem_nhds h0U)))).differentiableAt (by simp)
      rw [hEv_c.fderiv_eq, fderiv_comp 0 (hTr_cd.differentiableAt (by simp)) hcF_diff]
      exact hTr_bij.comp (hF_bij 0 h0U)
    have hfd_h : fderiv ℝ h_map 0 = (fderiv ℝ (e₀ ∘ Φ_pre.symm ∘ F) 0).comp inr2 := by
      have hinr0 : inr2 0 = 0 := map_zero inr2
      have hD : DifferentiableAt ℝ (e₀ ∘ Φ_pre.symm ∘ F) 0 :=
        (contMDiffAt_iff_contDiffAt.mp ((((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e₀.open_source.mem_nhds (by change Φ_pre.symm (F 0) ∈ e₀.source; rw [hHit_inv]; exact mem_chart_source Euc4 _))).comp (F 0)
          Φ_pre.contMDiff_bwd.contMDiffAt).comp 0 (hF_cd.contMDiffAt (hU_open.mem_nhds h0U)))).differentiableAt (by simp)
      have h1 := (hinr0.symm ▸ hD.hasFDerivAt).comp (0 : Euc 2) inr2.hasFDerivAt
      rw [hinr0] at h1; exact h1.fderiv
    have hfd_lhs : fderiv ℝ (fun w => (e₀ ∘ C₁.disc.extMap) (inl2 (q w))) 0 =
        (fderiv ℝ (e₀ ∘ C₁.disc.extMap) pv).comp (inl2.comp (fderiv ℝ q 0)) := by
      have h0 : inl2 (q 0) = pv := by rw [hq0]; rfl
      have h1 := (h0.symm ▸ (hE_cd.differentiableAt (by simp)).hasFDerivAt).comp (0 : Euc 2)
        (inl2.hasFDerivAt.comp (0 : Euc 2) (hq_cd.differentiableAt (by simp)).hasFDerivAt)
      rw [h0] at h1; exact h1.fderiv
    have hEv_fn : (fun w => (e₀ ∘ C₁.disc.extMap) (inl2 (q w))) =ᶠ[𝓝 (0 : Euc 2)] h_map :=
      hEv_eq.mono fun _ h => h.2.2
    have hfd_eq : (fderiv ℝ (e₀ ∘ C₁.disc.extMap) pv).comp (inl2.comp (fderiv ℝ q 0)) =
        (fderiv ℝ (e₀ ∘ Φ_pre.symm ∘ F) 0).comp inr2 := by
      rw [← hfd_lhs, ← hfd_h]; exact hEv_fn.fderiv_eq
    have hinj : Function.Injective (fderiv ℝ q 0) := fun a b hab => by
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L a) hfd_eq
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L b) hfd_eq
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [hab] at h1
      have hinr_eq := hchF_bij.1 (h1.symm.trans h2)
      ext k; fin_cases k
      · exact congrArg (fun z : Euc4 => z 2) hinr_eq
      · exact congrArg (fun z : Euc4 => z 3) hinr_eq
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let L_q : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ q 0).toLinearMap hq_bij).toContinuousLinearEquiv
  have hfd_q : HasFDerivAt q (L_q : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hL : (L_q : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ q 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
  let phq := hq_cd.toOpenPartialHomeomorph q hfd_q (by simp)
  have h0_phq : (0 : Euc 2) ∈ phq.source := hq_cd.mem_toOpenPartialHomeomorph_source hfd_q (by simp)
  have hphq0 : phq 0 = v₀.1 := hq0
  obtain ⟨r_w, hrw0, hrw_ok⟩ := Metric.eventually_nhds_iff.mp hEv_eq
  have hO_open : IsOpen (phq.target ∩ phq.symm ⁻¹' Metric.ball (0 : Euc 2) r_w) :=
    phq.continuousOn_symm.isOpen_inter_preimage phq.open_target Metric.isOpen_ball
  have hv0_mem : v₀.1 ∈ phq.target ∩ phq.symm ⁻¹' Metric.ball (0 : Euc 2) r_w :=
    ⟨hphq0 ▸ phq.map_source h0_phq, by
      show phq.symm v₀.1 ∈ Metric.ball (0 : Euc 2) r_w
      rw [← hphq0, phq.left_inv h0_phq]; exact Metric.mem_ball_self hrw0⟩
  filter_upwards [hO_open.mem_nhds hv0_mem] with y ⟨hyt, hyb⟩
  obtain ⟨hwU, hΦeq, _⟩ := hrw_ok (Metric.mem_ball.mp hyb)
  have hqy : q (phq.symm y) = y := phq.right_inv hyt
  refine ⟨inr2 (phq.symm y), hwU, rfl, rfl, ?_⟩
  rw [hqy] at hΦeq; exact hΦeq

end PreSlideSeamB2B

#print axioms Poincare4DModern.Core.s1pssB2_Zramp_closed_and_clear_cores
#print axioms Poincare4DModern.Core.s1pssB2_hSheet_of_invCore

end Poincare4DModern.Core
