/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamC1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Step 1 Pre-Slide Seam C2: `hD0_small_on_core` & `hCore_out_clear` Helpers -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PreSlideSeamC2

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

private abbrev S1PSC2Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Proves `hD0_small_on_core` from `Z_bad`, `K_seam`, and `L_hi '' ball 0 (1/32)`. -/
theorem s1pssC2_D0_small_on_core
    {Sel : Extra05EPunctureSelection G}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {a : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_n Sel x) → ℝ}
    {t_p lam c_tot δ_lo : S2BPuncIdx Sel → ℝ}
    {r_turn : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    {S_route : S2BPuncIdx Sel → Set M}
    {Φ_route Φ_seam Φ_flat : S2BPuncIdx Sel → SmoothDiffeo4D M}
    (hR : ∀ x, 0 < R_src x ∧ R_src x < G.r_col x.1 ∧ R_src x < 1)
    (ha0 : ∀ x i, 0 < a x i)
    (ha_R : ∀ x i, ‖(swFinalGroupF_puncEquiv Sel x i).1.1‖ + 2 * a x i < R_src x)
    (hr_turn : ∀ i, G.r_col i < r_turn i ∧ r_turn i < 1)
    (hδ_lo : ∀ p, 0 < δ_lo p ∧ δ_lo p ≤ 1 / 32)
    (hΨ_maps : ∀ p, MapsTo (Ψ_sig p).toEquiv swFinalGroupA4Usub swFinalGroupA4Usub)
    (hΨ_coord : ∀ p w, (Ψ_sig p).toEquiv w 0 = w 0 ∧ (Ψ_sig p).toEquiv w 2 = w 2 ∧
      |(Ψ_sig p).toEquiv w 1 - w 1| ≤ 1 / 4096 ∧ |(Ψ_sig p).toEquiv w 3 - w 3| ≤ 1 / 4096)
    (hΨ_fix : ∀ p w, (‖euc4SndCLM w‖ ≤ 1 ∨ 3 / 8 ≤ |w 1| ∨ 1 / 32 ≤ |w 3| ∨ w 2 ≤ 1) → (Ψ_sig p).toEquiv w = w)
    (hΦch_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p ∘ (Ψ_sig p).toEquiv) swFinalGroupA4Usub)
    (hΦch_bij : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ_sub p ∘ (Ψ_sig p).toEquiv) z) ∘ (Φ_sub p ∘ (Ψ_sig p).toEquiv)) z))
    (hΦch_inj : ∀ p, Set.InjOn (Φ_sub p ∘ (Ψ_sig p).toEquiv) swFinalGroupA4Usub)
    (hΦch_img : ∀ p, (Φ_sub p ∘ (Ψ_sig p).toEquiv) '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub)
    (hInner : ∀ q i, Disjoint (closure (Φ_sub q '' swFinalGroupA4Usub))
      ((G.C i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_turn i}))
    (hSroute_fix : ∀ p x, x ∉ S_route p → Φ_route p x = x)
    (hSroute_maps : ∀ p, MapsTo (Φ_route p) (S_route p) (S_route p))
    (hSroute_Zbad : ∀ p, Disjoint (S_route p)
      (s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p)))
    (hZbad_small : ∀ p, ∀ w ∈ swFinalGroupA4Usub,
      Φ_sub p ((Ψ_sig p).toEquiv w) ∉
        s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p) →
      (w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel p) ∨
        (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)) →
      |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 ∧
      1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32)
    (hKseam_sub : ∀ p, {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
      1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} ⊆ swFinalGroupA4Usub)
    (hSeam_out : ∀ p y', y' ∉ (Φ_sub p ∘ (Ψ_sig p).toEquiv) ''
      {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048} → Φ_seam p y' = y')
    (hSeam_maps : ∀ p, MapsTo (Φ_seam p)
      ((Φ_sub p ∘ (Ψ_sig p).toEquiv) '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048})
      ((Φ_sub p ∘ (Ψ_sig p).toEquiv) '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
        1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}))
    (hFlat_out : ∀ p y', y' ∉ ((Φ_sub p ∘ (Ψ_sig p).toEquiv) ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) ''
      Metric.ball (0 : Euc4) (1 / 32) → Φ_flat p y' = y')
    (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
    (hle : ‖u'.1 - (swFinalGroupF_puncEquiv Sel x i).1.1‖ ≤ a x i)
    (w : Euc4) (hwU : w ∈ swFinalGroupA4Usub)
    (hEq : Φ_flat ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
      (((Φ_route ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩).trans (Φ_seam ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩))
        ((G.C x.1).disc.core u')) = (Φ_sub ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ∘ (Ψ_sig ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩).toEquiv) w)
    (hcond : w ∈ s1bpKShiftCore (swFinalGroupA4CenterZ1 Sel ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩) ∨
      (w 0 = 0 ∧ |w 2| < 43 / 32 ∧ (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖ ∧
        ¬(w 1 = swFinalGroupA4CenterZ1 Sel ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ∧ w 3 = 0 ∧ 1 ≤ w 2))) :
    let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
    |w 0| ≤ 3 / 64 ∧ ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 ∧
    1 + 1 / 32 ≤ w 2 ∧ w 2 ≤ 45 / 32 := by
  let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  let Φ_ch := fun q => Φ_sub q ∘ (Ψ_sig q).toEquiv
  let Φ_pre := (Φ_route p).trans (Φ_seam p)
  have hc1_bd : |swFinalGroupA4CenterZ1 Sel p| ≤ 57 / 200 := by unfold swFinalGroupA4CenterZ1; split_ifs <;> norm_num
  have _ := hΨ_maps p; have _ := hΨ_coord p; have _ := hΨ_fix p
  by_cases hfl : Φ_pre ((G.C x.1).disc.core u') ∈ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32)
  · have hfl_in : Φ_ch p w ∈ (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) := by
      by_contra hno
      have hno' : Φ_flat p (Φ_pre ((G.C x.1).disc.core u')) ∉
          (Φ_ch p ∘ s1bpA3Lhi (swFinalGroupA4CenterZ1 Sel p)) '' Metric.ball (0 : Euc4) (1 / 32) := by rwa [hEq]
      have hEqf : Φ_flat p (Φ_flat p (Φ_pre ((G.C x.1).disc.core u'))) =
          Φ_flat p (Φ_pre ((G.C x.1).disc.core u')) := hFlat_out p _ hno'
      exact hno' (((Φ_flat p).toHomeomorph.injective hEqf).symm ▸ hfl)
    rcases hfl_in with ⟨z, hzB, hzEq⟩
    have hwL := hΦch_inj p ((s1bp_a3_frontChart_props hc1_bd (hΦch_cd p) (hΦch_bij p) (hΦch_inj p)).2.2.2
      (Metric.ball_subset_ball (by norm_num) hzB)) hwU hzEq
    have hc (k : Fin 4) : |z k| < 1 / 32 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hzB)
    have h13_le : ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 := by
      have hsq : ‖(WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← hwL, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp [s1bpA3Lhi, Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (z 2), sq_nonneg (z 3)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2),
        norm_nonneg z, mem_ball_zero_iff.mp hzB]
    refine ⟨by rw [← hwL]; change |z 2| ≤ 3 / 64; linarith [hc 2], h13_le,
      by rw [← hwL]; change 1 + 1 / 32 ≤ 11 / 8 + (1 / 512 : ℝ) * z 3; linarith [(abs_lt.mp (hc 3)).1],
      by rw [← hwL]; change 11 / 8 + (1 / 512 : ℝ) * z 3 ≤ 45 / 32; linarith [(abs_lt.mp (hc 3)).2]⟩
  · rw [hFlat_out p _ hfl] at hEq
    by_cases hsm : Φ_route p ((G.C x.1).disc.core u') ∈
        Φ_ch p '' {w : Euc4 | |w 0| ≤ 1 / 2048 ∧ |w 1 - swFinalGroupA4CenterZ1 Sel p| ≤ 1 / 2048 ∧
          1 + δ_lo p ≤ w 2 ∧ w 2 ≤ 45 / 32 ∧ |w 3| ≤ 1 / 2048}
    · obtain ⟨w', hw'K, hw'Eq⟩ := hSeam_maps p hsm
      have hww' : w = w' := hΦch_inj p hwU (hKseam_sub p hw'K) (hEq.symm.trans hw'Eq.symm)
      subst hww'
      have h13 : ‖WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3]‖ ≤ 3 / 64 := by
        have hsq : ‖(WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2)‖ ^ 2 =
            (w 1 - swFinalGroupA4CenterZ1 Sel p) ^ 2 + (w 3) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have ha : (w 1 - swFinalGroupA4CenterZ1 Sel p) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (w 1 - swFinalGroupA4CenterZ1 Sel p), hw'K.2.1]
        have hb : (w 3) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (w 3), hw'K.2.2.2.2]
        nlinarith only [hsq, ha, hb, norm_nonneg (WithLp.toLp 2 ![w 1 - swFinalGroupA4CenterZ1 Sel p, w 3] : Euc 2)]
      have hw2_lo : 1 + 1 / 32 ≤ w 2 := by
        rcases hcond with hK | ⟨_, _, hw17, _⟩
        · exact hK.2.2.1
        · have hsq := s1sg_snd_norm_sq w
          have hw3s : (w 3) ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (w 3), hw'K.2.2.2.2]
          nlinarith only [hsq, hw3s, hw17, hw'K.2.2.1, (hδ_lo p).1]
      exact ⟨by linarith [hw'K.1], h13, hw2_lo, hw'K.2.2.2.1⟩
    · rw [show Φ_pre ((G.C x.1).disc.core u') = Φ_seam p (Φ_route p ((G.C x.1).disc.core u')) from rfl,
        hSeam_out p _ hsm] at hEq
      have hu_inS : (G.C x.1).disc.core u' ∈ S_route p := by
        by_contra hnot; rw [hSroute_fix p _ hnot] at hEq
        have hu_rc : ‖u'.1‖ ≤ G.r_col x.1 := by
          have htri := norm_add_le (u'.1 - p.2.1.1) p.2.1.1; rw [sub_add_cancel] at htri
          linarith [ha_R x i, (hR x).2.1, ha0 x i]
        have hw_cl : Φ_ch p w ∈ closure (Φ_sub p '' swFinalGroupA4Usub) :=
          subset_closure (by rw [← hΦch_img p]; exact ⟨w, hwU, rfl⟩)
        exact Set.disjoint_left.mp (hInner p x.1) hw_cl ⟨u', hu_rc.trans (hr_turn x.1).1.le, hEq⟩
      have hmS : Φ_sub p ((Ψ_sig p).toEquiv w) ∈ S_route p := by
        have h1 : Φ_route p ((G.C x.1).disc.core u') ∈ S_route p := hSroute_maps p hu_inS
        rwa [hEq] at h1
      have hnotZ : Φ_sub p ((Ψ_sig p).toEquiv w) ∉
          s1pssB2Eval (Sel := Sel) t_p lam c_tot p '' s1pssB2KSubBad (swFinalGroupA4CenterZ1 Sel p) :=
        fun hZ => Set.disjoint_left.mp (hSroute_Zbad p) hmS hZ
      exact hZbad_small p w hwU hnotZ (hcond.imp id fun h => ⟨h.1, h.2.1, h.2.2.1⟩)

/-- Proves `hCore_out_clear` from `hW_base`, `hΦch_sig17`, and `hOuterRim`. -/
theorem s1pssC2_core_out_clear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSC2Cap R false i} {CB_ext : ∀ i, S1PSC2Cap R true i}
    {Z_out_env : Set M} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {W_cross : S2BPuncIdx Sel → Set M} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    {Ψ_sig : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    (hW_base : ∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p)
    (hΦW : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hΨ_fix : ∀ p w, 3 / 8 ≤ |w 1| → (Φ_sub p ∘ (Ψ_sig p).toEquiv) w = Φ_sub p w)
    (hΦch_img : ∀ p, (Φ_sub p ∘ (Ψ_sig p).toEquiv) '' swFinalGroupA4Usub = Φ_sub p '' swFinalGroupA4Usub)
    (hΦch_sig17 : ∀ p, ∀ w ∈ swFinalGroupA4Usub, |w 0| ≤ 1 / 8 → |w 1| ≤ 21 / 32 → |w 2| ≤ 45 / 32 →
      17 / 16 ≤ ‖euc4SndCLM w‖ → (Φ_sub p ∘ (Ψ_sig p).toEquiv) w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
      w 1 = swFinalGroupA4CenterZ1 Sel p ∧ w 3 = 0 ∧ 1 + 1 / 32 ≤ w 2)
    (hOuterRim : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
      |r_v * u 0| ≤ 45 / 32 → (21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) →
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u)) ∉
        Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)
    (x : SwFinalGroupFPosIdx Sel) (i : Fin (swFinalGroupF_n Sel x)) (u' : ClosedD2)
    (w : Euc4) (hwU : w ∈ swFinalGroupA4Usub) (hw0 : w 0 = 0) (hw2 : |w 2| < 43 / 32)
    (hw17 : (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)
    (hnotSig : ¬(w 1 = swFinalGroupA4CenterZ1 Sel ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ∧ w 3 = 0 ∧ 1 ≤ w 2)) :
    (G.C x.1).disc.core u' ≠ (Φ_sub ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩ ∘ (Ψ_sig ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩).toEquiv) w := by
  intro hEq
  let p : S2BPuncIdx Sel := ⟨x.1, swFinalGroupF_puncEquiv Sel x i⟩
  by_cases hS : x.1 = (Sel.partner p.1 p.2).1
  · by_cases h21 : |w 1| ≤ 21 / 32
    · exact hnotSig (by
        obtain ⟨h1, h3, h2⟩ := hΦch_sig17 p w hwU (by rw [hw0, abs_zero]; norm_num) h21 (by linarith) hw17
          ⟨u', by rw [← hS]; exact hEq⟩
        exact ⟨h1, h3, by linarith⟩)
    · push Not at h21
      rw [hΨ_fix p w (by linarith), ← s1pssB2Eval_eq_PhiSub hEval p (by linarith)] at hEq
      have hr0 : 0 < ‖euc4SndCLM w‖ := by linarith
      let u_d : Euc 2 := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
      have hu1 : ‖u_d‖ = 1 := by
        dsimp only [u_d]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
      have hru0 : ‖euc4SndCLM w‖ * u_d 0 = w 2 := by
        change ‖euc4SndCLM w‖ * (‖euc4SndCLM w‖⁻¹ * w 2) = w 2; field_simp [hr0.ne']
      exact hOuterRim p (w 0) (w 1) ‖euc4SndCLM w‖ u_d (by rw [hw0, abs_zero]; norm_num) hwU.2.1.le
        (by linarith) hwU.2.2.le hu1 (by rw [hru0]; linarith) (Or.inl h21.le) ⟨u', by rw [← hS]; exact hEq⟩
  · exact (hW_base p (hΦW p (hΦch_img p ▸ ⟨w, hwU, rfl⟩))).2
      (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨x.1, hS⟩, u', hEq⟩)))))

end PreSlideSeamC2

#print axioms Poincare4DModern.Core.s1pssC2_D0_small_on_core
#print axioms Poincare4DModern.Core.s1pssC2_core_out_clear

end Poincare4DModern.Core
