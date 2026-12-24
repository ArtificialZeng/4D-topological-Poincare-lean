/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA0_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A1A: Shell Formula & Zero-Shell Ray Separation
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1A_4D`)

Defines the compact shell box `s1pssKext`, the continuous torus evaluation map `s1pssTarg`,
and proves that on `‖snd4 z‖ = 1` (`s1pssKext 0`), the torus evaluation lands in
`modelPuncturedTorus4D` (`s1pss_K0_mem_model`) and is disjoint from every other crossing
`p ≠ q`'s closed collar ray `[r_turn (y p), 1]` (`s1pss_K0_disj_otherRay`).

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

section PreSlideSeamA1A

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

def s1pssKext (s : ℝ) : Set Euc4 :=
  {z : Euc4 | |z 0| ≤ 3 / 16 ∧ |z 1| ≤ 11 / 16 ∧ 1 ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 1 + s}

lemma s1pss_isCompact_Kext (s : ℝ) : IsCompact (s1pssKext s) := by
  have hcl : IsClosed (s1pssKext s) :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
  let R : ℝ := max (1 + |s|) 1
  refine (isCompact_closedBall (0 : Euc4) (2 * R + 2)).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, s1sg_snd_norm_sq]; simp [Real.norm_eq_abs, sq_abs]; ring
  have h0 : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hz.1, abs_nonneg (z 0)]
  have h1 : (z 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hz.2.1, abs_nonneg (z 1)]
  have h23 : ‖euc4SndCLM z‖ ≤ R := by linarith [hz.2.2.2, le_abs_self s, le_max_left (1 + |s|) 1]
  nlinarith [norm_nonneg z, norm_nonneg (euc4SndCLM z)]

def s1pssTarg {Sel : Extra05EPunctureSelection G}
    (t_p lam c₀ : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel) (z : Euc4) : Euc4 :=
  let r_v : ℝ := ‖euc4SndCLM z‖
  let u_v : Euc 2 := r_v⁻¹ • euc4SndCLM z
  if swFinalGroupA4IsB Sel q then
    torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
      (rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      ((1 + c₀ q * (r_v - 1)) • tgReflX2D false u_v)
  else
    torusThickMap (rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      (rotAngle2D (z 1) torusAntiE0)
      ((1 + c₀ q * (r_v - 1)) • u_v)

lemma s1pss_continuousOn_Targ {Sel : Extra05EPunctureSelection G}
    (t_p lam c₀ : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel) :
    ContinuousOn (s1pssTarg t_p lam c₀ q) {z : Euc4 | 3 / 4 ≤ ‖euc4SndCLM z‖} := by
  have hr_c : Continuous (fun z : Euc4 => ‖euc4SndCLM z‖) := euc4SndCLM.continuous.norm
  have hu_c : ContinuousOn (fun z : Euc4 => ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z) {z : Euc4 | 3 / 4 ≤ ‖euc4SndCLM z‖} :=
    (hr_c.continuousOn.inv₀ fun z hz => by linarith [show (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ from hz]).smul
      euc4SndCLM.continuous.continuousOn
  have hsc_c : Continuous (fun z : Euc4 => 1 + c₀ q * (‖euc4SndCLM z‖ - 1)) :=
    continuous_const.add (continuous_const.mul (hr_c.sub continuous_const))
  have h0_c : Continuous (fun z : Euc4 => lam q * z 0) :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have h1_c : Continuous (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have hthB_c : Continuous (fun z : Euc4 => swV3BGlue06ThetaAng (z 1)) := by
    unfold swV3BGlue06ThetaAng; exact continuous_const.add (continuous_const.mul h1_c)
  unfold s1pssTarg; dsimp only
  split_ifs
  · exact s32c_torusThickMap_continuous.comp_continuousOn
      (((s1pss_continuous_rotAngle2D hthB_c torusAntiE0).continuousOn.prodMk
        (s1pss_continuous_rotAngle2D h0_c (rotAngle2D (t_p q) torusBaseE0)).continuousOn).prodMk
        (hsc_c.continuousOn.smul (s1pss_continuous_tgReflX2D.comp_continuousOn hu_c)))
  · exact s32c_torusThickMap_continuous.comp_continuousOn
      (((s1pss_continuous_rotAngle2D h0_c (rotAngle2D (t_p q) torusBaseE0)).continuousOn.prodMk
        (s1pss_continuous_rotAngle2D h1_c torusAntiE0).continuousOn).prodMk
        (hsc_c.continuousOn.smul hu_c))

lemma s1pss_K0_mem_model {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (c₀ : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel) {z : Euc4} (hz : z ∈ s1pssKext 0) :
    s1pssTarg t_p lam c₀ q z ∈ modelPuncturedTorus4D := by
  have hrv1 : ‖euc4SndCLM z‖ = 1 := le_antisymm (by linarith [hz.2.2.2]) hz.2.2.1
  unfold s1pssTarg; dsimp only; rw [hrv1, inv_one, one_smul, sub_self, mul_zero, add_zero, one_smul]
  cases hB : swFinalGroupA4IsB Sel q
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let φA : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    refine ⟨((⟨rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩, φA),
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hrv1.le⟩), ⟨?_, Set.mem_univ _⟩, by simp [φA]⟩
    have hcosA : (1 / 2 : ℝ) < Real.cos (z 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := z 1)
      have h2 : (z 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2.1 2
      linarith
    have h0 : ((φA : Euc 2) - torusBaseE0) 0 = -Real.cos (z 1) - 1 := by simp [φA, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φA : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ _
    nlinarith [sq_nonneg (((φA : Euc 2) - torusBaseE0) 1),
      sq_nonneg ‖rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0) - torusBaseE0‖]
  · simp only [↓reduceIte]
    have htn : ‖tgReflX2D false (euc4SndCLM z)‖ = 1 := by
      have hsq : ‖tgReflX2D false (euc4SndCLM z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
      rw [hrv1] at hsq; nlinarith [norm_nonneg (tgReflX2D false (euc4SndCLM z))]
    let φB : BoundaryS1 := ⟨rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0),
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
    refine ⟨((⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩, φB),
      ⟨tgReflX2D false (euc4SndCLM z), mem_closedBall_zero_iff.mpr htn.le⟩), ⟨?_, Set.mem_univ _⟩, by simp [φB]⟩
    have htpB : -(5 / 4 : ℝ) ≤ t_p q - lam q / 4 ∧ t_p q + lam q / 4 ≤ -(3 / 4) := by
      have h := htp q; have hL : ((Sel.partner q.1 q.2).1).2.1.isLeft = false := by
        cases hbr : ((Sel.partner q.1 q.2).1).2.1 <;> simp [swFinalGroupA4IsB, hbr] at hB ⊢
      simpa [hL] using h
    have hang : -(5 / 4 : ℝ) ≤ t_p q + lam q * z 0 ∧ t_p q + lam q * z 0 ≤ -(3 / 4) := by
      have hab := abs_le.mp hz.1; constructor <;> nlinarith [(hlam q).1]
    have hφ_eq : φB.1 = rotAngle2D (t_p q + lam q * z 0) torusBaseE0 := by
      dsimp only [φB]; rw [s1pss_rotAngle_add, add_comm]
    have hsin_le : Real.sin (t_p q + lam q * z 0) ≤ -(1 / 2 : ℝ) := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 3 / 4)
        (by linarith [Real.pi_gt_three] : -(t_p q + lam q * z 0) ≤ Real.pi / 2) (by linarith)
      have h34 : (1 / 2 : ℝ) ≤ Real.sin (3 / 4) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
      have hneg : Real.sin (t_p q + lam q * z 0) = -Real.sin (-(t_p q + lam q * z 0)) := by
        rw [← Real.sin_neg, neg_neg]
      linarith
    have h1 : ((φB : Euc 2) - torusBaseE0) 1 = Real.sin (t_p q + lam q * z 0) := by
      rw [hφ_eq]; simp [rotAngle2D, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φB : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ _
    nlinarith [sq_nonneg (((φB : Euc 2) - torusBaseE0) 0),
      sq_nonneg ‖rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0 - torusBaseE0‖]

theorem s1pss_K0_disj_otherRay {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (c₀ : S2BPuncIdx Sel → ℝ) (p q : S2BPuncIdx Sel) (hpq : p ≠ q) :
    let r_turn := (G.r_col (Sel.partner p.1 p.2).1 + (G.r_col (Sel.partner p.1 p.2).1 + 1) / 2) / 2
    Disjoint (((S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 ∘
        s1pssTarg t_p lam c₀ q) '' s1pssKext 0)
      ((G.C (Sel.partner p.1 p.2).1).disc.core ''
        {u : ClosedD2 | ∃ r' ∈ Set.Icc r_turn 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0}) := by
  intro r_turn
  let kq := (swFinalGroupA4Tor Sel q).1
  let jq := (swFinalGroupA4Tor Sel q).2
  let kp := (swFinalGroupA4Tor Sel p).1
  let jp := (swFinalGroupA4Tor Sel p).2
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨u, ⟨r', hr', hu⟩, huEq⟩
  have hmodq : s1pssTarg t_p lam c₀ q z ∈ modelPuncturedTorus4D := s1pss_K0_mem_model t_p lam hlam htp c₀ q hz
  have hun : ‖u.1‖ = r' := by
    have hrt0 : 0 ≤ r_turn := by dsimp only [r_turn]; linarith [(G.hr_col (Sel.partner p.1 p.2).1).1]
    rw [hu, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (hrt0.trans hr'.1)]
  have hr'1 : r' = 1 := by
    by_contra hne
    have hopen : u.1 ∈ OpenD2 := by
      rw [OpenD2, Metric.mem_ball, dist_zero_right, hun]; exact lt_of_le_of_ne hr'.2 hne
    apply G.open_disj (Sel.partner p.1 p.2).1 u hopen; left; left
    refine Set.mem_iUnion.mpr ⟨kq, ?_⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inr (Set.mem_iUnion.mpr ⟨jq, ⟨s1pssTarg t_p lam c₀ q z, hmodq, huEq.symm⟩⟩)
  have hun1 : ‖u.1‖ = 1 := hun.trans hr'1
  let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hun1⟩
  have hcore_bdy : (G.C (Sel.partner p.1 p.2).1).disc.core u =
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map qa :=
    (G.C (Sel.partner p.1 p.2).1).disc.agrees_boundary qa
  rw [hcore_bdy] at huEq
  have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner p.1 p.2).1 qa
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
  have hpt_mod_p : ∃ w_p ∈ modelPuncturedTorus4D,
      (S1.t kp).torusMap jp w_p = (S1.t kq).torusMap jq (s1pssTarg t_p lam c₀ q z) ∧
      (swFinalGroupA4IsB Sel p = false → w_p = torusBasisAMap qa) ∧
      (swFinalGroupA4IsB Sel p = true → w_p = torusBasisBMap qa) := by
    cases hBp : swFinalGroupA4IsB Sel p
    · refine ⟨torusBasisAMap qa, ?_, (hEqB.1 hBp).symm.trans huEq, fun _ => rfl, fun h => by cases h⟩
      refine ⟨((⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩, ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
        ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisAMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
    · refine ⟨torusBasisBMap qa, ?_, (hEqB.2 hBp).symm.trans huEq, (fun h => by cases h), fun _ => rfl⟩
      refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩, ⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩),
        ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisBMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
  obtain ⟨w_p, hwp_mod, hwp_eq, hwpA, hwpB⟩ := hpt_mod_p
  have htor_and_wp : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q ∧ w_p = s1pssTarg t_p lam c₀ q z := by
    have h1 : ∀ (k1 k2 : Qv.Q.S.κ) (j1 : Fin (S1.C k1).g) (j2 : Fin (S1.C k2).g),
        (S1.t k1).torusMap j1 w_p = (S1.t k2).torusMap j2 (s1pssTarg t_p lam c₀ q z) →
        (⟨k1, j1⟩ : Σ k, Fin (S1.C k).g) = ⟨k2, j2⟩ ∧ w_p = s1pssTarg t_p lam c₀ q z := by
      intro k1 k2 j1 j2 hEq
      have hk : k1 = k2 := by
        by_contra hne
        have hpT : (S1.t k2).torusMap j2 (s1pssTarg t_p lam c₀ q z) ∈ (S1.T k1).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j1, ⟨w_p, hwp_mod, hEq⟩⟩)
        have hqT : (S1.t k2).torusMap j2 (s1pssTarg t_p lam c₀ q z) ∈ (S1.T k2).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j2, ⟨s1pssTarg t_p lam c₀ q z, hmodq, rfl⟩⟩)
        exact Set.disjoint_left.mp (S1.stage1_pw hne) hpT hqT
      subst hk
      have hj : j1 = j2 := by
        by_contra hne
        exact Set.disjoint_left.mp ((S1.t k1).htor_pw hne) ⟨w_p, hwp_mod, hEq⟩ ⟨s1pssTarg t_p lam c₀ q z, hmodq, rfl⟩
      subst hj
      exact ⟨rfl, (S1.t k1).htor_inj j1 hwp_mod hmodq hEq⟩
    exact h1 kp kq jp jq hwp_eq
  have htor_eq : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q := htor_and_wp.1
  have hwp_targ : w_p = s1pssTarg t_p lam c₀ q z := htor_and_wp.2
  have hrv1 : ‖euc4SndCLM z‖ = 1 := le_antisymm (by linarith [hz.2.2.2]) hz.2.2.1
  have hu_rot : u.1 = rotAngle2D (t_p p) torusBaseE0 := by rw [hu, hr'1, one_smul]
  have hsep_angle (hy : (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1) :
      rotAngle2D (t_p p) torusBaseE0 ≠ rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0) := by
    rw [s1pss_rotAngle_add, add_comm (lam q * z 0)]
    have hsp := hsep p q hpq hy
    have hlam_abs : |lam q * z 0| ≤ lam q * (3 / 16) := by
      rw [abs_mul, abs_of_pos (hlam q).1]; exact mul_le_mul_of_nonneg_left hz.1 (hlam q).1.le
    have hbd (a : S2BPuncIdx Sel) : -(5 / 4 : ℝ) ≤ t_p a ∧ t_p a ≤ -(1 / 2 : ℝ) := by
      have ha := htp a; cases hLa : ((Sel.partner a.1 a.2).1).2.1.isLeft <;> simp only [hLa, Bool.false_eq_true, ↓reduceIte] at ha
      · exact ⟨by linarith [(hlam a).1], by linarith [(hlam a).1]⟩
      · exact ⟨by linarith [(hlam a).1], by linarith [(hlam a).1]⟩
    have hpi := Real.pi_gt_three
    have hdiff_pos : 0 < |(t_p q + lam q * z 0) - t_p p| := by
      have htri := abs_sub_abs_le_abs_sub (t_p q - t_p p) (-(lam q * z 0))
      rw [sub_neg_eq_add, abs_neg, abs_sub_comm (t_p q)] at htri
      have : t_p q - t_p p + lam q * z 0 = (t_p q + lam q * z 0) - t_p p := by ring
      rw [this] at htri; linarith [(hlam p).1, (hlam q).1]
    have hdiff_lt : |(t_p q + lam q * z 0) - t_p p| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [(hbd p).1, (hbd p).2, (hbd q).1, (hbd q).2, (hlam q).2, (abs_le.mp hlam_abs).1, (abs_le.mp hlam_abs).2]
    rcases lt_or_gt_of_ne (abs_pos.mp hdiff_pos) with hlt | hgt
    · exact (s1pr_rotBase_ne_of_lt (show 0 < t_p p - (t_p q + lam q * z 0) by linarith)
        (by rw [abs_of_neg hlt] at hdiff_lt; linarith)).symm
    · exact s1pr_rotBase_ne_of_lt hgt (by rw [abs_of_pos hgt] at hdiff_lt; linarith)
  have htn : ‖tgReflX2D false (euc4SndCLM z)‖ = 1 := by
    have hsq : ‖tgReflX2D false (euc4SndCLM z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
    rw [hrv1] at hsq; nlinarith [norm_nonneg (tgReflX2D false (euc4SndCLM z))]
  have hhy_of_sameB (hB_eq : swFinalGroupA4IsB Sel p = swFinalGroupA4IsB Sel q) :
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 := by
    have haux : ∀ (y1 y2 : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
        (⟨y1.1, (s2bParBranchTorusIdx y1).2.1⟩ : Σ k, Fin (S1.C k).g) = ⟨y2.1, (s2bParBranchTorusIdx y2).2.1⟩ →
        y1.2.1.isRight = y2.2.1.isRight → y1 = y2 := by
      rintro ⟨k1, ⟨b1, hb1⟩⟩ ⟨k2, ⟨b2, hb2⟩⟩ hte hbr
      have hk : k1 = k2 := congrArg Sigma.fst hte
      subst hk
      have hj : (s2bParBranchTorusIdx (S1 := S1) (hG_eq := sep.hG_eq) ⟨k1, ⟨b1, hb1⟩⟩).2.1 =
          (s2bParBranchTorusIdx (S1 := S1) (hG_eq := sep.hG_eq) ⟨k1, ⟨b2, hb2⟩⟩).2.1 :=
        eq_of_heq (Sigma.mk.inj_iff.mp hte).2
      have hb : b1 = b2 := by
        cases b1 with
        | inl j1 =>
          cases b2 with
          | inl j2 => simp [s2bParBranchTorusIdx] at hj; rw [hj]
          | inr j2 => simp at hbr
        | inr j1 =>
          cases b2 with
          | inl j2 => simp at hbr
          | inr j2 => simp [s2bParBranchTorusIdx] at hj; rw [hj]
      subst hb; rfl
    exact haux (Sel.partner p.1 p.2).1 (Sel.partner q.1 q.2).1 htor_eq hB_eq
  cases hBp : swFinalGroupA4IsB Sel p <;> cases hBq : swFinalGroupA4IsB Sel q
  · have hy : (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 := hhy_of_sameB (by rw [hBp, hBq])
    rw [hwpA hBp] at hwp_targ; unfold s1pssTarg at hwp_targ
    simp only [hBq, Bool.false_eq_true, ↓reduceIte, hrv1, inv_one, one_smul, sub_self, mul_zero, add_zero] at hwp_targ
    unfold torusBasisAMap at hwp_targ; simp [qa, rotAngle2D_zero] at hwp_targ
    have h1 := torusThickInv_leftInverse (θ := u.1) (φ := torusAntiE0) (v := torusBaseE0) hun1 norm_torusAntiE0 norm_torusBaseE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      (φ := rotAngle2D (z 1) torusAntiE0) (v := euc4SndCLM z)
      (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hrv1.le
    have hθ := congrArg torusThickInvTheta hwp_targ; rw [h1.1, h2.1, hu_rot] at hθ
    exact hsep_angle hy hθ
  · rw [hwpA hBp] at hwp_targ; unfold s1pssTarg at hwp_targ
    simp only [hBq, ↓reduceIte, hrv1, inv_one, one_smul, sub_self, mul_zero, add_zero] at hwp_targ
    unfold torusBasisAMap at hwp_targ; simp [qa, rotAngle2D_zero] at hwp_targ
    have h1 := torusThickInv_leftInverse (θ := u.1) (φ := torusAntiE0) (v := torusBaseE0) hun1 norm_torusAntiE0 norm_torusBaseE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
      (φ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM z))
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) htn.le
    have hφ := congrArg torusThickInvPhi hwp_targ; rw [h1.2.1, h2.2.1] at hφ
    have hφ1 := congrArg (fun v : Euc 2 => v 1) hφ
    rw [s1pss_rotAngle_add, add_comm (lam q * z 0)] at hφ1
    have htpB : -(5 / 4 : ℝ) ≤ t_p q - lam q / 4 ∧ t_p q + lam q / 4 ≤ -(3 / 4) := by
      have h := htp q; have hL : ((Sel.partner q.1 q.2).1).2.1.isLeft = false := by
        cases hbr : ((Sel.partner q.1 q.2).1).2.1 <;> simp [swFinalGroupA4IsB, hbr] at hBq ⊢
      simpa [hL] using h
    have hang : -(5 / 4 : ℝ) ≤ t_p q + lam q * z 0 ∧ t_p q + lam q * z 0 ≤ -(3 / 4) := by
      have hab := abs_le.mp hz.1; constructor <;> nlinarith [(hlam q).1]
    have hsin_le : Real.sin (t_p q + lam q * z 0) ≤ -(1 / 2 : ℝ) := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 3 / 4)
        (by linarith [Real.pi_gt_three] : -(t_p q + lam q * z 0) ≤ Real.pi / 2) (by linarith)
      have h34 : (1 / 2 : ℝ) ≤ Real.sin (3 / 4) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
      have hneg : Real.sin (t_p q + lam q * z 0) = -Real.sin (-(t_p q + lam q * z 0)) := by rw [← Real.sin_neg, neg_neg]
      linarith
    simp only [torusAntiE0, rotAngle2D, torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_one, mul_zero, add_zero] at hφ1; linarith
  · rw [hwpB hBp] at hwp_targ; unfold s1pssTarg at hwp_targ
    simp only [hBq, Bool.false_eq_true, ↓reduceIte, hrv1, inv_one, one_smul, sub_self, mul_zero, add_zero] at hwp_targ
    unfold torusBasisBMap at hwp_targ; simp [qa, rotAngle2D_zero] at hwp_targ
    have h1 := torusThickInv_leftInverse (θ := torusAntiE0) (φ := u.1) (v := torusAntiE0) norm_torusAntiE0 hun1 norm_torusAntiE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      (φ := rotAngle2D (z 1) torusAntiE0) (v := euc4SndCLM z)
      (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hrv1.le
    have hθ := congrArg torusThickInvTheta hwp_targ; rw [h1.1, h2.1] at hθ
    have hθ0 := congrArg (fun v : Euc 2 => v 0) hθ
    rw [s1pss_rotAngle_add, add_comm (lam q * z 0)] at hθ0
    have htpA : -(3 / 4 : ℝ) ≤ t_p q - lam q / 4 ∧ t_p q + lam q / 4 ≤ -(1 / 2) := by
      have h := htp q; have hL : ((Sel.partner q.1 q.2).1).2.1.isLeft = true := by
        cases hbr : ((Sel.partner q.1 q.2).1).2.1 <;> simp [swFinalGroupA4IsB, hbr] at hBq ⊢
      simpa [hL] using h
    have hang : -(3 / 4 : ℝ) ≤ t_p q + lam q * z 0 ∧ t_p q + lam q * z 0 ≤ -(1 / 2) := by
      have hab := abs_le.mp hz.1; constructor <;> nlinarith [(hlam q).1]
    have hcos_pos : 0 < Real.cos (t_p q + lam q * z 0) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    simp only [torusAntiE0, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero] at hθ0; linarith
  · have hy : (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 := hhy_of_sameB (by rw [hBp, hBq])
    rw [hwpB hBp] at hwp_targ; unfold s1pssTarg at hwp_targ
    simp only [hBq, ↓reduceIte, hrv1, inv_one, one_smul, sub_self, mul_zero, add_zero] at hwp_targ
    unfold torusBasisBMap at hwp_targ; simp [qa, rotAngle2D_zero] at hwp_targ
    have h1 := torusThickInv_leftInverse (θ := torusAntiE0) (φ := u.1) (v := torusAntiE0) norm_torusAntiE0 hun1 norm_torusAntiE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
      (φ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM z))
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) htn.le
    have hφ := congrArg torusThickInvPhi hwp_targ; rw [h1.2.1, h2.2.1, hu_rot] at hφ
    exact hsep_angle hy hφ

end PreSlideSeamA1A

#print axioms Poincare4DModern.Core.s1pss_K0_disj_otherRay

end Poincare4DModern.Core
