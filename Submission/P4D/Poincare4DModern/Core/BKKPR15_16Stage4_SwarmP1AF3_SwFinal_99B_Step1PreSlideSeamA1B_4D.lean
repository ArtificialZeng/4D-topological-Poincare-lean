/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A1B: Outer-Rim & Own-Ray Compact Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1B_4D`)

Compact zero-`SwFinal_99B`-dependency helper slice for `Step1PreSlideSeamA1_4D` / `A2_4D` / `A_4D`:
- `s1pssKrim` + `s1pss_Krim0_disj_core`: outer-rim (`21/32 ≤ |z 1| ∨ |z 2| ≤ (45/47) * ‖snd4 z‖`)
  disjointness from `Set.range (G.C (y q)).disc.core` at `‖snd4 z‖ = 1` (`#718`);
- `s1pssKown` + `s1pss_Kown0_disj_ownRay`: own-ray (`1/64 ≤ |z 0| ≤ 1/8`) disjointness from
  `q`'s collar ray `[r_turn (y q), 1]` at `‖snd4 z‖ = 1` (`#720`);
- `s1pss_min_shellRadius`: reusable compactness shell-radius lemma;
- `s1pss_targ_resqueeze` & `s1pss_targ_eval_prod`: radial resqueeze invariance of `s1pssTarg`.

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

section PreSlideSeamA1B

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

def s1pssKrim (s : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ s1pssKext s ∧ |z 0| ≤ 1 / 8 ∧ (21 / 32 ≤ |z 1| ∨ |z 2| ≤ (45 / 47 : ℝ) * ‖euc4SndCLM z‖)}

def s1pssKown (s : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ s1pssKext s ∧ 1 / 64 ≤ |z 0| ∧ |z 0| ≤ 1 / 8}

lemma s1pss_isCompact_Krim (s : ℝ) : IsCompact (s1pssKrim s) := by
  have hcl : IsClosed {z : Euc4 | |z 0| ≤ 1 / 8 ∧ (21 / 32 ≤ |z 1| ∨ |z 2| ≤ (45 / 47 : ℝ) * ‖euc4SndCLM z‖)} :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).union
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs
          (continuous_const.mul euc4SndCLM.continuous.norm)))
  exact (s1pss_isCompact_Kext s).inter_right hcl

lemma s1pss_isCompact_Kown (s : ℝ) : IsCompact (s1pssKown s) := by
  have hcl : IsClosed {z : Euc4 | 1 / 64 ≤ |z 0| ∧ |z 0| ≤ 1 / 8} :=
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const)
  exact (s1pss_isCompact_Kext s).inter_right hcl

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Reusable compactness lemma extracting a positive shell thickness `s_out ≤ s_dom`
on which `F_eval '' K s_out` avoids a closed set `Z`, given disjointness at `s = 0`. -/
lemma s1pss_min_shellRadius {K_fam : ℝ → Set Euc4} {F_eval : Euc4 → M} {Z : Set M} {s_dom : ℝ}
    (hs0 : 0 < s_dom) (hK_cpt : IsCompact (K_fam s_dom))
    (hK_ge1 : ∀ z ∈ K_fam s_dom, 1 ≤ ‖euc4SndCLM z‖)
    (hK_mono : ∀ {s₁ s₂}, s₁ ≤ s₂ → K_fam s₁ ⊆ K_fam s₂)
    (hK_cut : ∀ {s}, 0 ≤ s → s ≤ s_dom → ∀ z ∈ K_fam s_dom, ‖euc4SndCLM z‖ ≤ 1 + s → z ∈ K_fam s)
    (hK_le : ∀ {s} {z}, z ∈ K_fam s → ‖euc4SndCLM z‖ ≤ 1 + s)
    (hF_cont : ContinuousOn F_eval (K_fam s_dom)) (hZ_cl : IsClosed Z)
    (hDisj0 : Disjoint (F_eval '' K_fam 0) Z) :
    ∃ s_out : ℝ, 0 < s_out ∧ s_out ≤ s_dom ∧ Disjoint (F_eval '' K_fam s_out) Z := by
  let B : Set Euc4 := K_fam s_dom ∩ F_eval ⁻¹' Z
  by_cases hne : B.Nonempty
  · have hB_cl : IsClosed B := hF_cont.preimage_isClosed_of_isClosed hK_cpt.isClosed hZ_cl
    have hB_cpt : IsCompact B := hK_cpt.of_isClosed_subset hB_cl inter_subset_left
    obtain ⟨z_min, hz_min, hmin⟩ := hB_cpt.exists_isMinOn hne euc4SndCLM.continuous.norm.continuousOn
    have hgt1 : 1 < ‖euc4SndCLM z_min‖ := by
      refine lt_of_le_of_ne (hK_ge1 z_min hz_min.1) fun h1 => ?_
      exact Set.disjoint_left.mp hDisj0
        ⟨z_min, hK_cut le_rfl hs0.le z_min hz_min.1 (by linarith), rfl⟩ hz_min.2
    refine ⟨min ((‖euc4SndCLM z_min‖ - 1) / 2) s_dom, lt_min (by linarith) hs0, min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hmZ
    have hzB : z ∈ B := ⟨hK_mono (min_le_right _ _) hz, hmZ⟩
    have hle : ‖euc4SndCLM z_min‖ ≤ ‖euc4SndCLM z‖ := isMinOn_iff.mp hmin z hzB
    linarith [hK_le hz, min_le_left ((‖euc4SndCLM z_min‖ - 1) / 2) s_dom]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨s_dom, hs0, le_rfl, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hmZ
    have : z ∈ B := ⟨hz, hmZ⟩; rw [hne] at this; exact this

/-- On `‖snd4 z‖ = 1` (`s1pssKrim 0`), `T_arg` is strictly disjoint from `Set.range (G.C (y q)).disc.core`. -/
theorem s1pss_Krim0_disj_core {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (c₀ : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel) :
    Disjoint (((S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 ∘
        s1pssTarg t_p lam c₀ q) '' s1pssKrim 0)
      (Set.range (G.C (Sel.partner q.1 q.2).1).disc.core) := by
  let kq := (swFinalGroupA4Tor Sel q).1
  let jq := (swFinalGroupA4Tor Sel q).2
  rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hzK, _, hrim⟩, rfl⟩ ⟨u, huEq⟩
  have hmodq := s1pss_K0_mem_model t_p lam hlam htp c₀ q hzK
  have hrv1 : ‖euc4SndCLM z‖ = 1 := le_antisymm (by linarith [hzK.2.2.2]) hzK.2.2.1
  have hun1 : ‖u.1‖ = 1 := by
    have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    by_contra hne
    have hopen : u.1 ∈ OpenD2 := by rw [OpenD2, Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_ne hle hne
    apply G.open_disj (Sel.partner q.1 q.2).1 u hopen; left; left
    refine Set.mem_iUnion.mpr ⟨kq, ?_⟩
    rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨jq, ⟨_, hmodq, huEq.symm⟩⟩)
  let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hun1⟩
  have hcb : (G.C (Sel.partner q.1 q.2).1).disc.core u =
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner q.1 q.2).1).map qa :=
    (G.C (Sel.partner q.1 q.2).1).disc.agrees_boundary qa
  rw [hcb] at huEq
  have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner q.1 q.2).1 qa
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
  have hpi := Real.pi_gt_three
  have hrot_anti_ne : ∀ α : ℝ, 0 < |α| → |α| < 2 * Real.pi → rotAngle2D α torusAntiE0 ≠ torusAntiE0 := by
    intro α h0 hlt hEq
    have hcos : Real.cos α = 1 := by
      have h := congrArg (fun v : Euc 2 => v 0) hEq; simp [rotAngle2D, torusAntiE0] at h; linarith
    have hne := s1pr_rotBase_ne_of_lt (α := 0) (β := |α|) (by linarith) (by linarith)
    apply hne; ext k; fin_cases k
    · simp [rotAngle2D, torusBaseE0, Real.cos_abs, hcos]
    · have hsin : Real.sin |α| = 0 := by nlinarith [Real.cos_sq_add_sin_sq |α|, Real.cos_abs α]
      simp [rotAngle2D, torusBaseE0, hsin]
  cases hBq : swFinalGroupA4IsB Sel q
  · have hm1 : torusBasisAMap qa ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩, ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
        ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisAMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
    have hmod := (S1.t kq).htor_inj jq hm1 hmodq ((hEqB.1 hBq).symm.trans huEq)
    unfold torusBasisAMap s1pssTarg at hmod
    simp [qa, hBq, hrv1, rotAngle2D_zero] at hmod
    have h1 := torusThickInv_leftInverse (θ := u.1) (φ := torusAntiE0) (v := torusBaseE0) hun1 norm_torusAntiE0 norm_torusBaseE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      (φ := rotAngle2D (z 1) torusAntiE0) (v := euc4SndCLM z)
      (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hrv1.le
    rcases hrim with h1_ge | h2_le
    · have hφ := congrArg torusThickInvPhi hmod; rw [h1.2.1, h2.2.1] at hφ
      exact hrot_anti_ne (z 1) (by linarith) (by linarith [hzK.2.1]) hφ.symm
    · have hv := congrArg (fun x => (torusThickInvV x) 0) hmod; rw [h1.2.2, h2.2.2] at hv
      rw [hrv1, mul_one] at h2_le; simp [torusBaseE0, euc4SndCLM] at hv
      change (1 : ℝ) = z 2 at hv; linarith [(abs_le.mp h2_le).2]
  · have hm1 : torusBasisBMap qa ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩, ⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩),
        ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisBMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
    have htn : ‖tgReflX2D false (euc4SndCLM z)‖ = 1 := by
      have hsq : ‖tgReflX2D false (euc4SndCLM z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
      rw [hrv1] at hsq; nlinarith [norm_nonneg (tgReflX2D false (euc4SndCLM z))]
    have hmod := (S1.t kq).htor_inj jq hm1 hmodq ((hEqB.2 hBq).symm.trans huEq)
    unfold torusBasisBMap s1pssTarg at hmod
    simp [qa, hBq, hrv1, rotAngle2D_zero] at hmod
    have h1 := torusThickInv_leftInverse (θ := torusAntiE0) (φ := u.1) (v := torusAntiE0) norm_torusAntiE0 hun1 norm_torusAntiE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
      (φ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM z))
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) htn.le
    rcases hrim with h1_ge | h2_le
    · have hθ := congrArg torusThickInvTheta hmod; rw [h1.1, h2.1] at hθ
      have hang_pos : 0 < |swV3BGlue06ThetaAng (z 1)| ∧ |swV3BGlue06ThetaAng (z 1)| < 2 * Real.pi := by
        unfold swV3BGlue06ThetaAng
        rcases le_or_gt 0 (z 1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at h1_ge; have hle := (abs_le.mp hzK.2.1).2
          rw [abs_of_pos (by linarith)]; constructor <;> linarith
        · rw [abs_of_neg hneg] at h1_ge; have hlo := (abs_le.mp hzK.2.1).1
          rw [abs_of_neg (by linarith)]; constructor <;> linarith
      exact hrot_anti_ne (swV3BGlue06ThetaAng (z 1)) hang_pos.1 hang_pos.2 hθ.symm
    · have hv := congrArg (fun x => (torusThickInvV x) 0) hmod; rw [h1.2.2, h2.2.2] at hv
      rw [hrv1, mul_one] at h2_le; simp [torusAntiE0, tgReflX2D, euc4SndCLM] at hv
      change (1 : ℝ) = z 2 at hv; linarith [(abs_le.mp h2_le).2]

/-- On `‖snd4 z‖ = 1` with `1/64 ≤ |z 0| ≤ 1/8` (`s1pssKown 0`), `T_arg` is strictly disjoint
from `q`'s own collar ray `[r_turn (y q), 1]` (`#720`). -/
theorem s1pss_Kown0_disj_ownRay {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (c₀ : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel) :
    let r_mid := (G.r_col (Sel.partner q.1 q.2).1 + 1) / 2
    let r_turn := (G.r_col (Sel.partner q.1 q.2).1 + r_mid) / 2
    Disjoint (((S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 ∘
        s1pssTarg t_p lam c₀ q) '' s1pssKown 0)
      ((G.C (Sel.partner q.1 q.2).1).disc.core ''
        {u : ClosedD2 | ∃ r' ∈ Set.Icc r_turn 1, u.1 = r' • rotAngle2D (t_p q) torusBaseE0}) := by
  intro r_mid r_turn
  let kq := (swFinalGroupA4Tor Sel q).1
  let jq := (swFinalGroupA4Tor Sel q).2
  rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hzK, hz0_lo, hz0_hi⟩, rfl⟩ ⟨u, ⟨r', hr', hu_eq⟩, huEq⟩
  have hmodq := s1pss_K0_mem_model t_p lam hlam htp c₀ q hzK
  have hrv1 : ‖euc4SndCLM z‖ = 1 := le_antisymm (by linarith [hzK.2.2.2]) hzK.2.2.1
  have hun1 : ‖u.1‖ = 1 := by
    have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    by_contra hne
    have hopen : u.1 ∈ OpenD2 := by rw [OpenD2, Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_ne hle hne
    apply G.open_disj (Sel.partner q.1 q.2).1 u hopen; left; left
    refine Set.mem_iUnion.mpr ⟨kq, ?_⟩
    rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨jq, ⟨_, hmodq, huEq.symm⟩⟩)
  have hr'1 : r' = 1 := by
    have hrt0 : 0 < r_turn := by dsimp only [r_turn, r_mid]; linarith [(G.hr_col (Sel.partner q.1 q.2).1).1]
    have hn : ‖u.1‖ = r' := by
      rw [hu_eq, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith [hr'.1])]
    linarith
  have hu_rot : u.1 = rotAngle2D (t_p q) torusBaseE0 := by rw [hu_eq, hr'1, one_smul]
  let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hun1⟩
  have hcb : (G.C (Sel.partner q.1 q.2).1).disc.core u =
      (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner q.1 q.2).1).map qa :=
    (G.C (Sel.partner q.1 q.2).1).disc.agrees_boundary qa
  rw [hcb] at huEq
  have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (Sel.partner q.1 q.2).1 qa
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
  have hrot_ne : rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0) ≠ rotAngle2D (t_p q) torusBaseE0 := by
    rw [s1pss_rotAngle_add]
    have hpos : 0 < |lam q * z 0| := by rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1]
    have hlt : |lam q * z 0| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1, (hlam q).2, Real.pi_gt_three]
    rcases lt_or_gt_of_ne (abs_pos.mp hpos) with hneg | hgt
    · exact s1pr_rotBase_ne_of_lt (show 0 < t_p q - (lam q * z 0 + t_p q) by linarith)
        (by rw [abs_of_neg hneg] at hlt; linarith)
    · exact (s1pr_rotBase_ne_of_lt (show 0 < (lam q * z 0 + t_p q) - t_p q by linarith)
        (by rw [abs_of_pos hgt] at hlt; linarith)).symm
  cases hBq : swFinalGroupA4IsB Sel q
  · have hm1 : torusBasisAMap qa ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩, ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
        ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisAMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
    have hmod := (S1.t kq).htor_inj jq hm1 hmodq ((hEqB.1 hBq).symm.trans huEq)
    unfold torusBasisAMap s1pssTarg at hmod
    simp [qa, hBq, hrv1, rotAngle2D_zero] at hmod
    have h1 := torusThickInv_leftInverse (θ := u.1) (φ := torusAntiE0) (v := torusBaseE0) hun1 norm_torusAntiE0 norm_torusBaseE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0))
      (φ := rotAngle2D (z 1) torusAntiE0) (v := euc4SndCLM z)
      (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hrv1.le
    have hθ := congrArg torusThickInvTheta hmod; rw [h1.1, h2.1, hu_rot] at hθ
    exact hrot_ne hθ.symm
  · have hm1 : torusBasisBMap qa ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩, ⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩),
        ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩), ⟨?_, Set.mem_univ _⟩,
        by unfold torusBasisBMap; simp [qa, rotAngle2D_zero]⟩
      change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
    have htn : ‖tgReflX2D false (euc4SndCLM z)‖ = 1 := by
      have hsq : ‖tgReflX2D false (euc4SndCLM z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
      rw [hrv1] at hsq; nlinarith [norm_nonneg (tgReflX2D false (euc4SndCLM z))]
    have hmod := (S1.t kq).htor_inj jq hm1 hmodq ((hEqB.2 hBq).symm.trans huEq)
    unfold torusBasisBMap s1pssTarg at hmod
    simp [qa, hBq, hrv1, rotAngle2D_zero] at hmod
    have h1 := torusThickInv_leftInverse (θ := torusAntiE0) (φ := u.1) (v := torusAntiE0) norm_torusAntiE0 hun1 norm_torusAntiE0.le
    have h2 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0)
      (φ := rotAngle2D (lam q * z 0) (rotAngle2D (t_p q) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM z))
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) htn.le
    have hφ := congrArg torusThickInvPhi hmod; rw [h1.2.1, h2.2.1, hu_rot] at hφ
    exact hrot_ne hφ.symm

/-- Radial resqueeze invariance of `s1pssTarg`: maps `s1pssKext 1` / `s1pssKrim 1` / `s1pssKown 1`
at `c_tot = c₀ * s_sq` into `s1pssKext s_ray` / `s1pssKrim s_ray` / `s1pssKown s_ray` at `c₀`. -/
lemma s1pss_targ_resqueeze {Sel : Extra05EPunctureSelection G}
    (t_p lam c₀ c_tot : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel)
    {s_sq s_ray : ℝ} (hsq0 : 0 < s_sq) (hsq_ray : s_sq ≤ s_ray) (hct : c_tot q = c₀ q * s_sq)
    {z : Euc4} (hzK : z ∈ s1pssKext 1) :
    ∃ z' : Euc4, z' ∈ s1pssKext s_ray ∧
      (z ∈ s1pssKrim 1 → z' ∈ s1pssKrim s_ray) ∧
      (z ∈ s1pssKown 1 → z' ∈ s1pssKown s_ray) ∧
      s1pssTarg t_p lam c_tot q z = s1pssTarg t_p lam c₀ q z' := by
  set r_v := ‖euc4SndCLM z‖
  have hr_ge : 1 ≤ r_v := hzK.2.2.1
  have hr_le : r_v ≤ 2 := by linarith [hzK.2.2.2]
  have hr0 : 0 < r_v := by linarith
  set u := r_v⁻¹ • euc4SndCLM z
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
  set r_eff := 1 + s_sq * (r_v - 1)
  have hreff_ge : 1 ≤ r_eff := by dsimp only [r_eff]; nlinarith
  have hreff_le : r_eff ≤ 1 + s_ray := by dsimp only [r_eff]; nlinarith
  let z' : Euc4 := euc2ProdToEuc4 (euc4FstCLM z, r_eff • u)
  have hz'0 : z' 0 = z 0 := rfl
  have hz'1 : z' 1 = z 1 := rfl
  have hz'n : ‖euc4SndCLM z'‖ = r_eff := by
    rw [show euc4SndCLM z' = r_eff • u from s1pss_snd_prod _ _, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hz'K : z' ∈ s1pssKext s_ray := ⟨by rw [hz'0]; exact hzK.1, by rw [hz'1]; exact hzK.2.1,
    by rw [hz'n]; exact hreff_ge, by rw [hz'n]; exact hreff_le⟩
  refine ⟨z', hz'K, ?_, ?_, ?_⟩
  · rintro ⟨_, hz0, hrim⟩
    refine ⟨hz'K, by rw [hz'0]; exact hz0, ?_⟩
    rcases hrim with h1 | h2
    · exact Or.inl (by rw [hz'1]; exact h1)
    · right
      have hz'2 : z' 2 = r_eff * (r_v⁻¹ * z 2) := rfl
      rw [hz'2, hz'n, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r_eff),
        abs_of_pos (inv_pos.mpr hr0)]
      have : r_v⁻¹ * |z 2| ≤ 45 / 47 := by
        have hmul := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hr0).le
        have hcan : r_v⁻¹ * ((45 / 47 : ℝ) * r_v) = 45 / 47 := by field_simp [hr0.ne']
        linarith
      nlinarith
  · rintro ⟨_, hlo, hhi⟩; exact ⟨hz'K, by rw [hz'0]; exact hlo, by rw [hz'0]; exact hhi⟩
  · have hzu : ‖euc4SndCLM z'‖⁻¹ • euc4SndCLM z' = u := by
      rw [hz'n, show euc4SndCLM z' = r_eff • u from s1pss_snd_prod _ _, smul_smul,
        inv_mul_cancel₀ (by linarith), one_smul]
    have hrad : 1 + c_tot q * (r_v - 1) = 1 + c₀ q * (r_eff - 1) := by rw [hct]; dsimp only [r_eff]; ring
    unfold s1pssTarg; dsimp only; rw [hz'0, hz'1, hzu, hz'n, ← hrad]

/-- Explicit evaluation of `s1pssTarg` at `euc2ProdToEuc4 (![s₁, s₂], r_v • u)`. -/
lemma s1pss_targ_eval_prod {Sel : Extra05EPunctureSelection G}
    (t_p lam c_tot : S2BPuncIdx Sel → ℝ) (q : S2BPuncIdx Sel)
    (s₁ s₂ r_v : ℝ) (u : Euc 2) (hr1 : 1 ≤ r_v) (hu : ‖u‖ = 1) :
    let z : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)
    ‖euc4SndCLM z‖ = r_v ∧
    s1pssTarg t_p lam c_tot q z =
      if swFinalGroupA4IsB Sel q then
        torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (r_v - 1)) • tgReflX2D false u)
      else
        torusThickMap (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0))
          (rotAngle2D s₂ torusAntiE0) ((1 + c_tot q * (r_v - 1)) • u) := by
  intro z
  have hzn : ‖euc4SndCLM z‖ = r_v := by
    rw [show euc4SndCLM z = r_v • u from s1pss_snd_prod _ _, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hzu : ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z = u := by
    rw [hzn, show euc4SndCLM z = r_v • u from s1pss_snd_prod _ _, smul_smul,
      inv_mul_cancel₀ (by linarith), one_smul]
  refine ⟨hzn, ?_⟩
  unfold s1pssTarg; dsimp only; rw [hzu, hzn]; rfl

lemma s1pss_strip_of_Kext {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hStripK : ∀ q, ∀ z ∈ s1pssKext 1, ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g),
      (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
      (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
        (S1.t k').torusMap j' '' modelPuncturedTorus4D) :
    ∀ q (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 3 / 16 → 3 / 8 ≤ |s₂| → |s₂| ≤ 5 / 8 → 1 ≤ r_v → r_v ≤ 17 / 16 → ‖u‖ = 1 →
      ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g), (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
      (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2
        (if swFinalGroupA4IsB Sel q then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0)) ((1 + c_tot q * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam q * s₁) (rotAngle2D (t_p q) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0) ((1 + c_tot q * (r_v - 1)) • u)) ∉
        (S1.t k').torusMap j' '' modelPuncturedTorus4D := by
  intro q s₁ s₂ r_v u hs1 _ hs2_hi hr1 hr17 hu k' j' hne
  obtain ⟨hzn, htg⟩ := s1pss_targ_eval_prod t_p lam c_tot q s₁ s₂ r_v u hr1 hu
  rw [← htg]
  exact hStripK q _ ⟨by change |s₁| ≤ 3 / 16; exact hs1, by change |s₂| ≤ 11 / 16; linarith,
    by rw [hzn]; exact hr1, by rw [hzn]; linarith⟩ k' j' hne

lemma s1pss_outerRim_of_Krim {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hRimK : ∀ q, ∀ z ∈ s1pssKrim 1,
      (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
        Set.range (G.C (Sel.partner q.1 q.2).1).disc.core) :
    ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
      |r_v * u 0| ≤ 45 / 32 → (21 / 32 ≤ |s₂| ∨ 47 / 32 ≤ r_v) →
      (if swFinalGroupA4IsB Sel p then
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
      else
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∉
        Set.range (G.C (Sel.partner p.1 p.2).1).disc.core := by
  intro p s₁ s₂ r_v u hs1 hs2 hr1 hr32 hu hru hrim
  obtain ⟨hzn, htg⟩ := s1pss_targ_eval_prod t_p lam c_tot p s₁ s₂ r_v u hr1 hu
  have happ : (if swFinalGroupA4IsB Sel p then
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
    else
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (s1pssTarg t_p lam c_tot p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) := by
    rw [htg]; split_ifs <;> rfl
  rw [happ]
  refine hRimK p _ ⟨⟨by change |s₁| ≤ 3 / 16; linarith, by change |s₂| ≤ 11 / 16; exact hs2,
    by rw [hzn]; exact hr1, by rw [hzn]; linarith⟩, by change |s₁| ≤ 1 / 8; exact hs1, ?_⟩
  rcases hrim with h1 | h2
  · exact Or.inl (by change 21 / 32 ≤ |s₂|; exact h1)
  · right; rw [hzn]; change |r_v * u 0| ≤ (45 / 47 : ℝ) * r_v; linarith

lemma s1pss_ownRay_of_Kown {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hOwnK : ∀ q, ∀ z ∈ s1pssKown 1,
      (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c_tot q z) ∉
        (G.C (Sel.partner q.1 q.2).1).disc.core ''
          {u : ClosedD2 | ∃ r' ∈ Set.Ico ((G.r_col (Sel.partner q.1 q.2).1 + (G.r_col (Sel.partner q.1 q.2).1 + 1) / 2) / 2) 1,
            u.1 = r' • rotAngle2D (t_p q) torusBaseE0}) :
    ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 1 / 64 ≤ |s₁| → |s₁| ≤ 1 / 8 → |s₂| ≤ 11 / 16 → 1 ≤ r_v → r_v ≤ 2 → ‖u‖ = 1 →
      (if swFinalGroupA4IsB Sel p then
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
      else
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∉
        (G.C (Sel.partner p.1 p.2).1).disc.core ''
          {u' : ClosedD2 | ∃ r' ∈ Set.Ico ((G.r_col (Sel.partner p.1 p.2).1 + (G.r_col (Sel.partner p.1 p.2).1 + 1) / 2) / 2) 1,
            u'.1 = r' • rotAngle2D (t_p p) torusBaseE0} := by
  intro p s₁ s₂ r_v u hs1_lo hs1_hi hs2 hr1 hr32 hu
  obtain ⟨hzn, htg⟩ := s1pss_targ_eval_prod t_p lam c_tot p s₁ s₂ r_v u hr1 hu
  have happ : (if swFinalGroupA4IsB Sel p then
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))
    else
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
        (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
        (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (s1pssTarg t_p lam c_tot p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) := by
    rw [htg]; split_ifs <;> rfl
  rw [happ]
  exact hOwnK p _ ⟨⟨by change |s₁| ≤ 3 / 16; linarith, by change |s₂| ≤ 11 / 16; exact hs2,
    by rw [hzn]; exact hr1, by rw [hzn]; linarith⟩, by change 1 / 64 ≤ |s₁|; exact hs1_lo, by change |s₁| ≤ 1 / 8; exact hs1_hi⟩

end PreSlideSeamA1B

#print axioms Poincare4DModern.Core.s1pss_Krim0_disj_core
#print axioms Poincare4DModern.Core.s1pss_Kown0_disj_ownRay

end Poincare4DModern.Core
