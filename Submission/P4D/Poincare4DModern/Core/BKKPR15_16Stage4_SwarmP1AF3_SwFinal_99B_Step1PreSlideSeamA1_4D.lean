/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1B_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Seam Slice A1: Compact Ray-Clearing Shell Radius
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreSlideSeamA1_4D`)

Compact zero-`SwFinal_99B`-dependency ray-shell clearance theorem **`s1pss_rayClear_shellRadius`**:
combines `s1pss_K0_disj_otherRay`, `G.lf`, and compactness of `s1pssKext` to produce
`s_ray ∈ (0, 1/2]` and a closed shell image `Z_ray` containing `Φ₀ q '' {z ∈ U4s | 1 ≤ ‖snd4 z‖ ≤ 1 + s_ray}`
disjoint from every other crossing `p ≠ q`'s collar ray `[r_turn (y p), 1)`.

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

section PreSlideSeamA1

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

/-- **Master Ray-Clearing Shell Radius (`s1pss_rayClear_shellRadius`)**:
For each crossing `q`, produces a shell radius `s_ray ∈ (0, 1/2]` and a closed set `Z_ray`
containing `Φ₀ q '' {z ∈ U4s | 1 ≤ ‖snd4 z‖ ≤ 1 + s_ray}` that is disjoint from every other
crossing `p ≠ q`'s collar ray `[r_turn (y p), 1)`. -/
theorem s1pss_rayClear_shellRadius
    {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (c₀ : S2BPuncIdx Sel → ℝ) (Φ₀ : S2BPuncIdx Sel → Euc4 → M)
    (hEval₀ : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c₀ p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c₀ p * (r_v - 1)) • tgReflX2D false u))))
    (q : S2BPuncIdx Sel) :
    let r_mid := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + 1) / 2
    let r_turn := fun i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => (G.r_col i + r_mid i) / 2
    ∃ (s_ray : ℝ) (Z_ray : Set M),
      0 < s_ray ∧ s_ray ≤ 1 / 2 ∧ IsClosed Z_ray ∧
      (∀ z ∈ swFinalGroupA4Usub, 1 ≤ ‖euc4SndCLM z‖ → ‖euc4SndCLM z‖ ≤ 1 + s_ray → Φ₀ q z ∈ Z_ray) ∧
      (∀ z ∈ s1pssKext s_ray, ∀ (k' : Qv.Q.S.κ) (j' : Fin (S1.C k').g),
        (⟨k', j'⟩ : Σ k, Fin (S1.C k).g) ≠ swFinalGroupA4Tor Sel q →
        (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c₀ q z) ∉
          (S1.t k').torusMap j' '' modelPuncturedTorus4D) ∧
      (∀ z ∈ s1pssKrim s_ray,
        (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c₀ q z) ∉
          Set.range (G.C (Sel.partner q.1 q.2).1).disc.core) ∧
      (∀ z ∈ s1pssKown s_ray,
        (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (s1pssTarg t_p lam c₀ q z) ∉
          (G.C (Sel.partner q.1 q.2).1).disc.core ''
            {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner q.1 q.2).1) 1,
              u.1 = r' • rotAngle2D (t_p q) torusBaseE0}) ∧
      (∀ p : S2BPuncIdx Sel, p ≠ q →
        Disjoint Z_ray ((G.C (Sel.partner p.1 p.2).1).disc.core ''
          {u : ClosedD2 | ∃ r' ∈ Set.Ico (r_turn (Sel.partner p.1 p.2).1) 1,
            u.1 = r' • rotAngle2D (t_p p) torusBaseE0})) ∧
      (∀ z ∈ s1pssKext s_ray,
        s1pssTarg t_p lam c₀ q z ∈ (S1.t (swFinalGroupA4Tor Sel q).1).torusOpenDom (swFinalGroupA4Tor Sel q).2) := by
  classical
  intro r_mid r_turn
  let kq := (swFinalGroupA4Tor Sel q).1
  let jq := (swFinalGroupA4Tor Sel q).2
  have hTarg_cont := s1pss_continuousOn_Targ (G := G) t_p lam c₀ q
  have hTarg_eq (z : Euc4) (h34 : 3 / 4 ≤ ‖euc4SndCLM z‖) :
      Φ₀ q z = (S1.t kq).torusMap jq (s1pssTarg t_p lam c₀ q z) := by
    set r_v := ‖euc4SndCLM z‖; set u_v := r_v⁻¹ • euc4SndCLM z
    have hrv0 : 0 < r_v := by linarith
    have hun : ‖u_v‖ = 1 := by
      dsimp only [u_v]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv0.le, inv_mul_cancel₀ hrv0.ne']
    have hz_eq : z = euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, z 1], r_v • u_v) := by
      have hv : r_v • u_v = euc4SndCLM z := by dsimp only [u_v]; rw [smul_smul, mul_inv_cancel₀ hrv0.ne', one_smul]
      rw [hv]; ext k; fin_cases k <;> rfl
    have hev := hEval₀ q (z 0) (z 1) r_v u_v h34 hun
    conv_lhs => rw [hz_eq]
    unfold s1pssTarg; dsimp only; split_ifs with hB
    · exact hev.2 hB
    · exact hev.1 (Bool.eq_false_iff.mpr hB)
  have hsdom_ex : ∃ s_dom : ℝ, 0 < s_dom ∧ s_dom ≤ 1 / 2 ∧
      ∀ z ∈ s1pssKext s_dom, s1pssTarg t_p lam c₀ q z ∈ (S1.t kq).torusOpenDom jq := by
    let O_gt : Set Euc4 := {z : Euc4 | 3 / 4 < ‖euc4SndCLM z‖}
    have hO : IsOpen O_gt := isOpen_lt continuous_const euc4SndCLM.continuous.norm
    have hO_sub : O_gt ⊆ {z : Euc4 | 3 / 4 ≤ ‖euc4SndCLM z‖} := fun _ h => le_of_lt (show (3 / 4 : ℝ) < ‖euc4SndCLM _‖ from h)
    let U_d : Set Euc4 := O_gt ∩ s1pssTarg t_p lam c₀ q ⁻¹' (S1.t kq).torusOpenDom jq
    have hUd_open : IsOpen U_d := (hTarg_cont.mono hO_sub).isOpen_inter_preimage hO ((S1.t kq).htor_open jq)
    have hK0_sub : s1pssKext 0 ⊆ U_d := fun z hz =>
      ⟨by change (3 / 4 : ℝ) < ‖euc4SndCLM z‖; linarith [hz.2.2.1],
       (S1.t kq).htor_dom jq (s1pss_K0_mem_model t_p lam hlam htp c₀ q hz)⟩
    obtain ⟨ε, hε0, hth⟩ := (s1pss_isCompact_Kext 0).exists_thickening_subset_open hUd_open hK0_sub
    refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε0) (by norm_num), min_le_right _ _, fun z hz => ?_⟩
    set r_v := ‖euc4SndCLM z‖; set u_v := r_v⁻¹ • euc4SndCLM z
    have hrv0 : 0 < r_v := by linarith [hz.2.2.1]
    have hun : ‖u_v‖ = 1 := by
      dsimp only [u_v]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv0.le, inv_mul_cancel₀ hrv0.ne']
    let z0 : Euc4 := euc2ProdToEuc4 (euc4FstCLM z, u_v)
    have hz0_K0 : z0 ∈ s1pssKext 0 := by
      refine ⟨by change |z 0| ≤ 3 / 16; exact hz.1, by change |z 1| ≤ 11 / 16; exact hz.2.1, ?_, ?_⟩
      · rw [show euc4SndCLM z0 = u_v from s1pss_snd_prod _ _, hun]
      · rw [show euc4SndCLM z0 = u_v from s1pss_snd_prod _ _, hun]; norm_num
    have hdist : dist z z0 < ε := by
      rw [dist_eq_norm]
      have hdiff : z - z0 = euc2ProdToEuc4 (0, (r_v - 1) • u_v) := by
        have hv : euc4SndCLM z - u_v = (r_v - 1) • u_v := by
          rw [sub_smul, one_smul]; dsimp only [u_v]; rw [smul_smul, mul_inv_cancel₀ hrv0.ne', one_smul]
        ext k; fin_cases k
        · change z 0 - z 0 = 0; ring
        · change z 1 - z 1 = 0; ring
        · exact congrArg (fun v : Euc 2 => v 0) hv
        · exact congrArg (fun v : Euc 2 => v 1) hv
      have hsq : ‖z - z0‖ ^ 2 = (r_v - 1) ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hu2 := EuclideanSpace.norm_sq_eq u_v
        rw [Fin.sum_univ_two, hun, one_pow] at hu2; simp only [Real.norm_eq_abs, sq_abs] at hu2
        simp [euc2ProdToEuc4, Real.norm_eq_abs, mul_pow, sq_abs]; nlinarith [hu2]
      have hle : ‖z - z0‖ ≤ r_v - 1 := by nlinarith [norm_nonneg (z - z0), hz.2.2.1]
      linarith [hz.2.2.2, min_le_left (ε / 2) (1 / 2)]
    exact (hth (Metric.mem_thickening_iff.mpr ⟨z0, hz0_K0, hdist⟩)).2
  obtain ⟨s_dom, hsdom0, hsdom_half, hsdom_mem⟩ := hsdom_ex
  let F_eval : Euc4 → M := (S1.t kq).torusMap jq ∘ s1pssTarg t_p lam c₀ q
  have hFeval_cont : ContinuousOn F_eval (s1pssKext s_dom) :=
    ((S1.t kq).htor_cd jq).continuousOn.comp
      (hTarg_cont.mono fun z hz => by show (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖; linarith [hz.2.2.1]) hsdom_mem
  let K_ray (p : S2BPuncIdx Sel) : Set M :=
    (G.C (Sel.partner p.1 p.2).1).disc.core ''
      {u : ClosedD2 | ∃ r' ∈ Set.Icc (r_turn (Sel.partner p.1 p.2).1) 1, u.1 = r' • rotAngle2D (t_p p) torusBaseE0}
  have hKray_cpt (p : S2BPuncIdx Sel) : IsCompact (K_ray p) := by
    let f_r (r' : ℝ) : M := (G.C (Sel.partner p.1 p.2).1).disc.extMap
      (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0))
    have hf_cont : Continuous f_r :=
      (G.C (Sel.partner p.1 p.2).1).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
    have hEq : K_ray p = f_r '' Set.Icc (r_turn (Sel.partner p.1 p.2).1) 1 := by
      ext m; constructor
      · rintro ⟨u, ⟨r', hr', hu⟩, rfl⟩
        refine ⟨r', hr', ?_⟩
        dsimp only [f_r]; rw [← hu]
        exact (G.C (Sel.partner p.1 p.2).1).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      · rintro ⟨r', hr', rfl⟩
        have hrt0 : 0 ≤ r_turn (Sel.partner p.1 p.2).1 := by
          dsimp only [r_turn, r_mid]; linarith [(G.hr_col (Sel.partner p.1 p.2).1).1]
        let u : ClosedD2 := ⟨r' • rotAngle2D (t_p p) torusBaseE0, by
          rw [mem_closedBall_zero_iff, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
            Real.norm_of_nonneg (hrt0.trans hr'.1)]; exact hr'.2⟩
        refine ⟨u, ⟨r', hr', rfl⟩, ?_⟩
        exact ((G.C (Sel.partner p.1 p.2).1).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hEq]; exact isCompact_Icc.image hf_cont
  let C_q : Set M := F_eval '' s1pssKext s_dom
  have hCq_cpt : IsCompact C_q := (s1pss_isCompact_Kext s_dom).image_of_continuousOn hFeval_cont
  let I_hit : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    {i | (Set.range (G.C i).disc.framing ∩ C_q).Nonempty}
  have hIhit_fin : I_hit.Finite := G.lf.finite_nonempty_inter_compact hCq_cpt
  have hfib_fin (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = i}.Finite := by
    have hinj : Set.InjOn (fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2)
        {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = i} := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hhit : (G.C (Sel.partner p₁.1 p₁.2).1).disc.core (Sel.partner p₁.1 p₁.2).2 =
          (G.C p₂.1).disc.core p₂.2.1 := by
        have hp_eq : Sel.partner p₁.1 p₁.2 = Sel.partner p₂.1 p₂.2 := Prod.ext (hp₁.trans hp₂.symm) hEq
        rw [hp_eq]; exact (Sel.partner_hit p₂.1 p₂.2).symm
      rcases Sel.partner_unique p₁.1 p₁.2 p₂.1 p₂.2.1 hhit with h | h
      · cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hu⟩
        congr 1; exact Subtype.ext hu.symm
      · exfalso; have hnot := Sel.partner_not_P p₁.1 p₁.2; rw [← h] at hnot; exact hnot p₂.2.2
    refine ((Sel.partner_set_fin i).subset fun v hv => ?_).of_finite_image hinj
    rcases hv with ⟨p, hp, rfl⟩; exact ⟨p.1, p.2, Prod.ext hp rfl⟩
  let S_q : Set (S2BPuncIdx Sel) := {p : S2BPuncIdx Sel | p ≠ q ∧ (K_ray p ∩ C_q).Nonempty}
  have hSq_fin : S_q.Finite := by
    refine (hIhit_fin.biUnion fun i _ => hfib_fin i).subset fun p hp => ?_
    rcases hp.2 with ⟨m, hmR, hmC⟩
    exact Set.mem_biUnion ⟨m, (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset (image_subset_range _ _ hmR), hmC⟩ rfl
  let Z_otherTor : Set M :=
    (⋃ k' : {k' : Qv.Q.S.κ // k' ≠ kq}, (S1.T k'.1).stage.toThickened.thickening) ∪
    (⋃ j' : {j' : Fin (S1.C kq).g // j' ≠ jq}, (S1.t kq).torusMap j'.1 '' modelPuncturedTorus4D)
  have hZother_cl : IsClosed Z_otherTor := by
    have h1 : IsClosed (⋃ k' : {k' : Qv.Q.S.κ // k' ≠ kq}, (S1.T k'.1).stage.toThickened.thickening) :=
      ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun k' =>
        (S1.T k'.1).stage.toThickened.isCompact_thickening.isClosed
    have h2 : IsClosed (⋃ j' : {j' : Fin (S1.C kq).g // j' ≠ jq}, (S1.t kq).torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t kq).htor_cd j'.1).continuousOn.mono ((S1.t kq).htor_dom j'.1))).isClosed
    exact h1.union h2
  let Z_fin : Set M := (⋃ p ∈ S_q, K_ray p) ∪ Z_otherTor
  have hZfin_cl : IsClosed Z_fin := (hSq_fin.isCompact_biUnion fun p _ => hKray_cpt p).isClosed.union hZother_cl
  have hK0_disj_Zfin : Disjoint (F_eval '' s1pssKext 0) Z_fin := by
    rw [Set.disjoint_left]; intro m hm0 hmZ
    rcases hmZ with hmR_u | hmO
    · rcases Set.mem_iUnion₂.mp hmR_u with ⟨p, hpS, hmR⟩
      exact Set.disjoint_left.mp (s1pss_K0_disj_otherRay t_p lam hlam htp hsep c₀ p q hpS.1) hm0 hmR
    · rcases hm0 with ⟨z, hz, rfl⟩
      have hmod := s1pss_K0_mem_model t_p lam hlam htp c₀ q hz
      rcases hmO with hmK | hmJ
      · rcases Set.mem_iUnion.mp hmK with ⟨⟨k', hk'⟩, hmk'⟩
        have hmq : F_eval z ∈ (S1.T kq).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨jq, ⟨_, hmod, rfl⟩⟩)
        exact Set.disjoint_left.mp (S1.stage1_pw hk') hmk' hmq
      · rcases Set.mem_iUnion.mp hmJ with ⟨⟨j', hj'⟩, hmj'⟩
        exact Set.disjoint_left.mp ((S1.t kq).htor_pw hj') hmj' ⟨_, hmod, rfl⟩
  obtain ⟨s_ray0, hsray0, hsray0_le, hsray0_disj⟩ :=
    s1pss_min_shellRadius hsdom0 (s1pss_isCompact_Kext s_dom) (fun _ h => h.2.2.1)
      (fun hle _ h => ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩)
      (fun _ _ _ h hl => ⟨h.1, h.2.1, h.2.2.1, hl⟩) (fun h => h.2.2.2) hFeval_cont hZfin_cl hK0_disj_Zfin
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCore_cl : IsClosed (Set.range (G.C (Sel.partner q.1 q.2).1).disc.core) :=
    (isCompact_range (G.C (Sel.partner q.1 q.2).1).disc.core.continuous).isClosed
  obtain ⟨s_rim, hsrim0, _, hsrim_disj⟩ :=
    s1pss_min_shellRadius hsdom0 (s1pss_isCompact_Krim s_dom) (fun _ h => h.1.2.2.1)
      (fun hle _ h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by linarith [h.1.2.2.2]⟩, h.2⟩)
      (fun _ _ _ h hl => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, hl⟩, h.2⟩) (fun h => h.1.2.2.2)
      (hFeval_cont.mono (by exact fun _ h => h.1)) hCore_cl (s1pss_Krim0_disj_core t_p lam hlam htp c₀ q)
  obtain ⟨s_own, hsown0, _, hsown_disj⟩ :=
    s1pss_min_shellRadius hsdom0 (s1pss_isCompact_Kown s_dom) (fun _ h => h.1.2.2.1)
      (fun hle _ h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by linarith [h.1.2.2.2]⟩, h.2⟩)
      (fun _ _ _ h hl => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, hl⟩, h.2⟩) (fun h => h.1.2.2.2)
      (hFeval_cont.mono (by exact fun _ h => h.1)) (hKray_cpt q).isClosed (s1pss_Kown0_disj_ownRay t_p lam hlam htp c₀ q)
  let s_ray : ℝ := min s_ray0 (min s_rim s_own)
  have hsray_pos : 0 < s_ray := lt_min hsray0 (lt_min hsrim0 hsown0)
  have hsray_le : s_ray ≤ s_dom := (min_le_left _ _).trans hsray0_le
  have hsray_disj : Disjoint (F_eval '' s1pssKext s_ray) Z_fin :=
    hsray0_disj.mono_left (Set.image_mono (show s1pssKext s_ray ⊆ s1pssKext s_ray0 from
      fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2, min_le_left s_ray0 (min s_rim s_own)]⟩))
  let Z_ray : Set M := F_eval '' s1pssKext s_ray
  have hKray_sub : s1pssKext s_ray ⊆ s1pssKext s_dom := fun z hz =>
    ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
  have hZray_cl : IsClosed Z_ray :=
    ((s1pss_isCompact_Kext s_ray).image_of_continuousOn (hFeval_cont.mono hKray_sub)).isClosed
  refine ⟨s_ray, Z_ray, hsray_pos, hsray_le.trans hsdom_half, hZray_cl, ?_, ?_, ?_, ?_, ?_, fun z hz => hsdom_mem z (hKray_sub hz)⟩
  · intro z hz hge1 hle
    have hzK : z ∈ s1pssKext s_ray := ⟨hz.1.le, hz.2.1.le, hge1, hle⟩
    rw [hTarg_eq z (by linarith)]
    exact ⟨z, hzK, rfl⟩
  · intro z hz k' j' hne hmem
    have hO : F_eval z ∈ Z_otherTor := by
      by_cases hk : k' = kq
      · subst hk
        have hj : j' ≠ jq := fun h => hne (by subst h; rfl)
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hj⟩, hmem⟩)
      · left; refine Set.mem_iUnion.mpr ⟨⟨k', hk⟩, ?_⟩
        rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hmem⟩)
    exact Set.disjoint_left.mp hsray_disj ⟨z, hz, rfl⟩ (Or.inr hO)
  · intro z hz hmC
    have hzR : z ∈ s1pssKrim s_rim :=
      ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, by linarith [hz.1.2.2.2, (min_le_right s_ray0 (min s_rim s_own)).trans (min_le_left _ _)]⟩, hz.2⟩
    exact Set.disjoint_left.mp hsrim_disj ⟨z, hzR, rfl⟩ hmC
  · intro z hz ⟨u, ⟨r', hr', hu⟩, huEq⟩
    have hzO : z ∈ s1pssKown s_own :=
      ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, by linarith [hz.1.2.2.2, (min_le_right s_ray0 (min s_rim s_own)).trans (min_le_right _ _)]⟩, hz.2⟩
    exact Set.disjoint_left.mp hsown_disj ⟨z, hzO, rfl⟩ ⟨u, ⟨r', Set.Ico_subset_Icc_self hr', hu⟩, huEq⟩
  · intro p hpq
    rw [Set.disjoint_left]; intro m hmZ ⟨u, ⟨r', hr', hu⟩, huEq⟩
    have hmR : m ∈ K_ray p := ⟨u, ⟨r', Set.Ico_subset_Icc_self hr', hu⟩, huEq⟩
    by_cases hpS : p ∈ S_q
    · exact Set.disjoint_left.mp hsray_disj hmZ (Or.inl (Set.mem_iUnion₂.mpr ⟨p, hpS, hmR⟩))
    · have hmC : m ∈ C_q := by rcases hmZ with ⟨z, hz, rfl⟩; exact ⟨z, hKray_sub hz, rfl⟩
      exact hpS ⟨hpq, m, hmR, hmC⟩

end PreSlideSeamA1

section PreSlideSeamA1Mono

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

private abbrev S1PSS1Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

lemma s1pss_baseRoom_mono_union {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSS1Cap R false i} {CB_ext : ∀ i, S1PSS1Cap R true i}
    {Z₁ Z₂ : Set M} (p : S2BPuncIdx Sel) :
    swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext (Z₁ ∪ Z₂) p ⊆
      swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z₁ p := fun _ hx =>
  ⟨hx.1, fun hZ => hx.2 (by
    rcases hZ with ((h1 | (h2 | h3)) | h4) | h5
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl h2))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h3)))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5)⟩

lemma s1pss_ubaseExact_mono_union {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1PSS1Cap R false i} {CB_ext : ∀ i, S1PSS1Cap R true i}
    {Z₁ Z₂ : Set M} (x : SwFinalGroupFPosIdx Sel) :
    swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext (Z₁ ∪ Z₂) x ⊆
      swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z₁ x :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (Or.inl h)⟩

lemma s1pss_squeeze_scale {s_sq : ℝ} (hs0 : 0 < s_sq) (hs128 : s_sq ≤ 1 / 128)
    {ρ_sh : SmoothEucDiffeo 2} {Ψ_sq : SmoothEucDiffeo 4}
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    (hΨ_eq : ∀ z : Euc4, Ψ_sq.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z)))
    (z : Euc4) (h34 : 3 / 4 ≤ ‖euc4SndCLM z‖) :
    let α := (1 + s_sq * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖
    Ψ_sq.toEquiv z 2 = α * z 2 ∧ Ψ_sq.toEquiv z 3 = α * z 3 ∧ 0 < α := by
  set r_v := ‖euc4SndCLM z‖; set u := r_v⁻¹ • euc4SndCLM z
  have hrv0 : 0 < r_v := by linarith
  have hun : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hrv0.le, inv_mul_cancel₀ hrv0.ne']
  have hlin : ρ_sh.toEquiv (euc4SndCLM z) = (1 + s_sq * (r_v - 1)) • u := by
    have hvec : euc4SndCLM z = r_v • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrv0.ne', one_smul]
    rw [hvec]; exact hρ_lin r_v u h34 hun
  have hsd : euc4SndCLM (Ψ_sq.toEquiv z) = (1 + s_sq * (r_v - 1)) • u := by
    rw [hΨ_eq, s1pss_snd_prod, hlin]
  have h2 : Ψ_sq.toEquiv z 2 = ((1 + s_sq * (r_v - 1)) / r_v) * z 2 := by
    have := congrArg (fun v : Euc 2 => v 0) hsd
    change Ψ_sq.toEquiv z 2 = (1 + s_sq * (r_v - 1)) * (r_v⁻¹ * z 2) at this; rw [this]; ring
  have h3 : Ψ_sq.toEquiv z 3 = ((1 + s_sq * (r_v - 1)) / r_v) * z 3 := by
    have := congrArg (fun v : Euc 2 => v 1) hsd
    change Ψ_sq.toEquiv z 3 = (1 + s_sq * (r_v - 1)) * (r_v⁻¹ * z 3) at this; rw [this]; ring
  exact ⟨h2, h3, div_pos (by nlinarith) hrv0⟩

lemma s1pss_squeeze_flankGe1 {s_sq : ℝ} (hs0 : 0 < s_sq) (hs128 : s_sq ≤ 1 / 128)
    {ρ_sh : SmoothEucDiffeo 2} {Ψ_sq : SmoothEucDiffeo 4}
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    (hρ_le1 : ∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1)
    (hΨ_eq : ∀ z : Euc4, Ψ_sq.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z)))
    (w : Euc4) (hr1 : 1 ≤ ‖euc4SndCLM w‖) : 1 ≤ ‖euc4SndCLM (Ψ_sq.toEquiv w)‖ := by
  by_cases h1 : ‖euc4SndCLM w‖ = 1
  · have hsc := s1pss_squeeze_scale hs0 hs128 hρ_lin hΨ_eq w (by linarith)
    have hsq := s1sg_snd_norm_sq (Ψ_sq.toEquiv w); have hsqw := s1sg_snd_norm_sq w
    rw [h1, sub_self, mul_zero, add_zero, div_one] at hsc; dsimp only at hsc
    rw [one_mul, one_mul] at hsc; rw [hsc.1, hsc.2.1, ← hsqw, h1] at hsq
    nlinarith [norm_nonneg (euc4SndCLM (Ψ_sq.toEquiv w))]
  · have hgt : 1 < ‖euc4SndCLM w‖ := lt_of_le_of_ne hr1 (Ne.symm h1)
    rw [hΨ_eq, s1pss_snd_prod]; by_contra hlt; push Not at hlt; have := (hρ_le1 _).mp hlt.le; linarith

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma s1pss_squeeze_walls {s_sq : ℝ} (hs0 : 0 < s_sq) (hs128 : s_sq ≤ 1 / 128)
    {ρ_sh : SmoothEucDiffeo 2} {Ψ_sq : SmoothEucDiffeo 4} {Φ₀ : Euc4 → M} {Kb : Set M}
    (hρ_lin : ∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 → ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u)
    (hρ_le1 : ∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1)
    (hΨ_eq : ∀ z : Euc4, Ψ_sq.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z, ρ_sh.toEquiv (euc4SndCLM z)))
    (hΨ_maps : MapsTo Ψ_sq.toEquiv swFinalGroupA4Usub swFinalGroupA4Usub)
    (hwall₀ : ∀ z ∈ swFinalGroupA4Usub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ₀ z ∉ Kb)
    (hwall5₀ : ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
      (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ₀ z ∉ Kb) :
    (∀ z ∈ swFinalGroupA4Usub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ₀ (Ψ_sq.toEquiv z) ∉ Kb) ∧
    (∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
      (z 1 ≤ -(3 / 8) ∨ 69 / 200 ≤ z 1 ∨ z 2 ≤ 0 ∨ |z 3| ≤ 1 / 2 ∨ |z 2| < |z 3|) → Φ₀ (Ψ_sq.toEquiv z) ∉ Kb) := by
  have h1c (z : Euc4) : Ψ_sq.toEquiv z 1 = z 1 := by rw [hΨ_eq]; rfl
  have hgt_p (z : Euc4) (hgt : 1 < ‖euc4SndCLM z‖) : 1 < ‖euc4SndCLM (Ψ_sq.toEquiv z)‖ := by
    rw [hΨ_eq, s1pss_snd_prod]; by_contra hle; push Not at hle; rw [hρ_le1] at hle; linarith
  refine ⟨fun z hz h => ?_, fun z hz hgt h5 => ?_⟩
  · apply hwall₀ (Ψ_sq.toEquiv z) (hΨ_maps hz)
    rcases h with ⟨h1, h2⟩ | ⟨hgt, h3⟩
    · exact Or.inl ⟨by rw [h1c]; exact h1, by rw [h1c]; exact h2⟩
    · have hsc := s1pss_squeeze_scale hs0 hs128 hρ_lin hΨ_eq z (by linarith)
      have hα1 : (1 + s_sq * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ ≤ 1 := by
        rw [div_le_one (by linarith)]; nlinarith
      exact Or.inr ⟨hgt_p z hgt, by rw [hsc.2.1, abs_mul, abs_of_pos hsc.2.2]; nlinarith [abs_nonneg (z 3)]⟩
  · have hsc := s1pss_squeeze_scale hs0 hs128 hρ_lin hΨ_eq z (by linarith)
    have hα1 : (1 + s_sq * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ ≤ 1 := by
      rw [div_le_one (by linarith)]; nlinarith
    apply hwall5₀ (Ψ_sq.toEquiv z) (hΨ_maps hz) (hgt_p z hgt)
    rcases h5 with h | h | h | h | h
    · exact Or.inl (by rw [h1c]; exact h)
    · exact Or.inr (Or.inl (by rw [h1c]; exact h))
    · exact Or.inr (Or.inr (Or.inl (by rw [hsc.1]; exact mul_nonpos_of_nonneg_of_nonpos hsc.2.2.le h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hsc.2.1, abs_mul, abs_of_pos hsc.2.2]; nlinarith [abs_nonneg (z 3)]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by
        rw [hsc.1, hsc.2.1, abs_mul, abs_mul, abs_of_pos hsc.2.2]; exact mul_lt_mul_of_pos_left h hsc.2.2))))

end PreSlideSeamA1Mono

#print axioms Poincare4DModern.Core.s1pss_rayClear_shellRadius

end Poincare4DModern.Core
