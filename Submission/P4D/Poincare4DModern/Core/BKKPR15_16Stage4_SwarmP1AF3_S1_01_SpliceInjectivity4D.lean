import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_01_TargetAndUncondExport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_02_OutwardSplice4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub1 — Module 01: Decoupled `Extra` Bundle & `spOutA_ext` Global Injectivity
(`BKKPR15_16Stage4_SwarmP1AF3_S1_01_SpliceInjectivity4D`)

1. **Decoupled `Extra` Bundle (`SwarmP1AF3_S1_CapInnerOwnBodyClear`, `SwarmP1AF3_S1_ExtraFull`)**:
   - Combines `V6AttackFrontier2Extra Qv` (non-vacuously inhabited by `v6attack_f2_exists_v5_with_extra`)
     with `cap_inner_disj_own_body` (`∀ k j, Disjoint ((Qv.capSmooth k j).disc.framing '' {‖p.1‖ ≤ 1/2})
     (Qv.Q.transverseSurface k).body.thickening`), ZERO `v7` churn!
   - Projects to Claude-gated `SwarmP1AStage3ExtraCore` and directly exposes
     `SwarmV5Close.v5c_exists_outward_capA_universal` on `ExtraCore`.
2. **Refined `25/32`-Proximity (`swarmP1AF3_S1_spOutA_ext_near_5_8`)**:
   - For `0 < ε ≤ 1/256` and `25/32 < ‖p.1‖`, `spOutA_ext ε (handleToEuc4 p)` stays within `ε` of
     `spOutA_modelBodyPosZ3 ∪ swarmModelMeridianA.framing '' {q | 5/8 ≤ ‖q.1‖}` (strictly away from
     `‖q.1‖ ≤ 1/2`).
3. **Global Core & Thin-Collar Injectivity (`swarmP1AF3_S1_spOutA_ext_core_injOn`,
   `swarmP1AF3_S1_spOutA_ext_thin_injOn_nbhd`)**:
   - Proves `u ↦ spOutA_ext ε (handleToEuc4 (u, 0))` is globally injective on `{1/2 ≤ ‖u‖ ≤ 1}`.
   - Extracts a uniform thin-collar injectivity margin `δ_inj ∈ (0, 1/4]` on
     `{1/2 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}` by compactness + `spOutA_ext_bijective_fderiv`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExtraBundleAndHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Inner-half own-body clearance predicate on `Qv`: the inner `{‖p.1‖ ≤ 1/2}` framing of every
prepared cap avoids its own transverse surface thickening `(Qv.Q.transverseSurface k).body.thickening`. -/
def SwarmP1AF3_S1_CapInnerOwnBodyClear
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Prop :=
  ∀ (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k)),
    Disjoint
      ((Qv.capSmooth k j).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
      (Qv.Q.transverseSurface k).body.thickening

/-- Full decoupled Stage-3 extra bundle for Frontier #3 Stage-4 Sub1 (ZERO `v7` interface churn):
combines `V6AttackFrontier2Extra Qv` (unconditionally exported from closed Frontier #2 by
`v6attack_f2_exists_v5_with_extra`) with `SwarmP1AF3_S1_CapInnerOwnBodyClear Qv`. -/
structure SwarmP1AF3_S1_ExtraFull
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Prop where
  v6Extra : V6AttackFrontier2Extra Qv
  cap_inner_disj_own_body : SwarmP1AF3_S1_CapInnerOwnBodyClear Qv

/-- Projection of `SwarmP1AF3_S1_ExtraFull` into Claude-gated `SwarmP1AStage3ExtraCore`. -/
theorem SwarmP1AF3_S1_ExtraFull.toExtraCore
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AF3_S1_ExtraFull Qv) :
    SwarmP1AStage3ExtraCore η P Qv hLift where
  capA_matches_model_collar := fun k p hp => by
    rw [← Qv.capSmooth_eq k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))]
    exact hFull.v6Extra.capA_matches_model_collar k p hp
  cornerChart_imgBall_pairwise_disjoint := hFull.v6Extra.cornerChart_pw

omit [SecondCountableTopology M] in
/-- Any point of `Metric.closedBall (0 : Euc4) 4` maps into `C.imgBall` whenever `4 * C.scale ≤ C.radius`. -/
lemma swarmP1AF3_S1_scaledEmbed_mem_imgBall
    {K' : Set M} {C : SmoothChart4D M K'} (hR4 : 4 * C.scale ≤ C.radius)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    C.scaledEmbed z ∈ C.imgBall := by
  refine ⟨C.scaledAffine z, ?_, rfl⟩
  rw [Metric.mem_closedBall]
  have hdist : dist (C.scaledAffine z) C.center = C.scale * ‖z‖ := by
    change dist (C.center + C.scale • z) C.center = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
  rw [hdist]
  have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
  nlinarith [C.scale_pos]

/-- Re-use of already-compiled `SwarmV5Close.v5c_exists_outward_capA_universal` (Claude PASS `52,616`)
directly on `(Qv, hLift)` carrying `SwarmP1AStage3ExtraCore` (works with ZERO `cap_inner_disj_own_body`). -/
theorem swarmP1AF3_S1_universal_outward_capA_on_extraCore
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hCore : SwarmP1AStage3ExtraCore η P Qv hLift)
    (k : Qv.Q.S.κ) {Z_fix : Set M} (hZ_cl : IsClosed Z_fix)
    (hZ_disj : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
      Set.range (Qv.Q.torusPuncture k).framing) Z_fix) :
    Nonempty (SwarmV5Close.V5COutwardCapAData Qv hLift k Z_fix) :=
  SwarmV5Close.v5c_exists_outward_capA_universal Qv hLift k hZ_cl hZ_disj

end ExtraBundleAndHelpers

/-! ## Section 2: Refined `25/32`-Proximity & Global Core/Collar Injectivity of `spOutA_ext ε` -/

section SpliceInjectivityAndProximity

private lemma spOutA_R1_ge_25_32 {ε r β : ℝ} (hε0 : 0 < ε) (hε256 : ε ≤ 1 / 256)
    (hr25 : 25 / 32 ≤ r) (hr1 : r ≤ 1) (hβ : |β| ≤ 1 / 8) :
    (25 / 32 : ℝ) ≤ spOutA_R1 ε r β := by
  obtain ⟨hcs_lo, _⟩ := spOutA_cos_sub_sin_bounds hβ
  have h1 : (25 / 32 : ℝ) ≤ r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) := by nlinarith
  by_cases h13 : r ≤ 13 / 16
  · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; linarith
  · push Not at h13
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
    obtain ⟨hs0, _⟩ := spOutA_s2_bounds h13.le
    obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 hr1
    have hρlt : spOutA_rhoEff ε r ≤ 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
    have hρnn : 0 ≤ spOutA_rhoEff ε r := le_trans (by positivity) hρlo
    have hcos_ge : -1 ≤ Real.cos (spOutA_theta r - β) := Real.neg_one_le_cos _
    have hfac : (15 / 16 : ℝ) ≤ 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by nlinarith
    have h2 : (25 / 32 : ℝ) ≤ spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) := by
      nlinarith
    unfold spOutA_R1; nlinarith

/-- **Refined `25/32`-Proximity (`swarmP1AF3_S1_spOutA_ext_near_5_8`)**:
For EVERY `0 < ε ≤ 1/256` and `p : StandardHandle` with `25/32 < ‖p.1‖`, `spOutA_ext ε (handleToEuc4 p)`
lies within Euclidean distance `≤ ε` of
`spOutA_modelBodyPosZ3 ∪ swarmModelMeridianA.framing '' {q | 5/8 ≤ ‖q.1‖}` (strictly away from
`‖q.1‖ ≤ 1/2`!). -/
theorem swarmP1AF3_S1_spOutA_ext_near_5_8 {ε : ℝ} (hε0 : 0 < ε) (hε256 : ε ≤ 1 / 256)
    (p : StandardHandle) (hp : 25 / 32 < ‖(p.1 : Euc 2)‖) :
    ∃ z₀ ∈ spOutA_modelBodyPosZ3 ∪
        swarmModelMeridianA.framing '' {q : StandardHandle | (5 / 8 : ℝ) ≤ ‖(q.1 : Euc 2)‖},
      ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ ≤ ε := by
  obtain ⟨z₀, hz₀, hdist⟩ := spOutA_ext_near_posZ3_or_meridianA hε0 hε256 p (by linarith)
  rcases hz₀ with hB | ⟨q, _, rfl⟩
  · exact ⟨z₀, Or.inl hB, hdist⟩
  · refine ⟨swarmModelMeridianA.framing q, Or.inr ⟨q, ?_, rfl⟩, hdist⟩
    change (5 / 8 : ℝ) ≤ ‖(q.1 : Euc 2)‖
    by_contra hlt
    push Not at hlt
    have hβp : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hβq : |(q.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp q.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hfst_p : (25 / 32 : ℝ) ≤ ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p))‖ := by
      rw [(spOutA_ext_norms hε0 (by linarith) p).1]
      exact spOutA_R1_ge_25_32 hε0 hε256 hp.le (mem_closedBall_zero_iff.mp p.1.2) hβp
    obtain ⟨hca_lo, hca_hi⟩ := spOutA_cos_add_sin_bounds hβq
    have hpos_q : 0 < 1 + (Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by
      linarith
    have hfst_q : ‖euc4FstCLM (swarmModelMeridianA.framing q)‖ ≤ (5 / 8 : ℝ) * (1 + 5 / 256) := by
      have heq : euc4FstCLM (swarmModelMeridianA.framing q) =
          (1 + (Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8)) / 64) •
            swarmDiskShift2D (-(q.1 : Euc 2)) := by
        simp [swarmModelMeridianA, swarmMeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM,
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [heq, norm_smul, Real.norm_of_nonneg hpos_q.le, norm_swarmDiskShift2D, norm_neg]
      nlinarith [norm_nonneg (q.1 : Euc 2)]
    have hlip : ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q)‖ ≤
        ‖spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q‖ := by
      have hsq : ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q)‖ ^ 2 ≤
          ‖spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q‖ ^ 2 := by
        set d := spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q
        have h1 := spOutA_euc4_norm_sq (euc4FstCLM d) (euc4SndCLM d)
        have h2 : euc2ProdToEuc4 (euc4FstCLM d, euc4SndCLM d) = d := euc2ProdToEuc4_euc4ToEuc2Prod d
        rw [h2] at h1
        nlinarith [sq_nonneg ‖euc4SndCLM d‖]
      nlinarith [norm_nonneg (euc4FstCLM (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q)),
        norm_nonneg (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q)]
    rw [map_sub] at hlip
    have htri : ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p))‖ -
        ‖euc4FstCLM (swarmModelMeridianA.framing q)‖ ≤
        ‖euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) - euc4FstCLM (swarmModelMeridianA.framing q)‖ :=
      norm_sub_norm_le _ _
    linarith

private lemma spOutA_R1_add_R2_le_two {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hr1 : r ≤ 7 / 8) :
    spOutA_R1 ε r 0 + spOutA_R2 ε r 0 ≤ 2 := by
  have hsq_pos : 0 < Real.sqrt 2 := by linarith [spOutA_sqrt2_bounds.1]
  obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 (r := r) (by linarith)
  have hR2 : spOutA_R2 ε r 0 = 1 + spOutA_rhoEff ε r / Real.sqrt 2 := by
    unfold spOutA_R2
    rw [spOutA_theta_eq_3pi4 hr1, spOutA_sin_3pi4_sub, Real.cos_zero, Real.sin_zero]
    ring
  have hcos : Real.cos (spOutA_theta r - 0) = -(1 / Real.sqrt 2) := by
    rw [spOutA_theta_eq_3pi4 hr1, spOutA_cos_3pi4_sub, Real.cos_zero, Real.sin_zero]; ring
  have hdiv_le : spOutA_rhoEff ε r / Real.sqrt 2 ≤ 1 / 64 + 1 / 128 := by
    rw [div_le_iff₀ hsq_pos]
    nlinarith [spOutA_sqrt2_bounds.1]
  have hterm1 : r * (1 + (1 / 64 : ℝ) * (Real.cos 0 - Real.sin 0)) ≤ 1 - spOutA_rhoEff ε r / Real.sqrt 2 := by
    rw [Real.cos_zero, Real.sin_zero]; linarith
  by_cases h13 : r ≤ 13 / 16
  · unfold spOutA_R1; rw [spOutA_tau1_zero h13, hR2]; linarith
  · push Not at h13
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
    obtain ⟨hs0, hs1⟩ := spOutA_s2_bounds (r := r) h13.le
    have hfac_nn : 0 ≤ 1 - spOutA_rhoEff ε r / Real.sqrt 2 := by linarith
    have hterm2 : spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - 0)) ≤
        1 - spOutA_rhoEff ε r / Real.sqrt 2 := by
      rw [hcos]
      have h1 : 1 + spOutA_rhoEff ε r * -(1 / Real.sqrt 2) = 1 - spOutA_rhoEff ε r / Real.sqrt 2 := by ring
      rw [h1]; nlinarith
    have hR1_le : spOutA_R1 ε r 0 ≤ 1 - spOutA_rhoEff ε r / Real.sqrt 2 := by
      unfold spOutA_R1; nlinarith
    rw [hR2]; linarith

private lemma spOutA_R1_add_R2_gt_two {ε r : ℝ} (hε0 : 0 < ε) (hr0 : 7 / 8 < r) (hr1 : r ≤ 1) :
    2 < spOutA_R1 ε r 0 + spOutA_R2 ε r 0 := by
  have hR1 : spOutA_R1 ε r 0 = 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r) := by
    unfold spOutA_R1
    rw [spOutA_tau1_one (by linarith), spOutA_s2_eq_one hr0.le, sub_zero]
    ring
  have hR2 : spOutA_R2 ε r 0 = 1 + spOutA_rhoEff ε r * Real.sin (spOutA_theta r) := by
    unfold spOutA_R2; rw [sub_zero]
  have hρpos : 0 < spOutA_rhoEff ε r :=
    lt_of_lt_of_le (by linarith [spOutA_sqrt2_bounds.1]) (spOutA_rhoEff_bounds hε0 (r := r) hr1).1
  obtain ⟨hθlo, _⟩ := spOutA_theta_bounds r
  have htr_pos : 0 < Real.smoothTransition ((r - 7 / 8) / (3 / 32)) := by
    unfold Real.smoothTransition
    have hx : 0 < (r - 7 / 8) / (3 / 32 : ℝ) := div_pos (by linarith) (by norm_num)
    exact div_pos (expNegInvGlue.pos_of_pos hx)
      (add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hx) (expNegInvGlue.nonneg _))
  have hθlt : spOutA_theta r < 3 * Real.pi / 4 := by
    unfold spOutA_theta; nlinarith [Real.pi_pos]
  have hsum_pos : 0 < Real.cos (spOutA_theta r) + Real.sin (spOutA_theta r) := by
    have hadd : Real.sin (spOutA_theta r + Real.pi / 4) =
        (Real.sin (spOutA_theta r) + Real.cos (spOutA_theta r)) / Real.sqrt 2 := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
      field_simp [hsq]; rw [Real.sq_sqrt (by norm_num)]
    have hsin : 0 < Real.sin (spOutA_theta r + Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hadd] at hsin
    have hsq_pos : 0 < Real.sqrt 2 := by linarith [spOutA_sqrt2_bounds.1]
    have := (div_pos_iff_of_pos_right hsq_pos).mp hsin
    linarith
  rw [hR1, hR2]; nlinarith

private lemma spOutA_R1_strictMono_zone1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) :
    StrictMonoOn (fun r => spOutA_R1 ε r 0) (Set.Icc (1 / 2 : ℝ) (7 / 8)) := by
  have hsq_pos : 0 < Real.sqrt 2 := by linarith [spOutA_sqrt2_bounds.1]
  have hcont : Continuous (fun r => spOutA_R1 ε r 0) :=
    (contDiff_spOutA_R1 ε).continuous.comp (continuous_id.prodMk continuous_const)
  have h1 : StrictMonoOn (fun r => spOutA_R1 ε r 0) (Set.Icc (1 / 2 : ℝ) (13 / 16)) := by
    intro x hx y hy hxy
    dsimp only
    unfold spOutA_R1
    rw [spOutA_tau1_zero hx.2, spOutA_tau1_zero hy.2, Real.cos_zero, Real.sin_zero]
    linarith
  have h2 : StrictMonoOn (fun r => spOutA_R1 ε r 0) (Set.Icc (13 / 16 : ℝ) (27 / 32)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    set c : ℝ := 1 - (Real.sqrt 2 / 64 + ε) / Real.sqrt 2
    have hdiv_lt : (Real.sqrt 2 / 64 + ε) / Real.sqrt 2 < 1 / 16 :=
      (div_lt_iff₀ hsq_pos).mpr (by nlinarith [spOutA_sqrt2_bounds.1])
    have hc_gt : (15 / 16 : ℝ) < c := by dsimp only [c]; linarith
    have hev : (fun t => spOutA_R1 ε t 0) =ᶠ[𝓝 r]
        fun t => (1 - spOutA_tau1 t) * (t * (65 / 64)) + spOutA_tau1 t * (spOutA_a t * c) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      unfold spOutA_R1
      rw [spOutA_s2_eq_a ht.2.le, spOutA_rhoEff_mid ε ht.1.le (by linarith [ht.2]),
        spOutA_theta_eq_3pi4 (by linarith [ht.2]), spOutA_cos_3pi4_sub,
        Real.cos_zero, Real.sin_zero]
      dsimp only [c]; ring
    have hd_τ : HasDerivAt spOutA_tau1 (deriv spOutA_tau1 r) r :=
      (contDiff_spOutA_tau1.differentiable (by simp) r).hasDerivAt
    have hd_A : HasDerivAt (fun t : ℝ => t * (65 / 64 : ℝ)) (65 / 64) r := by
      simpa using (hasDerivAt_id r).mul_const (65 / 64 : ℝ)
    have hd_B : HasDerivAt (fun t : ℝ => spOutA_a t * c) ((1 / 2) * c) r :=
      (hasDerivAt_spOutA_a r).mul_const c
    have hd : HasDerivAt (fun t => spOutA_R1 ε t 0)
        (((-deriv spOutA_tau1 r) * (r * (65 / 64)) + (1 - spOutA_tau1 r) * (65 / 64)) +
         (deriv spOutA_tau1 r * (spOutA_a r * c) + spOutA_tau1 r * ((1 / 2) * c))) r :=
      (((hd_τ.const_sub (1 : ℝ)).fun_mul hd_A).fun_add (hd_τ.fun_mul hd_B)).congr_of_eventuallyEq hev
    rw [hd.deriv]
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
    have hτ' : 0 ≤ deriv spOutA_tau1 r := deriv_spOutA_tau1_nonneg r
    have ha_ge : (23 / 25 : ℝ) ≤ spOutA_a r := by unfold spOutA_a; linarith [hr.1]
    have hBA : 0 < spOutA_a r * c - r * (65 / 64) := by nlinarith [hr.2]
    nlinarith
  have h3 : StrictMonoOn (fun r => spOutA_R1 ε r 0) (Set.Icc (27 / 32 : ℝ) (7 / 8)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun r hr => ?_
    rw [interior_Icc] at hr
    have hev : (fun t => spOutA_R1 ε t 0) =ᶠ[𝓝 r]
        fun t => spOutA_s2 t * (1 - spOutA_rhoEff ε t / Real.sqrt 2) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      unfold spOutA_R1
      rw [spOutA_tau1_one ht.1.le, spOutA_theta_eq_3pi4 ht.2.le, spOutA_cos_3pi4_sub,
        Real.cos_zero, Real.sin_zero]
      ring
    have hd_s2 : HasDerivAt spOutA_s2 (deriv spOutA_s2 r) r :=
      (contDiff_spOutA_s2.differentiable (by simp) r).hasDerivAt
    have hd_rho : HasDerivAt (spOutA_rhoEff ε) (deriv (spOutA_rhoEff ε) r) r :=
      ((contDiff_spOutA_rhoEff ε).differentiable (by simp) r).hasDerivAt
    have hd : HasDerivAt (fun t => spOutA_R1 ε t 0)
        (deriv spOutA_s2 r * (1 - spOutA_rhoEff ε r / Real.sqrt 2) +
          spOutA_s2 r * -(deriv (spOutA_rhoEff ε) r / Real.sqrt 2)) r :=
      (hd_s2.fun_mul ((hd_rho.div_const (Real.sqrt 2)).const_sub (1 : ℝ))).congr_of_eventuallyEq hev
    rw [hd.deriv]
    have hs2' : 0 < deriv spOutA_s2 r := deriv_spOutA_s2_pos hr.2
    have hrho' : deriv (spOutA_rhoEff ε) r ≤ 0 := deriv_spOutA_rhoEff_nonpos hε0 hr.1.le
    obtain ⟨hs0, _⟩ := spOutA_s2_bounds (r := r) (by linarith [hr.1])
    obtain ⟨_, hρhi⟩ := spOutA_rhoEff_bounds hε0 (r := r) (by linarith [hr.2])
    have hfac : 0 < 1 - spOutA_rhoEff ε r / Real.sqrt 2 := by
      rw [sub_pos, div_lt_one hsq_pos]; linarith [spOutA_sqrt2_bounds.1, spOutA_sqrt2_bounds.2]
    have hterm2 : 0 ≤ spOutA_s2 r * -(deriv (spOutA_rhoEff ε) r / Real.sqrt 2) :=
      mul_nonneg (by linarith) (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hrho' hsq_pos.le))
    nlinarith
  intro x hx y hy hxy
  by_cases hx1 : x ≤ 13 / 16
  · by_cases hy1 : y ≤ 13 / 16
    · exact h1 ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
    · push Not at hy1
      have hmid : spOutA_R1 ε x 0 ≤ spOutA_R1 ε (13 / 16) 0 :=
        h1.monotoneOn ⟨hx.1, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
      by_cases hy2 : y ≤ 27 / 32
      · exact lt_of_le_of_lt hmid (h2 ⟨le_rfl, by norm_num⟩ ⟨hy1.le, hy2⟩ hy1)
      · push Not at hy2
        exact lt_of_le_of_lt hmid
          (lt_trans (h2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
            (h3 ⟨le_rfl, by norm_num⟩ ⟨hy2.le, hy.2⟩ hy2))
  · push Not at hx1
    by_cases hx2 : x ≤ 27 / 32
    · by_cases hy2 : y ≤ 27 / 32
      · exact h2 ⟨hx1.le, hx2⟩ ⟨by linarith, hy2⟩ hxy
      · push Not at hy2
        have hmid : spOutA_R1 ε x 0 ≤ spOutA_R1 ε (27 / 32) 0 :=
          h2.monotoneOn ⟨hx1.le, hx2⟩ ⟨by norm_num, le_rfl⟩ hx2
        exact lt_of_le_of_lt hmid (h3 ⟨le_rfl, by norm_num⟩ ⟨hy2.le, hy.2⟩ hy2)
    · push Not at hx2
      exact h3 ⟨hx2.le, hx.2⟩ ⟨by linarith, hy.2⟩ hxy

private lemma spOutA_theta_strictAntiOn :
    StrictAntiOn spOutA_theta (Set.Icc (7 / 8 : ℝ) (31 / 32)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_spOutA_theta.continuous.continuousOn
    fun r hr => ?_
  rw [interior_Icc] at hr
  have hlin : HasDerivAt (fun t : ℝ => (t - 7 / 8) / (3 / 32 : ℝ)) (1 / (3 / 32 : ℝ)) r :=
    ((hasDerivAt_id r).sub_const (7 / 8 : ℝ)).div_const (3 / 32 : ℝ)
  have htr_diff : DifferentiableAt ℝ Real.smoothTransition ((r - 7 / 8) / (3 / 32 : ℝ)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) _
  have htr : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t - 7 / 8) / (3 / 32 : ℝ)))
      (deriv Real.smoothTransition ((r - 7 / 8) / (3 / 32 : ℝ)) * (1 / (3 / 32 : ℝ))) r := by
    simpa [Function.comp_def] using htr_diff.hasDerivAt.comp r hlin
  have hd : HasDerivAt spOutA_theta
      (-((Real.pi / 2) * (deriv Real.smoothTransition ((r - 7 / 8) / (3 / 32 : ℝ)) * (1 / (3 / 32 : ℝ))))) r :=
    (htr.const_mul (Real.pi / 2)).const_sub (3 * Real.pi / 4)
  rw [hd.deriv]
  have hpos := SwarmV5Close.v5c_deriv_smoothTransition_pos
    (t := (r - 7 / 8) / (3 / 32 : ℝ)) (div_pos (by linarith [hr.1]) (by norm_num))
    ((div_lt_one (by norm_num)).mpr (by linarith [hr.2]))
  have hpi := Real.pi_pos
  nlinarith

private lemma spOutA_R1_R2_injOn_zone2 {ε : ℝ} (hε0 : 0 < ε)
    {r₁ r₂ : ℝ} (hr1_lo : 7 / 8 < r₁) (hr1_hi : r₁ ≤ 1)
    (hr2_lo : 7 / 8 < r₂) (hr2_hi : r₂ ≤ 1)
    (hR1 : spOutA_R1 ε r₁ 0 = spOutA_R1 ε r₂ 0)
    (hR2 : spOutA_R2 ε r₁ 0 = spOutA_R2 ε r₂ 0) :
    r₁ = r₂ := by
  have hEq1 : ∀ {r : ℝ}, 7 / 8 < r → spOutA_R1 ε r 0 - 1 = spOutA_rhoEff ε r * Real.cos (spOutA_theta r) := by
    intro r hr; unfold spOutA_R1
    rw [spOutA_tau1_one (by linarith), spOutA_s2_eq_one hr.le, sub_zero]; ring
  have hEq2 : ∀ {r : ℝ}, spOutA_R2 ε r 0 - 1 = spOutA_rhoEff ε r * Real.sin (spOutA_theta r) := by
    intro r; unfold spOutA_R2; rw [sub_zero]; ring
  have hρpos : ∀ {r : ℝ}, r ≤ 1 → 0 < spOutA_rhoEff ε r := fun hr =>
    lt_of_lt_of_le (by linarith [spOutA_sqrt2_bounds.1]) (spOutA_rhoEff_bounds hε0 (r := _) hr).1
  have hsin_pos : ∀ r : ℝ, 0 < Real.sin (spOutA_theta r) := fun r => by
    simpa [sub_zero] using spOutA_sin_theta_sub_pos (r := r) (β := 0) (by norm_num)
  have hcot_eq : Real.cos (spOutA_theta r₁) / Real.sin (spOutA_theta r₁) =
      Real.cos (spOutA_theta r₂) / Real.sin (spOutA_theta r₂) := by
    have h1 : (spOutA_R1 ε r₁ 0 - 1) / (spOutA_R2 ε r₁ 0 - 1) =
        (spOutA_R1 ε r₂ 0 - 1) / (spOutA_R2 ε r₂ 0 - 1) := by rw [hR1, hR2]
    rw [hEq1 hr1_lo, hEq1 hr2_lo, hEq2, hEq2,
      mul_div_mul_left _ _ (hρpos hr1_hi).ne', mul_div_mul_left _ _ (hρpos hr2_hi).ne'] at h1
    exact h1
  have hθ_eq : spOutA_theta r₁ = spOutA_theta r₂ := by
    have hsin_sub : Real.sin (spOutA_theta r₂ - spOutA_theta r₁) = 0 := by
      rw [Real.sin_sub]
      have hmul := (div_eq_div_iff (hsin_pos r₁).ne' (hsin_pos r₂).ne').mp hcot_eq
      linarith
    obtain ⟨h1lo, h1hi⟩ := spOutA_theta_bounds r₁
    obtain ⟨h2lo, h2hi⟩ := spOutA_theta_bounds r₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne' hsin_sub
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := spOutA_theta r₁ - spOutA_theta r₂)
        (by linarith) (by linarith [Real.pi_pos])
      rw [show spOutA_theta r₂ - spOutA_theta r₁ = -(spOutA_theta r₁ - spOutA_theta r₂) by ring,
        Real.sin_neg] at hsin_sub
      linarith
  have hρ_eq : spOutA_rhoEff ε r₁ = spOutA_rhoEff ε r₂ := by
    have h2 : spOutA_R2 ε r₁ 0 - 1 = spOutA_R2 ε r₂ 0 - 1 := by rw [hR2]
    rw [hEq2, hEq2, hθ_eq] at h2
    exact mul_right_cancel₀ (hsin_pos r₂).ne' h2
  exact (spOutA_rhoEff_strictAntiOn hε0).injOn (by linarith : (55 / 64 : ℝ) ≤ r₁)
    (by linarith : (55 / 64 : ℝ) ≤ r₂) hρ_eq

/-- **Global Core Injectivity of `spOutA_ext ε` (`swarmP1AF3_S1_spOutA_ext_core_injOn`)**:
For EVERY `0 < ε ≤ 1/128`, the 2D core map `u ↦ spOutA_ext ε (handleToEuc4 (u, 0))` is globally
injective on the outer half-annulus `{u : ClosedD2 | 1/2 ≤ ‖u‖}`! -/
theorem swarmP1AF3_S1_spOutA_ext_core_injOn {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) :
    Set.InjOn
      (fun u : ClosedD2 => spOutA_ext ε (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)))
      {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  have hu₁' : (1 / 2 : ℝ) ≤ ‖(u₁ : Euc 2)‖ := hu₁
  have hu₂' : (1 / 2 : ℝ) ≤ ‖(u₂ : Euc 2)‖ := hu₂
  let p₁ : StandardHandle := (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
  let p₂ : StandardHandle := (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hn₁ := spOutA_ext_norms hε0 hε1 p₁
  have hn₂ := spOutA_ext_norms hε0 hε1 p₂
  have hR1 : spOutA_R1 ε ‖(u₁ : Euc 2)‖ 0 = spOutA_R1 ε ‖(u₂ : Euc 2)‖ 0 := by
    have h := congrArg (fun z => ‖euc4FstCLM z‖) hEq
    simpa [p₁, p₂] using hn₁.1.symm.trans (h.trans hn₂.1)
  have hR2 : spOutA_R2 ε ‖(u₁ : Euc 2)‖ 0 = spOutA_R2 ε ‖(u₂ : Euc 2)‖ 0 := by
    have h := congrArg (fun z => ‖euc4SndCLM z‖) hEq
    simpa [p₁, p₂] using hn₁.2.symm.trans (h.trans hn₂.2)
  have hr_eq : ‖(u₁ : Euc 2)‖ = ‖(u₂ : Euc 2)‖ := by
    by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 7 / 8
    · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 7 / 8
      · exact (spOutA_R1_strictMono_zone1 hε0 hε1).injOn ⟨hu₁', h1⟩ ⟨hu₂', h2⟩ hR1
      · push Not at h2
        have hle := spOutA_R1_add_R2_le_two hε0 hε1 h1
        have hgt := spOutA_R1_add_R2_gt_two hε0 h2 (mem_closedBall_zero_iff.mp u₂.2)
        linarith
    · push Not at h1
      by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 7 / 8
      · have hle := spOutA_R1_add_R2_le_two hε0 hε1 h2
        have hgt := spOutA_R1_add_R2_gt_two hε0 h1 (mem_closedBall_zero_iff.mp u₁.2)
        linarith
      · push Not at h2
        exact spOutA_R1_R2_injOn_zone2 hε0 h1 (mem_closedBall_zero_iff.mp u₁.2)
          h2 (mem_closedBall_zero_iff.mp u₂.2) hR1 hR2
  have hfst := congrArg euc4FstCLM hEq
  simp only [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div] at hfst
  rw [hr_eq] at hfst
  have hR1_pos : 0 < spOutA_R1 ε ‖(u₂ : Euc 2)‖ 0 := by
    by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 7 / 8
    · have hhalf : spOutA_R1 ε (1 / 2) 0 = (1 / 2 : ℝ) * (65 / 64) := by
        unfold spOutA_R1
        rw [spOutA_tau1_zero (by norm_num), Real.cos_zero, Real.sin_zero]; ring
      have hge := (spOutA_R1_strictMono_zone1 hε0 hε1).monotoneOn
        ⟨le_rfl, by norm_num⟩ ⟨hu₂', h2⟩ hu₂'
      linarith
    · push Not at h2
      have hgt := spOutA_R1_add_R2_gt_two hε0 h2 (mem_closedBall_zero_iff.mp u₂.2)
      have hR2_le : spOutA_R2 ε ‖(u₂ : Euc 2)‖ 0 < 3 / 2 := by
        unfold spOutA_R2
        have hρ := (spOutA_rhoEff_bounds hε0 (r := ‖(u₂ : Euc 2)‖) (mem_closedBall_zero_iff.mp u₂.2)).2
        have hρnn : 0 ≤ spOutA_rhoEff ε ‖(u₂ : Euc 2)‖ :=
          le_trans (by positivity) (spOutA_rhoEff_bounds hε0 (r := ‖(u₂ : Euc 2)‖) (mem_closedBall_zero_iff.mp u₂.2)).1
        have hsin_le : Real.sin (spOutA_theta ‖(u₂ : Euc 2)‖ - 0) ≤ 1 := Real.sin_le_one _
        nlinarith [spOutA_sqrt2_bounds.2]
      linarith
  have hhat_pos : 0 < spOutA_R1Hat ε ‖(u₂ : Euc 2)‖ 0 := by
    have hmul := spOutA_R1Hat_mul ε ‖(u₂ : Euc 2)‖ 0
    have hr_pos : 0 < ‖(u₂ : Euc 2)‖ := by linarith
    nlinarith
  have hsh : swarmDiskShift2D (-(u₁ : Euc 2)) = swarmDiskShift2D (-(u₂ : Euc 2)) :=
    smul_right_injective (Euc 2) hhat_pos.ne' hfst
  exact Subtype.ext (neg_injective (swarmDiskShift2D_bijective.1 hsh))

/-- **Thin-Collar Global Injectivity (`swarmP1AF3_S1_spOutA_ext_thin_injOn_nbhd`)**:
For EVERY `0 < ε ≤ 1/128`, there exists `δ_inj ∈ (0, 1/4]` such that
`p ↦ spOutA_ext ε (handleToEuc4 (spOutA_qThin p))` is globally injective on
`{p : StandardHandle | 1/2 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}`! -/
theorem swarmP1AF3_S1_spOutA_ext_thin_injOn_nbhd {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128) :
    ∃ δ_inj : ℝ, 0 < δ_inj ∧ δ_inj ≤ 1 / 4 ∧
      Set.InjOn (fun p : StandardHandle => spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} := by
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ p q : StandardHandle,
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 1 / ((n : ℝ) + 4) ∧
      (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ ∧ ‖(q.2 : Euc 2)‖ ≤ 1 / ((n : ℝ) + 4) ∧
      spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) = spOutA_ext ε (handleToEuc4 (spOutA_qThin q)) ∧
      p ≠ q := by
    intro n
    have hd0 : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hd4 : 1 / ((n : ℝ) + 4) ≤ (1 / 4 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hnot := hno (1 / ((n : ℝ) + 4)) hd0 hd4
    unfold Set.InjOn at hnot
    push Not at hnot
    rcases hnot with ⟨p, hp, q, hq, heq, hne⟩
    exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, heq, hne⟩
  choose p q hp1 hp2 hq1 hq2 hEq hne using hex
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A : Set StandardHandle := {x : StandardHandle | (1 / 2 : ℝ) ≤ ‖(x.1 : Euc 2)‖}
  have hA_cpt : IsCompact A :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hAA_cpt : IsCompact (A ×ˢ A) := hA_cpt.prod hA_cpt
  obtain ⟨⟨p₀, q₀⟩, ⟨hp₀A, hq₀A⟩, φ, hφ_mono, hφ_lim⟩ :=
    hAA_cpt.tendsto_subseq (x := fun n => (p n, q n)) (fun n => ⟨hp1 n, hq1 n⟩)
  have hp_lim : Tendsto (fun n => p (φ n)) atTop (𝓝 p₀) := hφ_lim.fst_nhds
  have hq_lim : Tendsto (fun n => q (φ n)) atTop (𝓝 q₀) := hφ_lim.snd_nhds
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 3 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
      refine h0.congr fun k => ?_
      push_cast; ring_nf
    exact h1.comp hφ_mono.tendsto_atTop
  have hp₀_w0 : (p₀.2 : Euc 2) = 0 := by
    have hnorm : Tendsto (fun n => ‖((p (φ n)).2 : Euc 2)‖) atTop (𝓝 ‖(p₀.2 : Euc 2)‖) :=
      ((continuous_subtype_val.comp continuous_snd).norm.continuousAt.tendsto).comp hp_lim
    have hle : ‖(p₀.2 : Euc 2)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm hinv_zero (Eventually.of_forall fun n => hp2 (φ n))
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hq₀_w0 : (q₀.2 : Euc 2) = 0 := by
    have hnorm : Tendsto (fun n => ‖((q (φ n)).2 : Euc 2)‖) atTop (𝓝 ‖(q₀.2 : Euc 2)‖) :=
      ((continuous_subtype_val.comp continuous_snd).norm.continuousAt.tendsto).comp hq_lim
    have hle : ‖(q₀.2 : Euc 2)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto hnorm hinv_zero (Eventually.of_forall fun n => hq2 (φ n))
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let F : Euc4 → Euc4 := spOutA_ext ε ∘ spOutA_thinMap
  have hF_cd : ContDiff ℝ ∞ F := (contDiff_spOutA_ext ε).comp contDiff_spOutA_thinMap
  have hF_handle : ∀ x : StandardHandle,
      F (handleToEuc4 x) = spOutA_ext ε (handleToEuc4 (spOutA_qThin x)) := fun x => by
    dsimp only [F, Function.comp_apply]
    have hw : ‖euc4SndCLM (handleToEuc4 x)‖ ≤ 11 / 10 := by
      have : euc4SndCLM (handleToEuc4 x) = (x.2 : Euc 2) := by
        simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [this]; linarith [mem_closedBall_zero_iff.mp x.2.2]
    rw [← spOutA_thinCl_eq_thin hw, spOutA_thinCl_handle x]
  have hF_cont : Continuous (fun x : StandardHandle => F (handleToEuc4 x)) :=
    hF_cd.continuous.comp isEmbedding_handleToEuc4.continuous
  have hFp₀q₀ : F (handleToEuc4 p₀) = F (handleToEuc4 q₀) :=
    tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hp_lim)
      ((hF_cont.continuousAt.tendsto.comp hq_lim).congr fun n => by
        dsimp only [Function.comp_apply]
        rw [hF_handle, hF_handle, (hEq (φ n)).symm])
  have hp₀_eq : p₀ = (p₀.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
    Prod.ext rfl (Subtype.ext hp₀_w0)
  have hq₀_eq : q₀ = (q₀.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
    Prod.ext rfl (Subtype.ext hq₀_w0)
  have hthin_zero : ∀ u : ClosedD2,
      spOutA_qThin (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
        (u, ⟨0, mem_closedBall_self zero_le_one⟩) := fun u =>
    Prod.ext rfl (Subtype.ext (smul_zero _))
  have hp₀q₀_eq : p₀ = q₀ := by
    rw [hF_handle, hF_handle, hp₀_eq, hq₀_eq, hthin_zero, hthin_zero] at hFp₀q₀
    have hu := swarmP1AF3_S1_spOutA_ext_core_injOn hε0 hε1 hp₀A hq₀A hFp₀q₀
    rw [hp₀_eq, hq₀_eq, hu]
  subst hp₀q₀_eq
  let z₀ : Euc4 := handleToEuc4 p₀
  have hbij : Function.Bijective (fderiv ℝ F z₀) := by
    rw [fderiv_comp z₀ ((contDiff_spOutA_ext ε).differentiable (by simp) _)
      (contDiff_spOutA_thinMap.differentiable (by simp) _)]
    have harg : spOutA_thinMap z₀ = handleToEuc4 (spOutA_qThin p₀) := by
      have hw : ‖euc4SndCLM z₀‖ ≤ 11 / 10 := by
        have : euc4SndCLM z₀ = (p₀.2 : Euc 2) := by
          simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [this]; linarith [mem_closedBall_zero_iff.mp p₀.2.2]
      rw [← spOutA_thinCl_eq_thin hw, spOutA_thinCl_handle p₀]
    rw [harg]
    exact (spOutA_ext_bijective_fderiv hε0 hε1 (spOutA_qThin p₀) hp₀A).comp (spOutA_thinMap_bij z₀)
  obtain ⟨W, hW_open, hz₀W, _, hWinj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d (M := Euc4) isOpen_univ hF_cd.contMDiff.contMDiffOn
      (Set.mem_univ z₀) (by simpa [chartAt] using hbij)
  have hU_nhds : handleToEuc4 ⁻¹' W ∈ 𝓝 p₀ :=
    isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hz₀W)
  have hev_p : ∀ᶠ n in atTop, p (φ n) ∈ handleToEuc4 ⁻¹' W := hp_lim.eventually hU_nhds
  have hev_q : ∀ᶠ n in atTop, q (φ n) ∈ handleToEuc4 ⁻¹' W := hq_lim.eventually hU_nhds
  obtain ⟨n, hpn, hqn⟩ := (hev_p.and hev_q).exists
  have hFeq : F (handleToEuc4 (p (φ n))) = F (handleToEuc4 (q (φ n))) := by
    rw [hF_handle, hF_handle, hEq (φ n)]
  exact hne (φ n) (isEmbedding_handleToEuc4.injective (hWinj hpn hqn hFeq))

end SpliceInjectivityAndProximity

#print axioms SwarmP1AF3_S1_ExtraFull.toExtraCore
#print axioms swarmP1AF3_S1_universal_outward_capA_on_extraCore
#print axioms swarmP1AF3_S1_spOutA_ext_near_5_8
#print axioms swarmP1AF3_S1_spOutA_ext_core_injOn
#print axioms swarmP1AF3_S1_spOutA_ext_thin_injOn_nbhd

end Poincare4DModern.Core
