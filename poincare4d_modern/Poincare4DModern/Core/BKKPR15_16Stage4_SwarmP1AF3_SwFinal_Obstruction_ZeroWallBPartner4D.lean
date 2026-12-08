/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98_MasterAssemblyContract4D

/-!
# R1-E Formal Obstruction: B-Partner Zero-Wall Hit (`SwFinal_Obstruction_ZeroWallBPartner4D`)

Proves `swFinal_obstruction_zeroWall_BPartner` (`CLAUDE-CMD-40` R1-E) via
`R2B_05B2.r2b_swarmParTorusMap_mem_meridianB_iff` and 1D IVT on the `z 1 = 57/200` B-partner dock slice.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section BPartnerWallObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Signed wall-crossing function on the `z 1 = 57/200` B-partner dock slice. -/
def swFinalObsWallFn (c_tot : ℝ) (w : Euc4) : ℝ :=
  let r : ℝ := ‖euc4SndCLM w‖;
  let lam : ℝ := (1 + c_tot * (r - 1)) / r;
  -(lam * w 2) + (stripDeriv (lam * w 3))⁻¹

private lemma swFinalObsWallFn_continuousOn (c_tot : ℝ) :
    ContinuousOn (swFinalObsWallFn c_tot) {w : Euc4 | 0 < ‖euc4SndCLM w‖} := by
  have hr : Continuous (fun w : Euc4 => ‖euc4SndCLM w‖) := euc4SndCLM.continuous.norm
  have hlam : ContinuousOn (fun w : Euc4 => (1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖)
      {w : Euc4 | 0 < ‖euc4SndCLM w‖} :=
    (continuousOn_const.add (continuousOn_const.mul (hr.continuousOn.sub continuousOn_const))).div
      hr.continuousOn (fun w hw => ne_of_gt hw)
  have hp2 : ContinuousOn (fun w : Euc4 => w 2) {w : Euc4 | 0 < ‖euc4SndCLM w‖} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousOn
  have hp3 : ContinuousOn (fun w : Euc4 => w 3) {w : Euc4 | 0 < ‖euc4SndCLM w‖} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.continuousOn
  have hsd : ContinuousOn (fun w : Euc4 =>
      stripDeriv (((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 3))
      {w : Euc4 | 0 < ‖euc4SndCLM w‖} :=
    contDiff_stripDeriv.continuous.comp_continuousOn (hlam.mul hp3)
  exact (hlam.mul hp2).neg.add (hsd.inv₀ fun w _ => by
    have hb := (stripDeriv_bounds (((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 3)).1
    linarith)

private lemma swFinalObs_snd_sq (w : Euc4) :
    ‖euc4SndCLM w‖ ^ 2 = (w 2) ^ 2 + (w 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change |w 2| ^ 2 + |w 3| ^ 2 = _
  rw [sq_abs, sq_abs]

lemma swFinalObsWallFn_pos_of_z2_nonpos {c_tot : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    {w : Euc4} (hr : 3 / 4 ≤ ‖euc4SndCLM w‖) (hz2 : w 2 ≤ 0) :
    0 < swFinalObsWallFn c_tot w := by
  dsimp only [swFinalObsWallFn]
  have hr_pos : 0 < ‖euc4SndCLM w‖ := by linarith
  have hnum : 0 < 1 + c_tot * (‖euc4SndCLM w‖ - 1) := by nlinarith
  have hlam : 0 < (1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖ := div_pos hnum hr_pos
  have h1 : 0 ≤ -(((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 2) := by nlinarith
  have h2 : 0 < (stripDeriv (((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 3))⁻¹ := by
    have hb := (stripDeriv_bounds (((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 3)).1
    exact inv_pos.mpr (by linarith)
  linarith

lemma swFinalObsWallFn_neg_of_front_smallZ3 {c_tot : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    {w : Euc4} (hr : 1 < ‖euc4SndCLM w‖) (hz2 : 0 < w 2) (hz3 : |w 3| ≤ 1 / 2) :
    swFinalObsWallFn c_tot w < 0 := by
  dsimp only [swFinalObsWallFn]
  set r : ℝ := ‖euc4SndCLM w‖
  set lam : ℝ := (1 + c_tot * (r - 1)) / r
  have hr_pos : 0 < r := by linarith
  have hlr : lam * r = 1 + c_tot * (r - 1) := div_mul_cancel₀ _ hr_pos.ne'
  have hlr_gt1 : 1 < lam * r := by rw [hlr]; nlinarith
  have hlam_pos : 0 < lam := by nlinarith
  have hlam_lt1 : lam < 1 := by
    rw [show lam = (1 + c_tot * (r - 1)) / r from rfl, div_lt_one hr_pos]; nlinarith
  have hy_le : |lam * w 3| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hlam_pos]; nlinarith [abs_nonneg (w 3)]
  rw [stripDeriv_eq_arcsin_deriv hy_le, inv_inv]
  have hsq_sum : (lam * w 2) ^ 2 + (lam * w 3) ^ 2 = (lam * r) ^ 2 := by
    have h := swFinalObs_snd_sq w
    calc (lam * w 2) ^ 2 + (lam * w 3) ^ 2 = lam ^ 2 * ((w 2) ^ 2 + (w 3) ^ 2) := by ring
      _ = lam ^ 2 * r ^ 2 := by rw [← h]
      _ = (lam * r) ^ 2 := by ring
  have harg_nn : 0 ≤ 1 - (lam * w 3) ^ 2 := by
    have : (lam * w 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (lam * w 3)]
    linarith
  have hsq_lt : (Real.sqrt (1 - (lam * w 3) ^ 2)) ^ 2 < (lam * w 2) ^ 2 := by
    rw [Real.sq_sqrt harg_nn]; nlinarith
  have hlt : Real.sqrt (1 - (lam * w 3) ^ 2) < lam * w 2 := by
    nlinarith [Real.sqrt_nonneg (1 - (lam * w 3) ^ 2), mul_pos hlam_pos hz2]
  linarith

/-- Exact `W_glass` sufficiency on any Stage-1 `.parallelTorus` handle at `θ = torusAntiE0`. -/
theorem swFinal_obstruction_parTorus_antiE0_mem_v6StepDKbB
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB)
    (φ : BoundaryS1) {v : Euc 2}
    (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hWall : v 0 = -(stripDeriv (v 1))⁻¹)
    (hLift_eq : (S1.t k).torusMap j (torusThickMap torusAntiE0 φ.1 v) =
      (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
        (torusThickMap torusAntiE0 φ.1 v)) :
    (S1.t k).torusMap j (torusThickMap torusAntiE0 φ.1 v) ∈ v6StepDKbB Qv := by
  have hk_kind := hKind k j
  rw [hk] at hk_kind
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  let θ_anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hanti_fix : swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ_anti.1) = rotAngle2D 0 torusAntiE0 := by
    change swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) = _
    have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := (rotAngle2D_zero _).symm
    conv_lhs => rw [h0]
    rw [swarmPuncDiskDiffeo2D_eq_id_near_anti (by norm_num),
      swarmNarrowPinchMap_rotAntiE0 ρ (by norm_num), mul_zero]
  have hvf1_abs : |(swarmParFlipV1 sgn v) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  have hβ_le : |α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 1 / 8 := by
    have hsq2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hsa : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ Real.sqrt 2 * |(swarmParFlipV1 sgn v) 1| :=
      abs_stripAngle_le _
    have h1 : |ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ (1 / 1600 : ℝ) * (2 * (5 / 4)) := by
      rw [abs_mul, abs_of_pos hρ0]
      have h2 : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 * (5 / 4) :=
        hsa.trans (by nlinarith [abs_nonneg ((swarmParFlipV1 sgn v) 1), Real.sqrt_nonneg 2])
      nlinarith [abs_nonneg (stripAngle ((swarmParFlipV1 sgn v) 1))]
    have htri := abs_add_le α (ρ * stripAngle ((swarmParFlipV1 sgn v) 1))
    rw [abs_of_pos hα0] at htri
    linarith
  have hsq_le : (0 : ℝ) ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [zero_pow (by norm_num), zero_add, ← sq_abs]
    nlinarith [abs_nonneg (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
  obtain ⟨p, hp⟩ :=
    (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ_anti φ hv0 hv1).mpr
      ⟨0, hsq_le, hanti_fix, hWall⟩
  refine Set.mem_iUnion.mpr ⟨l, ⟨p, ?_⟩⟩
  rw [hLift.basisB_map_eq l p, ← swarmModelMeridianB.agrees_boundary p, ← hp]
  exact hLift_eq.symm

/-- 1D IVT wall-hit on any continuous path in `{w 1 = 57/200, 3/4 ≤ ‖snd w‖ < 2}` across `swFinalObsWallFn = 0`. -/
theorem swFinal_obstruction_bDock_1D_IVT_wallHit
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB)
    {Φ_sub : Euc4 → M} {c_tot t_p lam : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u)))
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → Euc4} (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_slice : ∀ t ∈ Set.Icc a b,
      (γ t) 1 = 57 / 200 ∧ 3 / 4 ≤ ‖euc4SndCLM (γ t)‖ ∧ ‖euc4SndCLM (γ t)‖ < 2)
    (hγ_lift : ∀ t ∈ Set.Icc a b,
      let w := γ t
      let r_v := ‖euc4SndCLM w‖
      let v : Euc 2 := ((1 + c_tot * (r_v - 1)) / r_v) • tgReflX2D false (euc4SndCLM w)
      (S1.t k).torusMap j (torusThickMap torusAntiE0
          (rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0)) v) =
        (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
          (torusThickMap torusAntiE0
            (rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0)) v))
    (hSign : (0 ≤ swFinalObsWallFn c_tot (γ a) ∧ swFinalObsWallFn c_tot (γ b) ≤ 0) ∨
      (swFinalObsWallFn c_tot (γ a) ≤ 0 ∧ 0 ≤ swFinalObsWallFn c_tot (γ b))) :
    ∃ t ∈ Set.Icc a b, Φ_sub (γ t) ∈ v6StepDKbB Qv := by
  have hcomp_cont : ContinuousOn (fun t => swFinalObsWallFn c_tot (γ t)) (Set.Icc a b) :=
    (swFinalObsWallFn_continuousOn c_tot).comp hγ_cont fun t ht => by
      change 0 < ‖euc4SndCLM (γ t)‖; linarith [(hγ_slice t ht).2.1]
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Set.Icc a b, swFinalObsWallFn c_tot (γ t) = 0 := by
    rcases hSign with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · exact intermediate_value_Icc' hab hcomp_cont ⟨hb0, ha0⟩
    · exact intermediate_value_Icc hab hcomp_cont ⟨ha0, hb0⟩
  refine ⟨t, ht, ?_⟩
  set w : Euc4 := γ t
  obtain ⟨hw1, hr_lo, hr_hi⟩ := hγ_slice t ht
  have hr_pos : 0 < ‖euc4SndCLM w‖ := by linarith
  let u : Euc 2 := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
  have hu_n : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
  have hw_eq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], ‖euc4SndCLM w‖ • u) := by
    have hsm : ‖euc4SndCLM w‖ • u = euc4SndCLM w := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    rw [hsm]; ext i; fin_cases i <;> rfl
  have hEv := hΦ_eval (w 0) (w 1) ‖euc4SndCLM w‖ u hr_lo hu_n
  rw [← hw_eq, hw1, show swV3BGlue06ThetaAng (57 / 200) = 0 by norm_num [swV3BGlue06ThetaAng],
    rotAngle2D_zero] at hEv
  let v : Euc 2 := ((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) • tgReflX2D false (euc4SndCLM w)
  have hv_eq : (1 + c_tot * (‖euc4SndCLM w‖ - 1)) • tgReflX2D false u = v := by
    dsimp only [u, v]
    rw [map_smul, smul_smul, div_eq_mul_inv]
  rw [hv_eq] at hEv
  rw [hEv]
  let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
  have hvn : ‖v‖ = 1 + c_tot * (‖euc4SndCLM w‖ - 1) := by
    rw [← hv_eq, norm_smul, Real.norm_of_nonneg (by nlinarith), tgReflX2D_norm, hu_n, mul_one]
  have hv0_lt : |v 0| < 5 / 4 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hvn).trans_lt (by nlinarith)
  have hv1_lt : |v 1| < 5 / 4 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hvn).trans_lt (by nlinarith)
  have hv_wall : v 0 = -(stripDeriv (v 1))⁻¹ := by
    have hv0_eq : v 0 = -(((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 2) := by
      change ((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * (-(w 2)) = _; ring
    have hv1_eq : v 1 = ((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) * w 3 := rfl
    unfold swFinalObsWallFn at hzero
    rw [hv0_eq, hv1_eq]; linarith
  exact swFinal_obstruction_parTorus_antiE0_mem_v6StepDKbB S1 hKind k j l sgn hk φ_w
    hv0_lt hv1_lt hv_wall (hγ_lift t ht)

/-- R1-E main obstruction: explicit punctured-base point in `v6StepDKbB Qv` refuting `hZeroWall`. -/
theorem swFinal_obstruction_zeroWall_BPartner
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x : SwFinalGroupFPosIdx Sel, Fin (swFinalGroupF_g Sel x) → ℝ)
    (p : S2BPuncIdx Sel)
    {Φ_sub : Euc4 → M} {c_tot t_p lam : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir)))
    (hExt_c : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
      {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB},
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (φ : BoundaryS1) (v : Euc 2), ‖v‖ < 1 + c_tot →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (torusThickMap torusAntiE0 φ.1 v) =
        (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
          (torusThickMap torusAntiE0 φ.1 v))
    {a b : ℝ} (hab : a ≤ b)
    (u_path : ℝ → ClosedD2) (γ : ℝ → Euc4)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hu_open : ∀ t ∈ Set.Icc a b, ‖(u_path t).1‖ < 1)
    (hu_punc : ∀ t ∈ Set.Icc a b,
      ∀ j : Fin (swFinalGroupF_g Sel (swFinalGroupF_owner Sel (true, p))),
        δ (swFinalGroupF_owner Sel (true, p)) j ≤ ‖(u_path t).1 - u (swFinalGroupF_owner Sel (true, p)) j‖)
    (hu_lift : ∀ t ∈ Set.Icc a b,
      (C (swFinalGroupF_owner Sel (true, p))).disc.core (u_path t) = Φ_sub (γ t))
    (hγ_slice : ∀ t ∈ Set.Icc a b,
      (γ t) 1 = 57 / 200 ∧ 1 < ‖euc4SndCLM (γ t)‖ ∧ ‖euc4SndCLM (γ t)‖ < 2)
    (hBack : (γ a) 2 ≤ 0)
    (hFront : 0 < (γ b) 2 ∧ |(γ b) 3| ≤ 1 / 2) :
    let x := swFinalGroupF_owner Sel (true, p)
    ∃ u' : ClosedD2,
      ‖u'.1‖ < 1 ∧
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) ∧
      (C x).disc.core u' ∈ swFinalBasePunc C u δ x ∧
      (C x).disc.extMap (euc2ProdToEuc4 (u'.1, (0 : Euc 2))) ∈ v6StepDKbB Qv ∧
      ¬ (∀ (y : SwFinalGroupFPosIdx Sel) (w' : Euc 2), ‖w'‖ < 1 →
          (∀ j : Fin (swFinalGroupF_g Sel y), δ y j ≤ ‖w' - u y j‖) →
          ∀ v : ClosedD2, (C y).disc.extMap (euc2ProdToEuc4 (w', v.1)) ∉ v6StepDKbB Qv) := by
  intro x
  let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  cases hk : S1.kind t_idx.1 t_idx.2.1 with
  | localFill =>
    have hpar := t_idx.2.2
    simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
    have ha_pos : 0 < swFinalObsWallFn c_tot (γ a) :=
      swFinalObsWallFn_pos_of_z2_nonpos hc0 hc16 (by linarith [(hγ_slice a ⟨le_rfl, hab⟩).2.1]) hBack
    have hb_neg : swFinalObsWallFn c_tot (γ b) < 0 :=
      swFinalObsWallFn_neg_of_front_smallZ3 hc0 hc16 (hγ_slice b ⟨hab, le_rfl⟩).2.1 hFront.1 hFront.2
    obtain ⟨t, ht, hWall⟩ := swFinal_obstruction_bDock_1D_IVT_wallHit S1 hKind
      (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn hk' hc0 hc16 hΦ_eval hab
      hγ_cont (fun t ht => ⟨(hγ_slice t ht).1, by linarith [(hγ_slice t ht).2.1], (hγ_slice t ht).2.2⟩)
      (fun t ht => by
        let w := γ t
        let r_v := ‖euc4SndCLM w‖
        let v : Euc 2 := ((1 + c_tot * (r_v - 1)) / r_v) • tgReflX2D false (euc4SndCLM w)
        let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
        have hr_pos : 0 < r_v := by linarith [(hγ_slice t ht).2.1]
        have hvn : ‖v‖ = 1 + c_tot * (r_v - 1) := by
          dsimp only [v]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith [(hγ_slice t ht).2.1]) hr_pos.le),
            tgReflX2D_norm, div_mul_cancel₀ _ hr_pos.ne']
        exact hExt_c l sgn hk' φ_w v (by rw [hvn]; nlinarith [(hγ_slice t ht).2.2]))
      (Or.inl ⟨ha_pos.le, hb_neg.le⟩)
    let u' : ClosedD2 := u_path t
    let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hCore_eq : (C x).disc.extMap (euc2ProdToEuc4 (u'.1, v0.1)) = Φ_sub (γ t) := by
      change (C x).disc.extMap (handleToEuc4 (u', v0)) = _
      rw [(C x).disc.extMap_eq (u', v0)]
      exact hu_lift t ht
    refine ⟨u', hu_open t ht, hu_punc t ht,
      ⟨(u', v0), hu_punc t ht, rfl⟩,
      by rw [show (0 : Euc 2) = v0.1 from rfl, hCore_eq]; exact hWall,
      fun hZero => hZero x u'.1 (hu_open t ht) (hu_punc t ht) v0 (by rw [hCore_eq]; exact hWall)⟩

/-- Unconditional non-vacuity witness on any B-partner dock `(c_tot, Φ_sub)` (zero `C` or `c_tot ≤ ε_ext` hypotheses). -/
theorem swFinal_obstruction_zeroWall_BPartner_uncond_dockSheet
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (p : S2BPuncIdx Sel)
    {Φ_sub : Euc4 → M} {c_tot t_p lam : ℝ} (hc0 : 0 < c_tot) (hc16 : c_tot ≤ 1 / 16)
    (hΦ_mod : ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ''
        modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_dir : Euc 2), 3 / 4 ≤ r_v → ‖u_dir‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_dir)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_dir))) :
    ∃ (r_v : ℝ) (t : ℝ), 1 < r_v ∧ r_v < 2 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      let w : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 57 / 200, -(r_v * Real.cos (Real.pi * t)), r_v * Real.sin (Real.pi * t)]
      w ∈ swFinalGroupA4Usub ∧
      Φ_sub w ∉ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ''
        modelPuncturedTorus4D ∧
      Φ_sub w ∈ v6StepDKbB Qv := by
  let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  cases hk : S1.kind t_idx.1 t_idx.2.1 with
  | localFill =>
    have hpar := t_idx.2.2
    simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
    have hk_ext := hExt (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2
    rw [hk'] at hk_ext
    obtain ⟨ε_ext, hε0, hExt_eq⟩ := hk_ext
    let r_v : ℝ := 1 + min (ε_ext / 2) (1 / 8)
    have hr_gt1 : 1 < r_v := by dsimp only [r_v]; linarith [lt_min (half_pos hε0) (by norm_num : (0 : ℝ) < 1 / 8)]
    have hr_le : r_v ≤ 9 / 8 := by dsimp only [r_v]; linarith [min_le_right (ε_ext / 2) (1 / 8)]
    have hr_lt2 : r_v < 2 := by linarith
    let γ : ℝ → Euc4 := fun t =>
      WithLp.toLp 2 ![(0 : ℝ), 57 / 200, -(r_v * Real.cos (Real.pi * t)), r_v * Real.sin (Real.pi * t)]
    have hγ_norm (t : ℝ) : ‖euc4SndCLM (γ t)‖ = r_v := by
      have hsq := swFinalObs_snd_sq (γ t)
      have h2 : (γ t) 2 = -(r_v * Real.cos (Real.pi * t)) := rfl
      have h3 : (γ t) 3 = r_v * Real.sin (Real.pi * t) := rfl
      rw [h2, h3] at hsq
      have hcs : (-(r_v * Real.cos (Real.pi * t))) ^ 2 + (r_v * Real.sin (Real.pi * t)) ^ 2 = r_v ^ 2 := by
        calc (-(r_v * Real.cos (Real.pi * t))) ^ 2 + (r_v * Real.sin (Real.pi * t)) ^ 2
            = r_v ^ 2 * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
          _ = r_v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hcs] at hsq
      nlinarith [norm_nonneg (euc4SndCLM (γ t))]
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)).continuousOn
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).neg
      · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hγ0_pos : 0 < swFinalObsWallFn c_tot (γ 0) :=
      swFinalObsWallFn_pos_of_z2_nonpos hc0 hc16 (by rw [hγ_norm]; linarith)
        (by change -(r_v * Real.cos (Real.pi * 0)) ≤ 0; rw [mul_zero, Real.cos_zero, mul_one]; linarith)
    have hγ1_neg : swFinalObsWallFn c_tot (γ 1) < 0 :=
      swFinalObsWallFn_neg_of_front_smallZ3 hc0 hc16 (by rw [hγ_norm]; exact hr_gt1)
        (by change 0 < -(r_v * Real.cos (Real.pi * 1)); rw [mul_one, Real.cos_pi]; linarith)
        (by change |r_v * Real.sin (Real.pi * 1)| ≤ 1 / 2; rw [mul_one, Real.sin_pi, mul_zero, abs_zero]; norm_num)
    obtain ⟨t, ht, hWall⟩ := swFinal_obstruction_bDock_1D_IVT_wallHit S1 hKind
      (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn hk' hc0 hc16 hΦ_eval
      (by norm_num : (0 : ℝ) ≤ 1) hγ_cont
      (fun s _ => ⟨rfl, by rw [hγ_norm]; linarith, by rw [hγ_norm]; exact hr_lt2⟩)
      (fun s _ => by
        let w := γ s
        let v : Euc 2 := ((1 + c_tot * (‖euc4SndCLM w‖ - 1)) / ‖euc4SndCLM w‖) • tgReflX2D false (euc4SndCLM w)
        let θ_a : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
        let φ_w : BoundaryS1 := ⟨rotAngle2D (lam * w 0) (rotAngle2D t_p torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
        have hvn : ‖v‖ = 1 + c_tot * (r_v - 1) := by
          dsimp only [v]; rw [hγ_norm s, norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith) (by linarith)),
            tgReflX2D_norm, hγ_norm s, div_mul_cancel₀ _ (by linarith)]
        have hv_ext : ‖v‖ < 1 + ε_ext := by
          rw [hvn]
          have h1 : r_v - 1 ≤ ε_ext / 2 := by dsimp only [r_v]; linarith [min_le_left (ε_ext / 2) (1 / 8)]
          nlinarith
        have hQ : (7 / 16 : ℝ) ^ 2 < ‖(θ_a : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ_w : Euc 2) - torusBaseE0‖ ^ 2 := by
          have h4 : ‖(θ_a : Euc 2) - torusBaseE0‖ ^ 2 = 4 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            change |(-1 : ℝ) - 1| ^ 2 + |(0 : ℝ) - 0| ^ 2 = 4; norm_num
          nlinarith [sq_nonneg ‖(φ_w : Euc 2) - torusBaseE0‖]
        exact (hExt_eq θ_a φ_w v hQ hv_ext).2)
      (Or.inl ⟨hγ0_pos.le, hγ1_neg.le⟩)
    have hwU : γ t ∈ swFinalGroupA4Usub :=
      ⟨by change |(0 : ℝ)| < 3 / 16; norm_num, by change |(57 / 200 : ℝ)| < 11 / 16; norm_num,
        by rw [hγ_norm t]; exact hr_lt2⟩
    refine ⟨r_v, t, hr_gt1, hr_lt2, ht, hwU, ?_, hWall⟩
    rw [hΦ_mod (γ t) hwU, hγ_norm t]; linarith

/-- Hypothesis-free dock-level exterior wall-hit witness on any `SwMultiGlue_06A` B-partner dock. -/
theorem swFinal_obstruction_parB_dock_exists_exterior_wallHit
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (p : S2BPuncIdx Sel) :
    ∃ (c_tot : ℝ) (Φ_sub : Euc4 → M) (w : Euc4),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧ w ∈ swFinalGroupA4Usub ∧ w 1 = 57 / 200 ∧
      1 < ‖euc4SndCLM w‖ ∧
      Φ_sub w ∉ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ''
        modelPuncturedTorus4D ∧
      Φ_sub w ∈ v6StepDKbB Qv := by
  let t_idx := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  cases hk : S1.kind t_idx.1 t_idx.2.1 with
  | localFill =>
    have hpar := t_idx.2.2
    simp only [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hk' : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 =
        .parallelTorus l sgn α ρ hα hρ0 hρ hA hB := hk
    obtain ⟨c_tot, Φ_sub, _, hc0, hc16, _, _, _, _, hΦ_mod, _, hΦ_eval, _⟩ :=
      swMultiGlue06A_parB_regularDock_entryNhds_and_seam Qv hLift hCorner_pw S1 hKind hExt
        (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 l sgn hk'
        (t_p := -1) (lam := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
        isOpen_univ (Set.subset_univ _)
    obtain ⟨r_v, t, hr1, _, _, hwU, hNotT, hWall⟩ :=
      swFinal_obstruction_zeroWall_BPartner_uncond_dockSheet hKind hExt p hc0 hc16 hΦ_mod hΦ_eval
    let w : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 57 / 200, -(r_v * Real.cos (Real.pi * t)), r_v * Real.sin (Real.pi * t)]
    have hwn : ‖euc4SndCLM w‖ = r_v := by
      have hsq := swFinalObs_snd_sq w
      have h2 : w 2 = -(r_v * Real.cos (Real.pi * t)) := rfl
      have h3 : w 3 = r_v * Real.sin (Real.pi * t) := rfl
      rw [h2, h3] at hsq
      have hcs : (-(r_v * Real.cos (Real.pi * t))) ^ 2 + (r_v * Real.sin (Real.pi * t)) ^ 2 = r_v ^ 2 := by
        calc (-(r_v * Real.cos (Real.pi * t))) ^ 2 + (r_v * Real.sin (Real.pi * t)) ^ 2
            = r_v ^ 2 * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) := by ring
          _ = r_v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hcs] at hsq; nlinarith [norm_nonneg (euc4SndCLM w)]
    exact ⟨c_tot, Φ_sub, w, hc0, hc16, hwU, rfl, hwn.symm ▸ hr1, hNotT, hWall⟩

end BPartnerWallObstruction

#print axioms Poincare4DModern.Core.swFinal_obstruction_parTorus_antiE0_mem_v6StepDKbB
#print axioms Poincare4DModern.Core.swFinal_obstruction_bDock_1D_IVT_wallHit
#print axioms Poincare4DModern.Core.swFinal_obstruction_zeroWall_BPartner
#print axioms Poincare4DModern.Core.swFinal_obstruction_zeroWall_BPartner_uncond_dockSheet
#print axioms Poincare4DModern.Core.swFinal_obstruction_parB_dock_exists_exterior_wallHit

end Poincare4DModern.Core
