/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_01_AandBPartnerFlankRimUnifier4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_03_FramedTwoBankDonorClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A1_DisjointBallsAndBands4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04B1_TorusExteriorAngleSlide4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02C1_ParTorusClearAndFlow4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `P₁` Simultaneous Two-Flank Exterior Shell Bridges (`SwP1Wire_02`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_02_SimultaneousTwoFlankShellBridges4D`)

Compact (`≤ 20 KB`), zero-overlap global exterior-shell bridge strictly on compiled `.olean`s
(`SwP1Wire_01`, `SwPosGenus_03`, `SwMultiGlue_01A1`, `Sub24Prot_04A/04B1/04C`, `S31C_02C1`):
1. **`swP1Wire02_goodTheta_of_mem_Icc`** & **`swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom`**:
   Proves `rotAngle2D t torusBaseE0 ∉ s31cParTorusBadThetaCl` for all `t ∈ [-π + 3/8, 7/16]` and
   upgrades `Sub24Prot_04B1.sub24Prot_04B1_stage1_torus_exterior_room` via `s31c_stage1_parTorus_hit_bB_necessity`
   to clear full-width `v6StepDKbB Qv`, all Stage-1 thickenings, `stage3WhitneyObstacle`, `M_A1/M_B1`,
   and any closed obstacle `Z_ext`.
2. **`swP1Wire02_straightSlide_euc4`** & **`swP1Wire02_exitRim_to_targetAngle_euc4`**:
   Explicit-left-inverse straight vertical-to-vertical slide in `Euc4` + reversed `SwP1Wire_01`
   quarter-bend (`Sub24Prot_04A.sub24Prot_04A_reverse_annulus`) joined along a 4-segment
   puncture-free and `v6StepDKbB`-free polygonal path inside `[R_v - 2 * δ_r, R_v + 2 * δ_r]`
   for BOTH `isB = false/true`, carrying a free orientation bit `sgn : Bool` to ANY `04D` seam angle.
3. **`swP1Wire02_simultaneous_twoFlank_shellBridges_with_posGenus03`**:
   Across ALL `(b, p) : Bool × S2BPuncIdx Sel` and BOTH `isB = false/true` (cross-hits and
   self-hits!), simultaneously pairs `SwPosGenus_03` two-bank donors/top-caps/exterior tubes `A_ext`
   with `SwMultiGlue_01A1` disjoint radial bands and lifted shell bridges `B_shell : J → Cdx25B2RegularAnnulus M`,
   proving global pairwise disjointness, `LocallyFinite`, full-width `v6StepDKbB Qv` clearance,
   Stage-1 clearance, `A_ext` clearance, and all `D_thin`/`TopFull` clearances!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: `v6StepDKbB`-Free Good-Theta Interval & Torus Exterior Room -/

section GoodThetaAndRoom

/-- Every `t ∈ [-π + 3/8, 7/16]` lies strictly outside `s31cParTorusBadThetaCl`, hence clears
full-width `v6StepDKbB Qv` on every Stage-1 `.parallelTorus` exterior collar! -/
theorem swP1Wire02_goodTheta_of_mem_Icc {t : ℝ}
    (ht_lo : -Real.pi + 3 / 8 ≤ t) (ht_hi : t ≤ 7 / 16) :
    (⟨rotAngle2D t torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl := by
  have hpi := Real.pi_gt_three
  by_cases ht0 : 0 ≤ t
  · refine s31c_near_e0_not_mem_badThetaCl ?_
    have hsq : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (t / 2)
        have h2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1; linarith
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have h1 := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h1
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [hc, hs]; nlinarith only [hsc]
    have hab : |Real.sin (t / 2)| ≤ t / 2 :=
      Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg (by linarith)])
    have hle : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
      rw [hsq, ← sq_abs (Real.sin (t / 2))]
      nlinarith only [hab, ht0, ht_hi, abs_nonneg (Real.sin (t / 2))]
    nlinarith only [hle, norm_nonneg (rotAngle2D t torusBaseE0 - torusBaseE0)]
  · push Not at ht0
    have hpinch : ∃ s₀ : ℝ, -Real.pi + 3 / 8 ≤ s₀ ∧ s₀ ≤ 0 ∧
        swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) = rotAngle2D s₀ torusBaseE0 := by
      by_cases hq : t ≤ -(Real.pi / 2)
      · have hcos : (rotAngle2D t torusBaseE0) 0 ≤ 0 := by
          simp only [rotAngle2D_torusBaseE0, Matrix.cons_val_zero]
          have h1 : Real.cos (-t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          rwa [Real.cos_neg] at h1
        exact ⟨t, ht_lo, ht0.le, swarmPinchAtE0Disk2D_eq_id_of_nonpos hcos⟩
      · push Not at hq
        have hpol := swarmPinchAtE0Disk2D_polar zero_lt_one t
        dsimp only at hpol
        rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at hpol
        have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨hq, by linarith⟩
        by_cases h34 : -(3 / 4 : ℝ) ≤ t
        · have hmono := (circlePinchAngle_strictMono (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)).monotone
          have h0 : circlePinchAngle (1 / 64) 0 = 0 := by
            rw [circlePinchAngle_eq_mul (by norm_num)]; norm_num
          have hhi : circlePinchAngle (1 / 64) t ≤ 0 := (hmono ht0.le).trans_eq h0
          have hlo_p : -(3 / 4 : ℝ) ≤ circlePinchAngle (1 / 64) t := by
            have h1 := hmono h34
            rwa [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |-(3 / 4 : ℝ)|)] at h1
          have hsin_lt : |Real.sin t| < 7 / 8 :=
            Real.abs_sin_le_abs.trans_lt (by rw [abs_of_neg ht0]; linarith)
          have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
              |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
            rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
            exact ⟨by linarith, hsin_lt⟩
          refine ⟨circlePinchAngle (1 / 64) t, by linarith, hhi, ?_⟩
          rw [hpol, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
          unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
          rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
          have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := rfl
          rw [h1, neg_neg, Real.arcsin_sin hq.le (by linarith)]
          ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
        · push Not at h34
          refine ⟨t, ht_lo, ht0.le, ?_⟩
          rw [hpol, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
          unfold circlePinchMap
          split_ifs with hcond
          · dsimp only
            rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
            have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := rfl
            rw [h1, neg_neg, Real.arcsin_sin hq.le (by linarith),
              circlePinchAngle_eq_self (by rw [abs_of_neg ht0]; linarith)]
            ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
          · ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]
    obtain ⟨s₀, hs₀_lo, hs₀_hi, hpinch_eq⟩ := hpinch
    set γ : ℝ := (swarmStepAngleC 1)^[swarmStepCount] s₀
    have hmap : swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) = rotAngle2D γ torusBaseE0 := by
      change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv
        (swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0)) = _
      rw [hpinch_eq, SmoothEucDiffeo.iterate_apply, r2b_swarmStepDisk2D_iter_sphere]
    have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
      unfold swarmStepT
      have hpos : (0 : ℝ) < swarmStepCount := Nat.cast_pos.mpr swarmStepCount_pos
      field_simp [hpos.ne']
    have hγb := r2b_swarmStepAngleC_iter_bounds swarmStepCount s₀
    rw [hNT] at hγb
    have hγ_lo : -Real.pi + 3 / 8 ≤ γ := hs₀_lo.trans hγb.1
    have hγ_hi : γ < Real.pi - 2 / 5 := by linarith [hγb.2, hs₀_hi, swarmParBeta_bounds.2]
    rintro ⟨hu0, hu1⟩
    change (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0)) 0 ≤ 0 at hu0
    change |(swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0)) 1| ≤ Real.sin (1 / 4) at hu1
    rw [hmap] at hu0 hu1
    simp only [rotAngle2D_torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] at hu0 hu1
    by_cases hpos : Real.pi / 2 ≤ γ
    · have hgt : Real.sin (1 / 4) < Real.sin γ := by
        rw [← Real.sin_pi_sub γ]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hsn : 0 < Real.sin γ :=
        lt_trans (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)) hgt
      rw [abs_of_pos hsn] at hu1; linarith
    · push Not at hpos
      by_cases hneg : γ ≤ -(Real.pi / 2)
      · have hgt : Real.sin (1 / 4) < -Real.sin γ := by
          have h1 : -Real.sin γ = Real.sin (γ + Real.pi) := by rw [Real.sin_add_pi]
          rw [h1]
          exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hsn : Real.sin γ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 4) (by linarith)
          linarith
        rw [abs_of_neg hsn] at hu1; linarith
      · push Not at hneg
        have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨hneg, hpos⟩
        linarith

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **`v6StepDKbB`-Clear Stage-1 `.parallelTorus` Exterior Room (`swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom`)**:
Combines `Sub24Prot_04B1.sub24Prot_04B1_stage1_torus_exterior_room` with
`S31C_02C1.s31c_stage1_parTorus_hit_bB_necessity` to clear `⋃ m, S1.T m`, `stage3WhitneyObstacle`,
`M_A1/M_B1`, full-width `v6StepDKbB Qv`, and any closed obstacle `Z_ext` simultaneously! -/
theorem swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (K_ang : Set (Euc 2)) (hKang_cpt : IsCompact K_ang)
    (hKang_sq : ∀ a ∈ K_ang, |a 0| < Real.pi ∧ |a 1| < Real.pi)
    (hKang_out : ∀ a ∈ K_ang,
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2)
    (hKang_good : ∀ a ∈ K_ang,
      (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
        s31cParTorusBadThetaCl)
    (Z_ext : Set M) (hZext_cl : IsClosed Z_ext)
    (hZext_patch : Disjoint (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
      (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1))) Z_ext) :
    let Φ_T := (S1.t k).torusMap j ∘ sub24Prot_torAngleChart
    ∃ (V_tor : Set Euc4) (ε_tor : ℝ),
      IsOpen V_tor ∧ V_tor ⊆ sub24Prot_torAngleOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_T V_tor ∧
      (∀ w ∈ V_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_T w) ∘ Φ_T) w)) ∧
      Set.InjOn Φ_T V_tor ∧
      0 < ε_tor ∧ ε_tor < 1 / 8 ∧
      (∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_tor → euc2ProdToEuc4 (a, v) ∈ V_tor) ∧
      Disjoint (Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})))
        ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
          v6StepDKbB Qv ∪ Z_ext) := by
  intro Φ_T
  obtain ⟨V_tor, ε_room, hV_open, hV_sub, hV_cd, hV_bij, hV_inj, hεr0, hεr8, hIn_V, hDisj_room⟩ :=
    sub24Prot_04B1_stage1_torus_exterior_room (sep := sep) k j K_ang hKang_cpt hKang_sq hKang_out
      Z_ext hZext_cl hZext_patch
  have hεbB_ex : ∃ ε_bB : ℝ, 0 < ε_bB ∧
      Disjoint (Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_bB})))
        (v6StepDKbB Qv) := by
    cases hk : S1.kind k j with
    | localFill _ _ _ _ _ _ _ _ => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      obtain ⟨ε₀, hε₀0, _, hNec⟩ := s31c_stage1_parTorus_hit_bB_necessity Qv hLift
        hFull.cornerChart_imgBall_pairwise_disjoint S1 hClear.1.1.2.2.1 hClear.1.2.1
        k j m sgn α ρ hα hρ0 hρ hA hB hk
      refine ⟨2 * ε₀, by linarith, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, _, hv2⟩, rfl⟩, rfl⟩ hmem
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hbad := ((hNec ε₀ hε₀0 le_rfl).2.2 θ φ v (hKang_out a ha).le hv2 (by
        simpa [Φ_T, sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ] using hmem)).1
      exact hKang_good a ha hbad
  obtain ⟨ε_bB, hεbB0, hDisj_bB⟩ := hεbB_ex
  let ε_tor : ℝ := min ε_room ε_bB
  have hε0 : 0 < ε_tor := lt_min hεr0 hεbB0
  have hε8 : ε_tor < 1 / 8 := (min_le_left _ _).trans_lt hεr8
  refine ⟨V_tor, ε_tor, hV_open, hV_sub, hV_cd, hV_bij, hV_inj, hε0, hε8,
    fun a ha v hv => hIn_V a ha v (hv.trans (by linarith [min_le_left ε_room ε_bB])), ?_⟩
  have hSub_r : Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})) ⊆
      Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_room})) :=
    image_mono (image_mono (prod_mono Subset.rfl fun _ hv => ⟨hv.1, hv.2.trans (by linarith [min_le_left ε_room ε_bB])⟩))
  have hSub_b : Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})) ⊆
      Φ_T '' (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_bB})) :=
    image_mono (image_mono (prod_mono Subset.rfl fun _ hv => ⟨hv.1, hv.2.trans (by linarith [min_le_right ε_room ε_bB])⟩))
  rw [Set.disjoint_left]
  rintro y hy ((((hS1 | hW) | hM1) | hbB) | hZ)
  · exact Set.disjoint_left.mp hDisj_room (hSub_r hy) (Or.inl (Or.inl (Or.inl hS1)))
  · exact Set.disjoint_left.mp hDisj_room (hSub_r hy) (Or.inl (Or.inl (Or.inr hW)))
  · exact Set.disjoint_left.mp hDisj_room (hSub_r hy) (Or.inl (Or.inr hM1))
  · exact Set.disjoint_left.mp hDisj_bB (hSub_b hy) hbB
  · exact Set.disjoint_left.mp hDisj_room (hSub_r hy) (Or.inr hZ)

end GoodThetaAndRoom

/-! ## Section 2: Straight-Segment Vertical Slide & Reversed `#235` Exit-Rim Bridge in `Euc4` -/

section StraightSlideAndExitBridge

/-- Explicit-left-inverse straight vertical-to-vertical slide in `Euc4` carrying any linear
frame `L` from `(a₁, R₁)` to `(a₂, R₂)` (`0 < R₁ < R₂`), strictly increasing in `‖v‖`. -/
theorem swP1Wire02_straightSlide_euc4
    (a₁ a₂ : Euc 2) (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a₁ + L q.1.2.1, R₁ • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (a₂ + L q.1.2.1, R₂ • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        (∃ t ∈ Icc (0 : ℝ) 1, ‖(euc4ToEuc2Prod (A.F z)).1 - ((1 - t) • a₁ + t • a₂)‖ ≤ ‖L‖) ∧
        R₁ ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R₂ ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R₂)) := by
  let eL : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let δ_u : ℝ := min (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R₁ + (R₂ - R₁) * (2 * (s - 1))
  let cFn : ℝ → Euc 2 := fun s =>
    (1 - Real.smoothTransition (2 * (s - 1))) • a₁ + Real.smoothTransition (2 * (s - 1)) • a₂
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    euc2ProdToEuc4 (cFn ‖u‖ + L (euc4ToEuc2Prod z).2, (rFn ‖u‖ * ‖u‖⁻¹) • u)
  let sInv : ℝ → ℝ := fun ρ => 1 + (ρ - R₁) / (2 * (R₂ - R₁))
  let G : Euc4 → Euc4 := fun w =>
    let v := (euc4ToEuc2Prod w).2
    let s := sInv ‖v‖
    euc2ProdToEuc4 ((s * ‖v‖⁻¹) • v, eL.symm ((euc4ToEuc2Prod w).1 - cFn s))
  have hr_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have h1 : δ_u ≤ R₁ / (4 * (R₂ - R₁)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R₂ - R₁))).mp h1
    dsimp only [rFn]; nlinarith only [hz.1, h2, hR₁, hR₁₂]
  have hLeft : ∀ z ∈ U, G (F z) = z := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hrp := hr_pos z hz
    have hvn : ‖(rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
        rFn ‖(euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hs_eq : sInv (rFn ‖(euc4ToEuc2Prod z).1‖) = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [sInv, rFn]; have hne : (2 * (R₂ - R₁)) ≠ 0 := by linarith
      field_simp [hne]; ring
    dsimp only [G, F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvn, hs_eq, smul_smul, add_sub_cancel_left]
    have hc : ‖(euc4ToEuc2Prod z).1‖ * (rFn ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
        (rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
      field_simp [hrp.ne', hu0.ne']
    rw [hc, one_smul]
    have hLsym : eL.symm (L (euc4ToEuc2Prod z).2) = (euc4ToEuc2Prod z).2 := eL.symm_apply_apply _
    rw [hLsym]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hcFn_cd : ContDiff ℝ ∞ cFn :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).smul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul contDiff_const)
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hu0.ne')
    have ha := (hcFn_cd.contDiffAt.comp z hnorm).add (L.comp euc4SndCLM).contDiff.contDiffAt
    have hv := ((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (ha.prodMk hv)).contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hrp := hr_pos z hz
    have hvn : ‖euc4SndCLM (F z)‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      change ‖(euc4ToEuc2Prod (F z)).2‖ = _
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hG_at : DifferentiableAt ℝ G (F z) := by
      have hvne : euc4SndCLM (F z) ≠ 0 := norm_ne_zero_iff.mp (by rw [hvn]; exact hrp.ne')
      have hnv : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) (F z) :=
        euc4SndCLM.contDiff.contDiffAt.norm ℝ hvne
      have hs_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => sInv ‖euc4SndCLM w‖) (F z) :=
        (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt.comp _ hnv
      have h1 := (hs_cd.mul (hnv.inv (by rw [hvn]; exact hrp.ne'))).smul euc4SndCLM.contDiff.contDiffAt
      have h2 := eL.symm.toContinuousLinearMap.contDiff.contDiffAt.comp _
        (euc4FstCLM.contDiff.contDiffAt.sub (hcFn_cd.contDiffAt.comp _ hs_cd))
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (h1.prodMk h2)).differentiableAt (by simp)
    have hF_at : DifferentiableAt ℝ F z := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hev : G ∘ F =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hU_open.mem_nhds hz) hLeft
    have hcomp : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hG_at hF_at, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A : Cdx25B2RegularAnnulus Euc4 := {
    U := U
    F := F
    hU := hU_open
    hSub := hSub
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by rw [← hLeft z₁ (hSub hz₁), ← hLeft z₂ (hSub hz₂), hEq]
  }
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [F, cFn, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    simp [Real.smoothTransition.zero_of_nonpos]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F, cFn, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [h32]
    rw [show 2 * ((3 / 2 : ℝ) - 1) = 1 by ring, Real.smoothTransition.one_of_one_le le_rfl,
      smul_smul, show (R₁ + (R₂ - R₁) * 1) * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R₂ by ring]
    norm_num
  · intro z hz
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hrp := hr_pos z (hSub hz)
    have hvn : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    refine ⟨⟨Real.smoothTransition (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩,
      by rw [hvn]; dsimp only [rFn]; nlinarith only [hz.1, hR₁₂],
      by rw [hvn]; dsimp only [rFn]; nlinarith only [hz.2.1, hR₁₂],
      fun hzo => by rw [hvn]; dsimp only [rFn]; nlinarith only [hzo.2.1, hR₁₂]⟩
    change ‖(euc4ToEuc2Prod (F z)).1 - cFn ‖(euc4ToEuc2Prod z).1‖‖ ≤ ‖L‖
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) hz.2.2)

/-- Linear 2D frame arriving at the vertical face of the reversed `SwP1Wire_01` quarter-bend. -/
def swP1Wire02TurnFrame (isB sgn : Bool) (q₁ δ_in : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  let s_dir : ℝ := if sgn then 1 else -1
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      if isB then
        if i = 0 then (s_dir * δ_in) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
      else
        if i = 0 then q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else (s_dir * δ_in) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))

private lemma swP1Wire02TurnFrame_apply (isB sgn : Bool) (q₁ δ_in : ℝ) (n : Euc 2) :
    swP1Wire02TurnFrame isB sgn q₁ δ_in n =
      if isB then WithLp.toLp 2 ![(if sgn then (1 : ℝ) else -1) * δ_in * n 1, q₁ * n 0]
      else WithLp.toLp 2 ![q₁ * n 0, (if sgn then (1 : ℝ) else -1) * δ_in * n 1] := by
  cases isB <;> cases sgn <;> (ext i; fin_cases i <;> simp [swP1Wire02TurnFrame])

private lemma swP1Wire02TurnFrame_bij (isB sgn : Bool) {q₁ δ_in : ℝ} (hq : q₁ ≠ 0) (hδ : δ_in ≠ 0) :
    Function.Bijective (swP1Wire02TurnFrame isB sgn q₁ δ_in) := by
  have hs : (if sgn then (1 : ℝ) else -1) ≠ 0 := by cases sgn <;> norm_num
  have hinj : Function.Injective (swP1Wire02TurnFrame isB sgn q₁ δ_in) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    rw [swP1Wire02TurnFrame_apply] at hv
    have h0 := congrArg (fun x : Euc 2 => x 0) hv
    have h1 := congrArg (fun x : Euc 2 => x 1) hv
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hq
      · exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hs hδ)
    · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_left hq
      · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs hδ)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swP1Wire02TurnFrame_opNorm_le (isB sgn : Bool) {q₁ δ_in : ℝ}
    (hq : 0 ≤ q₁) (hδ : 0 ≤ δ_in) :
    ‖swP1Wire02TurnFrame isB sgn q₁ δ_in‖ ≤ max q₁ δ_in := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans hq (le_max_left _ _)) fun v => ?_
  have hsq : ‖swP1Wire02TurnFrame isB sgn q₁ δ_in v‖ ^ 2 ≤ (max q₁ δ_in) ^ 2 * ‖v‖ ^ 2 := by
    rw [swP1Wire02TurnFrame_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hqle : q₁ ^ 2 ≤ max q₁ δ_in ^ 2 := by nlinarith only [le_max_left q₁ δ_in, hq]
    have hδle : δ_in ^ 2 ≤ max q₁ δ_in ^ 2 := by nlinarith only [le_max_right q₁ δ_in, hδ]
    have hq0 := mul_le_mul_of_nonneg_right hqle (sq_nonneg (v 0))
    have hδ1 := mul_le_mul_of_nonneg_right hδle (sq_nonneg (v 1))
    cases isB <;> cases sgn <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, mul_pow, neg_mul, one_mul, neg_sq] <;>
      nlinarith only [hq0, hδ1]
  have hnn : 0 ≤ max q₁ δ_in * ‖v‖ := mul_nonneg (le_trans hq (le_max_left _ _)) (norm_nonneg v)
  nlinarith only [hsq, hnn, norm_nonneg (swP1Wire02TurnFrame isB sgn q₁ δ_in v)]

private lemma swP1Wire02_join_vertical_pair
    (A B : Cdx25B2RegularAnnulus Euc4) {R_lo R_mid R_hi : ℝ} {K_box : Set (Euc 2)}
    (hK_open : IsOpen K_box)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = B.F (handleToEuc4 q.1))
    (hA_bd : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A.F z)).1 ∈ K_box ∧
      R_lo ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_mid ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_mid))
    (hB_bd : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (B.F z)).1 ∈ K_box ∧
      R_mid ≤ ‖(euc4ToEuc2Prod (B.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (B.F z)).2‖ ≤ R_hi ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (B.F z)).2‖ < R_hi))
    (hRlo : R_lo < R_mid) (hRhi : R_mid < R_hi) :
    ∃ C : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        B.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      (∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (C.F z)).1 ∈ K_box ∧
        R_lo ≤ ‖(euc4ToEuc2Prod (C.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ R_hi ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (C.F z)).2‖ < R_hi)) := by
  let V : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ K_box ∧ R_lo < ‖(euc4ToEuc2Prod w).2‖ ∧
      ‖(euc4ToEuc2Prod w).2‖ < R_hi}
  have hV_open : IsOpen V :=
    (hK_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hDisj : Disjoint (A.F '' cdx25B_openAnnulus) (B.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hA_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2 hz₁
    have h2 := (hB_bd z₂ hz₂).2.1
    rw [← hEq] at h1; linarith
  have hRoom : ∀ q : attachingRegion, B.F (handleToEuc4 q.1) ∈ V := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus :=
      ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2],
       by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
    have hB := hB_bd _ hm
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hm32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32]; norm_num,
       by rw [euc4ToEuc2Prod_euc2ProdToEuc4, h32],
       by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
    have hA := hA_bd _ hm32
    rw [hSeam q] at hA
    exact ⟨hB.1, hRlo.trans_le hB.2.1, hA.2.2.1.trans_lt hRhi⟩
  obtain ⟨C, hIn, hOut, hSub, hSubO⟩ := cdx25B2_join_annuli A B hV_open hSeam hDisj hRoom
  refine ⟨C, hIn, hOut, fun z hz => ?_⟩
  have hAll : (euc4ToEuc2Prod (C.F z)).1 ∈ K_box ∧
      R_lo ≤ ‖(euc4ToEuc2Prod (C.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ R_hi := by
    rcases hSub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · have h := hA_bd z₁ hz₁; rw [hEq] at h; exact ⟨h.1, h.2.1, h.2.2.1.trans hRhi.le⟩
    · exact ⟨hV.1, hV.2.1.le, hV.2.2.le⟩
    · have h := hB_bd z₂ hz₂; rw [hEq] at h; exact ⟨h.1, hRlo.le.trans h.2.1, h.2.2.1⟩
  refine ⟨hAll.1, hAll.2.1, hAll.2.2, fun hzo => ?_⟩
  rcases hSubO ⟨z, hzo, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
  · have h := hA_bd z₁ hz₁; rw [hEq] at h; exact h.2.2.1.trans_lt hRhi
  · exact hV.2.2
  · have h := hB_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩; rw [hEq] at h; exact h.2.2.2 hz₂

/-- **Polygonal `v6StepDKbB`-Free & Puncture-Free Angle Slide (`swP1Wire02_polygonal_angleSlide_euc4`)**:
Connects ANY starting angle `a_start ∈ (-π, π)²` (with `a_start 0 ∈ [-π + 3/8, 7/16]` and
`1/2 ≤ |a_start 0| ∨ 1/2 ≤ |a_start 1|`) to ANY `04D` seam-collar target angle `a_tgt`
(`|a_tgt 0| ≤ 7/16`, `|a_tgt 1| < 3/4`, `1/16 < Q(a_tgt)`) via a 4-segment straight vertical slide
inside `R₁ ≤ ‖v‖ ≤ R₂`, with every angle inside a compact `K_path ⊆ (-π, π)²` avoiding BOTH
the Stage-1 puncture (`1/16 < Q`) AND `s31cParTorusBadThetaCl`! -/
theorem swP1Wire02_polygonal_angleSlide_euc4
    (a_start a_tgt : Euc 2)
    (hs0_lo : -Real.pi + 3 / 8 ≤ a_start 0) (hs0_hi : a_start 0 ≤ 7 / 16)
    (hs1 : |a_start 1| < Real.pi)
    (hs_out : (1 / 2 : ℝ) ≤ |a_start 0| ∨ (1 / 2 : ℝ) ≤ |a_start 1|)
    (ht0 : |a_tgt 0| ≤ 7 / 16) (ht1 : |a_tgt 1| < 3 / 4)
    (ht_out : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2) :
    ∃ (K_path : Set (Euc 2)) (r_buf : ℝ),
      IsCompact K_path ∧ 0 < r_buf ∧
      (∀ a ∈ K_path, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl) ∧
      ∀ (L : Euc 2 →L[ℝ] Euc 2), Function.Bijective L → ‖L‖ < r_buf →
        ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
          ∃ A : Cdx25B2RegularAnnulus Euc4,
            (∀ q : attachingRegion,
              A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a_start + L q.1.2.1, R₁ • q.1.1.1)) ∧
            (∀ q : attachingRegion,
              A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                euc2ProdToEuc4 (a_tgt + L q.1.2.1, R₂ • q.1.1.1)) ∧
            (∀ z ∈ cdx25B_annulus,
              (euc4ToEuc2Prod (A.F z)).1 ∈ K_path ∧
              R₁ ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R₂) := by
  have hpi := Real.pi_gt_three
  let x_mid : ℝ := if (1 / 2 : ℝ) ≤ |a_start 0| then a_start 0 else -(5 / 8 : ℝ)
  let s_y : ℝ := if 0 ≤ a_tgt 1 then 1 else -1
  let p₀ : Euc 2 := a_start
  let p₁ : Euc 2 := WithLp.toLp 2 ![x_mid, a_start 1]
  let p₂ : Euc 2 := WithLp.toLp 2 ![x_mid, s_y * (3 / 4 : ℝ)]
  let p₃ : Euc 2 := WithLp.toLp 2 ![a_tgt 0, s_y * (3 / 4 : ℝ)]
  let p₄ : Euc 2 := a_tgt
  let seg (u v : Euc 2) : Set (Euc 2) := (fun t : ℝ => (1 - t) • u + t • v) '' Icc (0 : ℝ) 1
  let P_core : Set (Euc 2) := seg p₀ p₁ ∪ seg p₁ p₂ ∪ seg p₂ p₃ ∪ seg p₃ p₄
  have hseg_cpt : ∀ u v : Euc 2, IsCompact (seg u v) := fun u v =>
    isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hP_cpt : IsCompact P_core :=
    (((hseg_cpt p₀ p₁).union (hseg_cpt p₁ p₂)).union (hseg_cpt p₂ p₃)).union (hseg_cpt p₃ p₄)
  let O_good : Set (Euc 2) :=
    {a : Euc 2 | |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
        s31cParTorusBadThetaCl}
  have hO_open : IsOpen O_good := by
    have hc0 : Continuous (fun a : Euc 2 => a 0) := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun a : Euc 2 => a 1) := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hrot : ∀ f : Euc 2 → ℝ, Continuous f → Continuous (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) :=
      fun f hf => by
        have hEq : (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) =
            fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (f a), Real.sin (f a)] := by
          funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos.comp hf; exact Real.continuous_sin.comp hf)
    have hS1 : Continuous (fun a : Euc 2 => (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1)) :=
      Continuous.subtype_mk (hrot _ hc0) _
    exact (isOpen_lt hc0.abs continuous_const).inter
      ((isOpen_lt hc1.abs continuous_const).inter
        ((isOpen_lt continuous_const
          ((((hrot _ hc0).sub continuous_const).norm.pow 2).add
            (((hrot _ hc1).sub continuous_const).norm.pow 2))).inter
          (isClosed_s31cParTorusBadThetaCl.isOpen_compl.preimage hS1)))
  have hxmid_b : -Real.pi + 3 / 8 ≤ x_mid ∧ x_mid ≤ 7 / 16 ∧ (1 / 2 : ℝ) ≤ |x_mid| := by
    dsimp only [x_mid]; split_ifs with h
    · exact ⟨hs0_lo, hs0_hi, h⟩
    · refine ⟨by linarith, by norm_num, by norm_num⟩
  have hsy_abs : |s_y * (3 / 4 : ℝ)| = 3 / 4 := by
    dsimp only [s_y]; split_ifs <;> norm_num
  have hP_sub : P_core ⊆ O_good := by
    have hJ : ∀ a : Euc 2, -Real.pi + 3 / 8 ≤ a 0 → a 0 ≤ 7 / 16 → |a 1| < Real.pi →
        (1 / 2 : ℝ) ≤ |a 0| ∨ (1 / 2 : ℝ) ≤ |a 1| → a ∈ O_good := fun a ha0l ha0h ha1 hout => by
      have ha0 : |a 0| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hna : (1 / 2 : ℝ) ≤ ‖a‖ := by
        rcases hout with h | h
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0)
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 1)
      exact ⟨ha0, ha1, sub24Prot_04C_jordan_outside_puncture ha0.le ha1.le hna,
        swP1Wire02_goodTheta_of_mem_Icc ha0l ha0h⟩
    rintro a (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · have ha0 : ((1 - t) • p₀ + t • p₁) 0 = (1 - t) * a_start 0 + t * x_mid := by simp [p₀, p₁]
      have ha1 : ((1 - t) • p₀ + t • p₁) 1 = a_start 1 := by simp [p₀, p₁]; ring
      refine hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hs0_lo, hxmid_b.1])
        (by rw [ha0]; nlinarith only [ht.1, ht.2, hs0_hi, hxmid_b.2.1]) (by rwa [ha1]) ?_
      by_cases h0 : (1 / 2 : ℝ) ≤ |a_start 0|
      · left; have : x_mid = a_start 0 := by dsimp only [x_mid]; rw [ite_eq_left h0]
        rw [ha0, this]; ring_nf; exact h0
      · right; rw [ha1]; exact hs_out.resolve_left h0
    · have ha0 : ((1 - t) • p₁ + t • p₂) 0 = x_mid := by simp [p₁, p₂]; ring
      have ha1 : ((1 - t) • p₁ + t • p₂) 1 = (1 - t) * a_start 1 + t * (s_y * (3 / 4 : ℝ)) := by
        simp [p₁, p₂]
      refine hJ _ (by rw [ha0]; exact hxmid_b.1) (by rw [ha0]; exact hxmid_b.2.1) ?_
        (Or.inl (by rw [ha0]; exact hxmid_b.2.2))
      rw [ha1]
      have h2 := abs_le.mp (show |s_y * (3 / 4 : ℝ)| ≤ 3 / 4 by rw [hsy_abs])
      rcases eq_or_lt_of_le ht.2 with rfl | htlt
      · exact abs_lt.mpr ⟨by linarith [h2.1, hpi], by linarith [h2.2, hpi]⟩
      · exact abs_lt.mpr ⟨by nlinarith only [ht.1, htlt, (abs_lt.mp hs1).1, h2.1, hpi],
          by nlinarith only [ht.1, htlt, (abs_lt.mp hs1).2, h2.2, hpi]⟩
    · have ha0 : ((1 - t) • p₂ + t • p₃) 0 = (1 - t) * x_mid + t * a_tgt 0 := by simp [p₂, p₃]
      have ha1 : ((1 - t) • p₂ + t • p₃) 1 = s_y * (3 / 4 : ℝ) := by simp [p₂, p₃]; ring
      refine hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hxmid_b.1, (abs_le.mp ht0).1, hpi])
        (by rw [ha0]; nlinarith only [ht.1, ht.2, hxmid_b.2.1, (abs_le.mp ht0).2])
        (by rw [ha1, hsy_abs]; linarith) (Or.inr (by rw [ha1, hsy_abs]; norm_num))
    · have ha0 : ((1 - t) • p₃ + t • p₄) 0 = a_tgt 0 := by simp [p₃, p₄]; ring
      have ha1 : ((1 - t) • p₃ + t • p₄) 1 = (1 - t) * (s_y * (3 / 4 : ℝ)) + t * a_tgt 1 := by
        simp [p₃, p₄]
      have hmono_sq : ∀ x y : ℝ, |x| ≤ |y| → |y| ≤ Real.pi →
          ‖rotAngle2D x torusBaseE0 - torusBaseE0‖ ^ 2 ≤ ‖rotAngle2D y torusBaseE0 - torusBaseE0‖ ^ 2 := by
        intro x y hxy hypi
        have hfrm : ∀ u : ℝ, ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 4 * Real.sin (u / 2) ^ 2 := fun u => by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
            have h1 := Real.cos_two_mul' (u / 2); have h2 := Real.sin_sq_add_cos_sq (u / 2)
            rw [show 2 * (u / 2) = u by ring] at h1; linarith
          have hs : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
            have h1 := Real.sin_two_mul (u / 2); rwa [show 2 * (u / 2) = u by ring] at h1
          have hsc := Real.sin_sq_add_cos_sq (u / 2); rw [hc, hs]; nlinarith only [hsc]
        rw [hfrm x, hfrm y, ← sq_abs (Real.sin (x / 2)), ← sq_abs (Real.sin (y / 2))]
        have hsin_abs : ∀ u : ℝ, |u| ≤ Real.pi → |Real.sin (u / 2)| = Real.sin (|u| / 2) := fun u hu => by
          rcases le_total 0 u with hp | hn
          · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [(abs_le.mp hu).2]))]
          · have hnn : 0 ≤ Real.sin (-u / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp hu).1])
            have hsn : Real.sin (u / 2) = -Real.sin (-u / 2) := by
              rw [← Real.sin_neg]; congr 1; ring
            rw [abs_of_nonpos hn, hsn, abs_neg, abs_of_nonneg hnn]
        rw [hsin_abs x (hxy.trans hypi), hsin_abs y hypi]
        have hsle : Real.sin (|x| / 2) ≤ Real.sin (|y| / 2) :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [abs_nonneg x], by linarith [hxy.trans hypi]⟩
            ⟨by linarith [abs_nonneg y], by linarith⟩ (by linarith)
        have hnn : 0 ≤ Real.sin (|x| / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [abs_nonneg x]) (by linarith [hxy.trans hypi])
        nlinarith only [hsle, hnn]
      have ha1_b : |a_tgt 1| ≤ |((1 - t) • p₃ + t • p₄) 1| ∧ |((1 - t) • p₃ + t • p₄) 1| ≤ 3 / 4 := by
        rw [ha1]; dsimp only [s_y]; split_ifs with h0
        · have hge : 0 ≤ (1 - t) * (1 * (3 / 4 : ℝ)) + t * a_tgt 1 := by nlinarith only [ht.1, ht.2, h0]
          rw [abs_of_nonneg h0, abs_of_nonneg hge]
          exact ⟨by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).2],
            by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).2]⟩
        · push Not at h0
          have hle : (1 - t) * (-1 * (3 / 4 : ℝ)) + t * a_tgt 1 ≤ 0 := by nlinarith only [ht.1, ht.2, h0]
          rw [abs_of_neg h0, abs_of_nonpos hle]
          exact ⟨by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).1],
            by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).1]⟩
      refine ⟨by rw [ha0]; linarith [(abs_le.mp ht0).1, (abs_le.mp ht0).2],
        ha1_b.2.trans_lt (by linarith), ?_,
        by rw [ha0]; exact swP1Wire02_goodTheta_of_mem_Icc (by linarith [(abs_le.mp ht0).1]) (abs_le.mp ht0).2⟩
      rw [ha0]
      linarith [hmono_sq (a_tgt 1) (((1 - t) • p₃ + t • p₄) 1) ha1_b.1 (ha1_b.2.trans (by linarith)), ht_out]
  obtain ⟨r_s, hrs0, hrs_sub⟩ := hP_cpt.exists_thickening_subset_open hO_open hP_sub
  let K_path : Set (Euc 2) := Metric.cthickening (r_s / 2) P_core
  have hK_cpt : IsCompact K_path := by
    have hbd : Bornology.IsBounded K_path := hP_cpt.isBounded.cthickening
    exact Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hbd
  have hK_sub : K_path ⊆ O_good :=
    (Metric.cthickening_subset_thickening' hrs0 (by linarith) P_core).trans hrs_sub
  refine ⟨K_path, r_s / 2, hK_cpt, half_pos hrs0, fun a ha => hK_sub ha, ?_⟩
  intro L hL hLnorm R₁ R₂ hR₁ hR₁₂
  let R_a : ℝ := R₁ + (R₂ - R₁) / 4
  let R_b : ℝ := R₁ + 2 * (R₂ - R₁) / 4
  let R_c : ℝ := R₁ + 3 * (R₂ - R₁) / 4
  have hR1a : R₁ < R_a := by dsimp only [R_a]; linarith
  have hRab : R_a < R_b := by dsimp only [R_a, R_b]; linarith
  have hRbc : R_b < R_c := by dsimp only [R_b, R_c]; linarith
  have hRc2 : R_c < R₂ := by dsimp only [R_c]; linarith
  obtain ⟨A₁, h1i, h1o, h1b⟩ := swP1Wire02_straightSlide_euc4 p₀ p₁ L hL hR₁ hR1a
  obtain ⟨A₂, h2i, h2o, h2b⟩ := swP1Wire02_straightSlide_euc4 p₁ p₂ L hL (hR₁.trans hR1a) hRab
  obtain ⟨A₃, h3i, h3o, h3b⟩ := swP1Wire02_straightSlide_euc4 p₂ p₃ L hL ((hR₁.trans hR1a).trans hRab) hRbc
  obtain ⟨A₄, h4i, h4o, h4b⟩ := swP1Wire02_straightSlide_euc4 p₃ p₄ L hL (((hR₁.trans hR1a).trans hRab).trans hRbc) hRc2
  let K_open : Set (Euc 2) := Metric.thickening (r_s / 2) P_core
  have hKopen_sub : K_open ⊆ K_path := Metric.thickening_subset_cthickening _ _
  have hInK : ∀ (u v : Euc 2), seg u v ⊆ P_core → ∀ a : Euc 2,
      (∃ t ∈ Icc (0 : ℝ) 1, ‖a - ((1 - t) • u + t • v)‖ ≤ ‖L‖) → a ∈ K_open := fun u v hsub a ⟨t, ht, hd⟩ =>
    Metric.mem_thickening_iff.mpr ⟨(1 - t) • u + t • v, hsub ⟨t, ht, rfl⟩, by rw [dist_eq_norm]; linarith⟩
  have h1b' : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A₁.F z)).1 ∈ K_open ∧
      R₁ ≤ ‖(euc4ToEuc2Prod (A₁.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A₁.F z)).2‖ ≤ R_a ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A₁.F z)).2‖ < R_a) := fun z hz =>
    ⟨hInK p₀ p₁ ((subset_union_left.trans subset_union_left).trans subset_union_left) _ (h1b z hz).1, (h1b z hz).2⟩
  have h2b' : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A₂.F z)).1 ∈ K_open ∧
      R_a ≤ ‖(euc4ToEuc2Prod (A₂.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A₂.F z)).2‖ ≤ R_b ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A₂.F z)).2‖ < R_b) := fun z hz =>
    ⟨hInK p₁ p₂ ((subset_union_right.trans subset_union_left).trans subset_union_left) _ (h2b z hz).1, (h2b z hz).2⟩
  have h3b' : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A₃.F z)).1 ∈ K_open ∧
      R_b ≤ ‖(euc4ToEuc2Prod (A₃.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A₃.F z)).2‖ ≤ R_c ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A₃.F z)).2‖ < R_c) := fun z hz =>
    ⟨hInK p₂ p₃ (subset_union_right.trans subset_union_left) _ (h3b z hz).1, (h3b z hz).2⟩
  have h4b' : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A₄.F z)).1 ∈ K_open ∧
      R_c ≤ ‖(euc4ToEuc2Prod (A₄.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A₄.F z)).2‖ ≤ R₂ ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A₄.F z)).2‖ < R₂) := fun z hz =>
    ⟨hInK p₃ p₄ subset_union_right _ (h4b z hz).1, (h4b z hz).2⟩
  obtain ⟨A₁₂, h12i, h12o, h12b⟩ := swP1Wire02_join_vertical_pair A₁ A₂ Metric.isOpen_thickening
    (fun q => by rw [h1o q, h2i q]) h1b' h2b' hR1a hRab
  obtain ⟨A₁₂₃, h123i, h123o, h123b⟩ := swP1Wire02_join_vertical_pair A₁₂ A₃ Metric.isOpen_thickening
    (fun q => by rw [h12o q, h2o q, h3i q]) h12b h3b' (hR1a.trans hRab) hRbc
  obtain ⟨A, hAi, hAo, hAb⟩ := swP1Wire02_join_vertical_pair A₁₂₃ A₄ Metric.isOpen_thickening
    (fun q => by rw [h123o q, h3o q, h4i q]) h123b h4b' ((hR1a.trans hRab).trans hRbc) hRc2
  exact ⟨A, fun q => by rw [hAi q, h123i q, h12i q, h1i q], fun q => by rw [hAo q, h4o q],
    fun z hz => ⟨hKopen_sub (hAb z hz).1, (hAb z hz).2.1, (hAb z hz).2.2.1⟩⟩

/-- **Single-Flank `#235` Exit-Rim → `04D` Seam-Angle Bridge (`swP1Wire02_exitRim_to_targetAngle_euc4`)**:
For BOTH `isB = false` and `isB = true`, reverses `SwBBPush_01.swBBPush_quarterBend_regularAnnulus`,
maps it into `sub24Prot_torAngleChart` coordinates, and joins it with
`swP1Wire02_polygonal_angleSlide_euc4` into ONE single `A_bridge : Cdx25B2RegularAnnulus Euc4`
staying inside `[R_v - 2 * δ_r, R_v + 2 * δ_r]` and compact `v6StepDKbB`-free puncture-free `K_ang`! -/
theorem swP1Wire02_exitRim_to_targetAngle_euc4
    (isB sgn : Bool) {γ_p s₂_exit : ℝ} (a_tgt : Euc 2)
    (hγ_lt : |γ_p| < Real.pi - 1 / 4)
    (hs_ne : s₂_exit ≠ 0) (hs_le : |s₂_exit| ≤ 3 / 4)
    (hstart_lo : -Real.pi + 3 / 8 ≤ if isB then (if 0 ≤ s₂_exit then s₂_exit - Real.pi else s₂_exit + Real.pi) else γ_p)
    (hstart_hi : (if isB then (if 0 ≤ s₂_exit then s₂_exit - Real.pi else s₂_exit + Real.pi) else γ_p) ≤ 7 / 16)
    (ht0 : |a_tgt 0| ≤ 7 / 16) (ht1 : |a_tgt 1| < 3 / 4)
    (ht_out : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2) :
    ∃ (K_ang : Set (Euc 2)) (q_max δ_max : ℝ),
      IsCompact K_ang ∧ 0 < q_max ∧ 0 < δ_max ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl) ∧
      ∀ {R_v δ_r q₁ : ℝ},
        1 < R_v - 2 * δ_r → R_v + 2 * δ_r < 9 / 8 →
        0 < δ_r → δ_r ≤ min ((R_v - 1) / 4) δ_max →
        0 < q₁ → q₁ ≤ q_max →
        let θ_p : BoundaryS1 := ⟨rotAngle2D γ_p torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        ∃ A_bridge : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            sub24Prot_torAngleChart (A_bridge.F (handleToEuc4 q.1)) =
              if isB then
                torusThickMap (rotAngle2D s₂_exit torusAntiE0)
                  (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
                  (rotAngle2D s₂_exit torusAntiE0) ((R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A_bridge.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4 (a_tgt + swP1Wire02TurnFrame isB sgn q₁ (δ_r / 8) q.1.2.1,
                (R_v + 2 * δ_r) • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            (euc4ToEuc2Prod (A_bridge.F z)).1 ∈ K_ang ∧
            R_v - 2 * δ_r ≤ ‖(euc4ToEuc2Prod (A_bridge.F z)).2‖ ∧
            ‖(euc4ToEuc2Prod (A_bridge.F z)).2‖ ≤ R_v + 2 * δ_r) := by
  have hpi := Real.pi_gt_three
  let sh : ℝ := if 0 ≤ s₂_exit then -Real.pi else Real.pi
  let α_ex : ℝ := s₂_exit + sh
  have hα_eq : α_ex = if 0 ≤ s₂_exit then s₂_exit - Real.pi else s₂_exit + Real.pi := by
    dsimp only [α_ex, sh]; split_ifs <;> ring
  have hα_abs : |α_ex| < Real.pi ∧ (1 / 2 : ℝ) ≤ |α_ex| := by
    rw [hα_eq]; split_ifs with h0
    · have hpos : 0 < s₂_exit := lt_of_le_of_ne h0 hs_ne.symm
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith [(abs_le.mp hs_le).2]⟩,
        by rw [abs_of_neg (by linarith [(abs_le.mp hs_le).2])]; linarith [(abs_le.mp hs_le).2]⟩
    · push Not at h0
      exact ⟨abs_lt.mpr ⟨by linarith [(abs_le.mp hs_le).1], by linarith⟩,
        by rw [abs_of_pos (by linarith [(abs_le.mp hs_le).1])]; linarith [(abs_le.mp hs_le).1]⟩
  let a_base : Euc 2 := if isB then WithLp.toLp 2 ![α_ex, γ_p] else WithLp.toLp 2 ![γ_p, α_ex]
  have hab_s0 : -Real.pi + 3 / 8 ≤ a_base 0 ∧ a_base 0 ≤ 7 / 16 := by
    cases isB <;>
      simp only [a_base, hα_eq, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] at hstart_lo hstart_hi ⊢ <;>
      exact ⟨hstart_lo, hstart_hi⟩
  have hab_s1 : |a_base 1| < Real.pi := by
    cases isB
    · simpa [a_base] using hα_abs.1
    · simpa [a_base] using hγ_lt.trans (by linarith)
  have hab_out : (1 / 2 : ℝ) ≤ |a_base 0| ∨ (1 / 2 : ℝ) ≤ |a_base 1| := by
    cases isB
    · exact Or.inr (by simpa [a_base] using hα_abs.2)
    · exact Or.inl (by simpa [a_base] using hα_abs.2)
  obtain ⟨K_path, r_buf, hKp_cpt, hr_pos, hKp_good, hSlide_raw⟩ :=
    swP1Wire02_polygonal_angleSlide_euc4 a_base a_tgt hab_s0.1 hab_s0.2 hab_s1 hab_out ht0 ht1 ht_out
  have hbase_mem : a_base ∈ K_path := by
    have hL0 := swP1Wire02TurnFrame_bij isB sgn (q₁ := min (r_buf / 4) (1 / 16))
      (δ_in := min (r_buf / 4) (1 / 16)) (lt_min (by positivity) (by norm_num)).ne'
      (lt_min (by positivity) (by norm_num)).ne'
    have hLn : ‖swP1Wire02TurnFrame isB sgn (min (r_buf / 4) (1 / 16)) (min (r_buf / 4) (1 / 16))‖ < r_buf :=
      (swP1Wire02TurnFrame_opNorm_le isB sgn (le_min (by positivity) (by norm_num))
        (le_min (by positivity) (by norm_num))).trans_lt (by rw [max_self]; exact (min_le_left _ _).trans_lt (by linarith))
    obtain ⟨A₀, hA₀_in, _, hA₀_bd⟩ := hSlide_raw _ hL0 hLn zero_lt_one (by norm_num : (1 : ℝ) < 2)
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    have hm : handleToEuc4 q₀.1 ∈ cdx25B_annulus :=
      ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₀, norm_torusBaseE0],
       by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₀, norm_torusBaseE0]; norm_num,
       by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₀]⟩
    have h1 := (hA₀_bd _ hm).1
    rw [hA₀_in q₀, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    simpa [q₀] using h1
  let O_good : Set (Euc 2) :=
    {a : Euc 2 | |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
        s31cParTorusBadThetaCl}
  have hO_open : IsOpen O_good := by
    have hc0 : Continuous (fun a : Euc 2 => a 0) := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hc1 : Continuous (fun a : Euc 2 => a 1) := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous
    have hrot : ∀ f : Euc 2 → ℝ, Continuous f → Continuous (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) :=
      fun f hf => by
        have hEq : (fun a : Euc 2 => rotAngle2D (f a) torusBaseE0) =
            fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (f a), Real.sin (f a)] := by
          funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos.comp hf; exact Real.continuous_sin.comp hf)
    have hS1 : Continuous (fun a : Euc 2 => (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1)) :=
      Continuous.subtype_mk (hrot _ hc0) _
    exact (isOpen_lt hc0.abs continuous_const).inter
      ((isOpen_lt hc1.abs continuous_const).inter
        ((isOpen_lt continuous_const
          ((((hrot _ hc0).sub continuous_const).norm.pow 2).add
            (((hrot _ hc1).sub continuous_const).norm.pow 2))).inter
          (isClosed_s31cParTorusBadThetaCl.isOpen_compl.preimage hS1)))
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKp_cpt.exists_thickening_subset_open hO_open hKp_good
  let K_ang : Set (Euc 2) := Metric.cthickening (r_b / 2) K_path
  have hKang_cpt : IsCompact K_ang :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hKp_cpt.isBounded.cthickening
  have hKang_good : K_ang ⊆ O_good :=
    (Metric.cthickening_subset_thickening' hrb0 (by linarith) K_path).trans hrb_sub
  let q_max : ℝ := min (min (r_buf / 4) (r_b / 8)) (1 / 16)
  let δ_max : ℝ := min (min (r_buf / 4) (r_b / 16)) (min (|s₂_exit| / 4) (1 / 16))
  have hqm0 : 0 < q_max := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hδm0 : 0 < δ_max := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (div_pos (abs_pos.mpr hs_ne) (by norm_num)) (by norm_num))
  refine ⟨K_ang, q_max, δ_max, hKang_cpt, hqm0, hδm0, fun a ha => hKang_good ha, ?_⟩
  intro R_v δ_r q₁ hRv_lo hRv_hi hδr0 hδr_le hq₁0 hq₁_le θ_p
  let s_dir : ℝ := if sgn then 1 else -1
  let a_q : ℝ := δ_r / 2
  let s₂₀ : ℝ := s₂_exit - s_dir * a_q
  have haq0 : 0 < a_q := half_pos hδr0
  have hδr_max : δ_r ≤ δ_max := hδr_le.trans (min_le_right _ _)
  have hδr_16 : δ_r ≤ 1 / 16 := hδr_max.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs_dir_abs : |s_dir| = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  -- 1. Reversed flat quarter-bend lifted by affine involution `T_ang` directly into `sub24Prot_torAngleChart` coords:
  obtain ⟨A_qb, hqb_F, hqb_in, hqb_out, hqb_bd⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := R_v) (a := a_q) (q₁ := q₁) (δ_r := δ_r / 8) s₂₀ sgn
    (by linarith) haq0 (by dsimp only [a_q]; linarith) hq₁0 (by positivity) (by dsimp only [a_q]; linarith)
  obtain ⟨A_turn_flat, hTf_in, hTf_out, hTf_img, hTf_imgO⟩ := sub24Prot_04A_reverse_annulus A_qb
  let L_sw : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then
          if i = 0 then (EuclideanSpace.proj (1 : Fin 4) : Euc4 →L[ℝ] ℝ)
          else (EuclideanSpace.proj (0 : Fin 4) : Euc4 →L[ℝ] ℝ)
        else
          if i = 0 then (EuclideanSpace.proj (0 : Fin 4) : Euc4 →L[ℝ] ℝ)
          else (EuclideanSpace.proj (1 : Fin 4) : Euc4 →L[ℝ] ℝ))).prod euc4SndCLM)
  let c_sh : Euc4 := euc2ProdToEuc4 (if isB then WithLp.toLp 2 ![sh, γ_p] else WithLp.toLp 2 ![γ_p, sh], 0)
  let T_ang : Euc4 → Euc4 := fun w => c_sh + L_sw w
  have hLsw_invol : ∀ w : Euc4, L_sw (L_sw w) = w := fun w => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4, euc4SndCLM, euc4ToEuc2Prod])
  have hT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T_ang Set.univ :=
    (contDiff_const.add L_sw.contDiff).contDiffOn.contMDiffOn
  have hT_bij : ∀ w ∈ (Set.univ : Set Euc4), Function.Bijective (fderiv ℝ (chartAt Euc4 (T_ang w) ∘ T_ang) w) :=
    fun w _ => by
      have hfd : fderiv ℝ T_ang w = L_sw := (L_sw.hasFDerivAt.const_add c_sh).fderiv
      have hLbij : Function.Bijective L_sw :=
        Function.bijective_iff_has_inverse.mpr ⟨L_sw, hLsw_invol, hLsw_invol⟩
      simpa [chartAt, Function.comp_def, hfd] using hLbij
  have hT_inj : Set.InjOn T_ang Set.univ := fun w₁ _ w₂ _ hEq => by
    have h1 : L_sw w₁ = L_sw w₂ := add_left_cancel hEq
    simpa [hLsw_invol] using congrArg L_sw h1
  let A_turn : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_turn_flat isOpen_univ hT_cd hT_bij hT_inj (subset_univ _)
  have hT_parts : ∀ w : Euc4,
      (euc4ToEuc2Prod (T_ang w)).1 =
        (if isB then WithLp.toLp 2 ![w 1 + sh, γ_p + w 0] else WithLp.toLp 2 ![γ_p + w 0, w 1 + sh]) ∧
      (euc4ToEuc2Prod (T_ang w)).2 = euc4SndCLM w := fun w => by
    constructor
    · cases isB <;> (ext i; fin_cases i <;> simp [T_ang, c_sh, L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4,
        euc4ToEuc2Prod, add_comm])
    · cases isB <;> (ext i; fin_cases i <;> simp [T_ang, c_sh, L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4,
        euc4ToEuc2Prod, euc4SndCLM])
  let K_open_ang : Set (Euc 2) := Metric.thickening (r_b / 2) K_path
  have hTurn_bd : ∀ z ∈ cdx25B_annulus,
      (euc4ToEuc2Prod (A_turn.F z)).1 ∈ K_open_ang ∧
      R_v - 2 * δ_r ≤ ‖(euc4ToEuc2Prod (A_turn.F z)).2‖ ∧
      ‖(euc4ToEuc2Prod (A_turn.F z)).2‖ ≤ R_v + a_q ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A_turn.F z)).2‖ < R_v + a_q) := fun z hz => by
    have hmem : A_turn_flat.F z ∈ A_qb.F '' cdx25B_annulus := by rw [← hTf_img]; exact ⟨z, hz, rfl⟩
    rcases hmem with ⟨z', hz', hEq'⟩
    obtain ⟨h0, h1, h2, h3⟩ := hqb_bd z' hz'
    have htp := hT_parts (A_turn_flat.F z)
    change (euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).1 ∈ K_open_ang ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Metric.mem_thickening_iff.mpr ⟨a_base, hbase_mem, ?_⟩
      rw [dist_eq_norm, htp.1, ← hEq']
      have hs1_d : |A_qb.F z' 1 - s₂_exit| ≤ (9 / 4 : ℝ) * a_q := by
        have hsub : A_qb.F z' 1 - s₂_exit = (A_qb.F z' 1 - s₂₀) - s_dir * a_q := by dsimp only [s₂₀]; ring
        rw [hsub]; calc |(A_qb.F z' 1 - s₂₀) - s_dir * a_q| ≤ |A_qb.F z' 1 - s₂₀| + |s_dir * a_q| := abs_sub _ _
          _ ≤ (5 / 4 : ℝ) * a_q + a_q := by rw [abs_mul, hs_dir_abs, one_mul, abs_of_pos haq0]; linarith
          _ = (9 / 4 : ℝ) * a_q := by ring
      have hsq : ‖(if isB then WithLp.toLp 2 ![A_qb.F z' 1 + sh, γ_p + A_qb.F z' 0]
          else WithLp.toLp 2 ![γ_p + A_qb.F z' 0, A_qb.F z' 1 + sh]) - a_base‖ ^ 2 =
          (A_qb.F z' 0) ^ 2 + (A_qb.F z' 1 - s₂_exit) ^ 2 := by
        cases isB
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [a_base, α_ex, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          ring
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [a_base, α_ex, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          ring
      have hq_rb : q₁ ≤ r_b / 8 := hq₁_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have ha_rb : (9 / 4 : ℝ) * a_q ≤ r_b / 4 := by
        have := hδr_max.trans ((min_le_left _ _).trans (min_le_right _ _)); dsimp only [a_q]; linarith
      have h0sq : (A_qb.F z' 0) ^ 2 ≤ (r_b / 8) ^ 2 := by
        rw [← sq_abs (A_qb.F z' 0)]; nlinarith only [h0, hq_rb, hrb0, abs_nonneg (A_qb.F z' 0)]
      have h1sq : (A_qb.F z' 1 - s₂_exit) ^ 2 ≤ (r_b / 4) ^ 2 := by
        rw [← sq_abs (A_qb.F z' 1 - s₂_exit)]; nlinarith only [hs1_d, ha_rb, hrb0, abs_nonneg (A_qb.F z' 1 - s₂_exit)]
      nlinarith only [hsq, h0sq, h1sq, hrb0,
        norm_nonneg ((if isB then WithLp.toLp 2 ![A_qb.F z' 1 + sh, γ_p + A_qb.F z' 0]
          else WithLp.toLp 2 ![γ_p + A_qb.F z' 0, A_qb.F z' 1 + sh]) - a_base)]
    · change R_v - 2 * δ_r ≤ ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖
      rw [htp.2, ← hEq']; dsimp only [a_q] at h2 ⊢; linarith
    · change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ ≤ R_v + a_q
      rw [htp.2, ← hEq']; exact h3
    · intro hzo
      change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ < R_v + a_q
      have hmemO : A_turn_flat.F z ∈ A_qb.F '' {w ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod w).1‖} := by
        rw [← hTf_imgO]; exact ⟨z, hzo, rfl⟩
      rcases hmemO with ⟨w, ⟨hw, hw1⟩, hEqw⟩
      rw [htp.2, ← hEqw, hqb_F]; unfold swBBPushQuarterBendMap; dsimp only
      have hsnd_mk : euc4SndCLM (euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * euc4SndCLM w 0, s₂₀ + (if sgn then (1 : ℝ) else -1) * (a_q - (a_q - δ_r / 8 * euc4SndCLM w 1) *
            Real.cos (Real.pi * (‖euc4FstCLM w‖ - 1)))],
           (R_v + a_q - (a_q - δ_r / 8 * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1))) •
             (‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))) =
          (R_v + a_q - (a_q - δ_r / 8 * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1))) •
            (‖euc4FstCLM w‖⁻¹ • euc4FstCLM w) :=
        congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
      rw [hsnd_mk]
      have hw_pos : 0 < ‖euc4FstCLM w‖ := by change 0 < ‖(euc4ToEuc2Prod w).1‖; linarith
      have hu_n : ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
      have hn1 : |euc4SndCLM w 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM w) 1).trans hw.2.2
      have hrb_pos : 0 < a_q - δ_r / 8 * euc4SndCLM w 1 := by
        dsimp only [a_q]; nlinarith only [hδr0, (abs_le.mp hn1).2]
      have hθ_pos : 0 < Real.pi * (‖euc4FstCLM w‖ - 1) :=
        mul_pos Real.pi_pos (by change 0 < ‖(euc4ToEuc2Prod w).1‖ - 1; linarith)
      have hθ_lt : Real.pi * (‖euc4FstCLM w‖ - 1) < Real.pi := by
        have hle : ‖euc4FstCLM w‖ ≤ 3 / 2 := hw.2.1
        nlinarith only [hle, Real.pi_pos]
      have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hrad_pos : 0 < R_v + a_q - (a_q - δ_r / 8 * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) := by
        have h1 : (a_q - δ_r / 8 * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) ≤
            a_q - δ_r / 8 * euc4SndCLM w 1 :=
          mul_le_of_le_one_right hrb_pos.le (Real.sin_le_one _)
        dsimp only [a_q] at h1 ⊢; nlinarith only [h1, hRv_lo, hδr0, (abs_le.mp hn1).1]
      rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hu_n, mul_one]
      nlinarith only [hrb_pos, hsin_pos]
  -- 2. Slide from `(a_start, R_v + a_q)` to `(a_base, R_v + δ_r)` to `(a_tgt, R_v + 2 * δ_r)`:
  let a_start : Euc 2 := if isB then WithLp.toLp 2 ![α_ex - s_dir * a_q, γ_p]
    else WithLp.toLp 2 ![γ_p, α_ex - s_dir * a_q]
  let L_tr := swP1Wire02TurnFrame isB sgn q₁ (δ_r / 8)
  have hL_bij := swP1Wire02TurnFrame_bij isB sgn (q₁ := q₁) (δ_in := δ_r / 8) hq₁0.ne' (by positivity)
  have hL_norm : ‖L_tr‖ < r_buf :=
    (swP1Wire02TurnFrame_opNorm_le isB sgn hq₁0.le (by positivity)).trans_lt (max_lt
      (hq₁_le.trans ((min_le_left _ _).trans (min_le_left _ _)) |>.trans_lt (by linarith))
      ((by linarith [hδr_max.trans ((min_le_left _ _).trans (min_le_left _ _))] : δ_r / 8 < r_buf)))
  have hL_rb : ‖L_tr‖ < r_b / 4 :=
    (swP1Wire02TurnFrame_opNorm_le isB sgn hq₁0.le (by positivity)).trans_lt (max_lt
      (hq₁_le.trans ((min_le_left _ _).trans (min_le_right _ _)) |>.trans_lt (by linarith))
      ((by linarith [hδr_max.trans ((min_le_left _ _).trans (min_le_right _ _))] : δ_r / 8 < r_b / 4)))
  obtain ⟨A_pre, hPre_in, hPre_out, hPre_bd⟩ := swP1Wire02_straightSlide_euc4 a_start a_base L_tr hL_bij
    (by dsimp only [a_q]; linarith) (by dsimp only [a_q]; linarith : R_v + a_q < R_v + δ_r)
  obtain ⟨A_main, hMain_in, hMain_out, hMain_bd⟩ := hSlide_raw L_tr hL_bij hL_norm
    (by linarith : 0 < R_v + δ_r) (by linarith : R_v + δ_r < R_v + 2 * δ_r)
  have hPre_in_open : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_pre.F z)).1 ∈ K_open_ang := fun z hz => by
    obtain ⟨t, ht, hdist⟩ := (hPre_bd z hz).1
    refine Metric.mem_thickening_iff.mpr ⟨a_base, hbase_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : a_start - a_base = if isB then WithLp.toLp 2 ![-s_dir * a_q, 0] else WithLp.toLp 2 ![0, -s_dir * a_q] := by
      cases isB <;> (ext i; fin_cases i <;> simp [a_start, a_base])
    have hnd : ‖a_start - a_base‖ = a_q := by
      have hsq : ‖a_start - a_base‖ ^ 2 = a_q ^ 2 := by
        rw [hdiff]
        cases isB
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, abs_zero, abs_mul, abs_neg, hs_dir_abs, abs_of_pos haq0]
          ring
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, abs_zero, abs_mul, abs_neg, hs_dir_abs, abs_of_pos haq0]
          ring
      nlinarith only [hsq, haq0, norm_nonneg (a_start - a_base)]
    have hrew : ((1 - t) • a_start + t • a_base) - a_base = (1 - t) • (a_start - a_base) := by module
    have hseg_d : ‖((1 - t) • a_start + t • a_base) - a_base‖ ≤ a_q := by
      rw [hrew, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hnd]; nlinarith only [ht.1, haq0]
    have htri := norm_add_le ((euc4ToEuc2Prod (A_pre.F z)).1 - ((1 - t) • a_start + t • a_base))
      (((1 - t) • a_start + t • a_base) - a_base)
    rw [sub_add_sub_cancel] at htri
    have haq_rb : a_q ≤ r_b / 32 := by
      have := hδr_max.trans ((min_le_left _ _).trans (min_le_right _ _)); dsimp only [a_q]; linarith
    linarith
  -- Join `A_turn` + `A_pre` + `A_main` into ONE single `A_bridge : Cdx25B2RegularAnnulus Euc4`:
  have hSeam_tp : ∀ q : attachingRegion,
      A_turn.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_pre.F (handleToEuc4 q.1) := fun q => by
    change T_ang (A_turn_flat.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTf_out q, hqb_in q, hPre_in q]
    let w_q : Euc4 := euc2ProdToEuc4
      (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + (if sgn then (1 : ℝ) else -1) * (δ_r / 8) * q.1.2.1 1],
        (R_v + a_q) • q.1.1.1)
    change T_ang w_q = _
    have htp := hT_parts w_q
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T_ang w_q)]
    congr 1; apply Prod.ext
    · rw [htp.1]
      cases isB
      · ext i; fin_cases i
        · change γ_p + q₁ * q.1.2.1 0 = γ_p + q₁ * q.1.2.1 0; rfl
        · change s₂₀ + (if sgn then (1 : ℝ) else -1) * (δ_r / 8) * q.1.2.1 1 + sh =
            (α_ex - s_dir * a_q) + (if sgn then (1 : ℝ) else -1) * (δ_r / 8) * q.1.2.1 1
          dsimp only [α_ex, s₂₀, s_dir]; ring
      · ext i; fin_cases i
        · change s₂₀ + (if sgn then (1 : ℝ) else -1) * (δ_r / 8) * q.1.2.1 1 + sh =
            (α_ex - s_dir * a_q) + (if sgn then (1 : ℝ) else -1) * (δ_r / 8) * q.1.2.1 1
          dsimp only [α_ex, s₂₀, s_dir]; ring
        · change γ_p + q₁ * q.1.2.1 0 = γ_p + q₁ * q.1.2.1 0; rfl
    · rw [htp.2]; dsimp only [w_q]
      exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  obtain ⟨A_tp, htp_in, htp_out, htp_bd⟩ := swP1Wire02_join_vertical_pair A_turn A_pre Metric.isOpen_thickening
    hSeam_tp hTurn_bd (fun z hz => ⟨hPre_in_open z hz, (hPre_bd z hz).2⟩)
    (by dsimp only [a_q]; linarith) (by dsimp only [a_q]; linarith)
  let V_fin : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ K_open_ang ∧
    R_v - 2 * δ_r < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_v + 2 * δ_r}
  have hVf_open : IsOpen V_fin :=
    (Metric.isOpen_thickening.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hDisj_tm : Disjoint (A_tp.F '' cdx25B_openAnnulus) (A_main.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (htp_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2 hz₁
    have h2 := (hMain_bd z₂ hz₂).2.1
    rw [← hEq] at h1; linarith
  have hRoom_tm : ∀ q : attachingRegion, A_main.F (handleToEuc4 q.1) ∈ V_fin := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus :=
      ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2],
       by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
    refine ⟨Metric.self_subset_thickening (half_pos hrb0) K_path (hMain_bd _ hm).1, ?_, ?_⟩
    · rw [hMain_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
    · rw [hMain_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
  obtain ⟨A_bridge, hB_in, hB_out, hB_sub, _⟩ := cdx25B2_join_annuli A_tp A_main hVf_open
    (fun q => by rw [htp_out q, hPre_out q, hMain_in q]) hDisj_tm hRoom_tm
  refine ⟨A_bridge, ?_, fun q => by rw [hB_out q, hMain_out q], ?_⟩
  · intro q
    rw [hB_in q, htp_in q]
    change sub24Prot_torAngleChart (T_ang (A_turn_flat.F (handleToEuc4 q.1))) = _
    rw [hTf_in q, hqb_out q]
    have htp := hT_parts (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a_q],
      (R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1))
    unfold sub24Prot_torAngleChart
    rw [htp.1, htp.2]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a_q],
        (R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)) = (R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    have hrot_p : rotAngle2D (γ_p + q₁ * q.1.2.1 0) torusBaseE0 = rotAngle2D (q₁ * q.1.2.1 0) θ_p.1 :=
      (sub24Prot_rotAngle2D_add_e0 γ_p (q₁ * q.1.2.1 0)).symm
    have hrot_a : rotAngle2D (s₂_exit + sh) torusBaseE0 = rotAngle2D s₂_exit torusAntiE0 := by
      dsimp only [sh]; split_ifs
      · ext i; fin_cases i <;>
          simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
      · ext i; fin_cases i <;>
          simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
    have hs_eq : (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a_q],
        (R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)) 1 + sh = s₂_exit + sh := by
      change s₂₀ + s_dir * a_q + sh = s₂_exit + sh; dsimp only [s₂₀]; ring
    have h0_eq : (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_dir * a_q],
        (R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)) 0 = q₁ * q.1.2.1 0 := rfl
    rw [hsnd, hs_eq, h0_eq]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hrot_p, hrot_a]
    · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, hrot_p, hrot_a]
  · intro z hz
    have hmem : (euc4ToEuc2Prod (A_bridge.F z)).1 ∈ K_open_ang ∧
        R_v - 2 * δ_r ≤ ‖(euc4ToEuc2Prod (A_bridge.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A_bridge.F z)).2‖ ≤ R_v + 2 * δ_r := by
      rcases hB_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
      · have h := htp_bd z₁ hz₁; rw [hEq] at h; exact ⟨h.1, h.2.1, h.2.2.1.trans (by linarith)⟩
      · exact ⟨hV.1, hV.2.1.le, hV.2.2.le⟩
      · have h := hMain_bd z₂ hz₂; rw [hEq] at h
        exact ⟨Metric.self_subset_thickening (half_pos hrb0) K_path h.1, (by linarith : R_v - 2 * δ_r ≤ R_v + δ_r).trans h.2.1, h.2.2⟩
    exact ⟨Metric.thickening_subset_cthickening _ _ hmem.1, hmem.2.1, hmem.2.2⟩

end StraightSlideAndExitBridge

/-! ## Section 3: Global Simultaneous Two-Flank Exterior Shell Bridges + `SwPosGenus_03` -/

section GlobalSimultaneousBridges

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- **Global Simultaneous Two-Flank Exterior Shell Bridges (`swP1Wire02_simultaneous_twoFlank_shellBridges_with_posGenus03`)**:
Simultaneously produces the complete `SwPosGenus_03` two-bank donor/top-cap/exterior-tube package
AND a globally pairwise-disjoint, locally-finite family of lifted 4D torus-exterior shell bridges
`B_shell : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M` across ALL crossings `p` and BOTH
flanks `b : Bool` (covering BOTH `isB = false/true`, cross-hits and self-hits!), bridging every
`#235` / `SwP1Wire_01` flank exit rim onto `SwPosGenus_03` / `Sub24Prot_04D`'s exact `s = 1`
torus-side neck entry angle `sub24Prot_chordToAngle (q_inv (a_exit i))` inside pairwise-disjoint
`SwMultiGlue_01A1` radial bands, clearing full-width `v6StepDKbB Qv`, all Stage-1 thickenings,
`stage3WhitneyObstacle`, `M_A1/M_B1`, all `A_ext j`, all `D_thin j`, all `TopFull j`, and `Z_tube_extra`! -/
theorem swP1Wire02_simultaneous_twoFlank_shellBridges_with_posGenus03
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (hExtra : SwM1DonorSepExtra sep)
    {Z_extra_bodies Z_tube_extra : Set M}
    (hZeb_cl : IsClosed Z_extra_bodies)
    (hM1_clear_Zeb : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sep.M_A1 l).disc.core) Z_extra_bodies ∧
      Disjoint (Set.range (sep.M_B1 l).disc.core) Z_extra_bodies)
    (hZeb_disj_ang : Disjoint (cdxUltra25B_angularReserveUnion Qv) Z_extra_bodies)
    (hZte_cl : IsClosed Z_tube_extra)
    (hRet_clear_Zte : ∀ k : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_tube_extra)
    (hTor_clear_Zte : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_tube_extra)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i)
    (isB sgn : Bool × S2BPuncIdx Sel → Bool)
    (γ_p s₂_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hγ_lt : ∀ i, |γ_p i| < Real.pi - 1 / 4)
    (hs_ne : ∀ i, s₂_exit i ≠ 0) (hs_le : ∀ i, |s₂_exit i| ≤ 3 / 4)
    (hstart_lo : ∀ i, -Real.pi + 3 / 8 ≤
      if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i)
    (hstart_hi : ∀ i,
      (if isB i then (if 0 ≤ s₂_exit i then s₂_exit i - Real.pi else s₂_exit i + Real.pi) else γ_p i) ≤ 7 / 16) :
    let J := Bool × S2BPuncIdx Sel
    ∃ (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : J,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
      (A_ext B_shell : J → Cdx25B2RegularAnnulus M),
      let D_thin (i : J) : Set M :=
        (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
      let TopFull (i : J) : Set M :=
        Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
      -- 1. Global pairwise disjointness & local finiteness of BOTH `A_ext` and `B_shell`:
      Pairwise (Disjoint on fun i : J => (B_shell i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (B_shell i).F '' cdx25B_annulus) ∧
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i j : J, Disjoint ((B_shell i).F '' cdx25B_annulus) ((A_ext j).F '' cdx25B_annulus)) ∧
      -- 2. Donor & top-cap invariants from `SwPosGenus_03`:
      Pairwise (Disjoint on fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun i : J => ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite TopFull ∧
      (∀ i : J,
        CdxUltra25TopCapGood (sep := sep) (CA_ext i) ∧
        CdxUltra25TopCapGood (sep := sep) (CB_ext i) ∧
        (CA_ext i).disc.doublePoints.Finite ∧ (CB_ext i).disc.doublePoints.Finite ∧
        Disjoint (D_thin i) (v6StepDKbB Qv) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (TopFull i) (S1.T k).stage.toThickened.thickening)) ∧
      -- 3. Per-flank `#235` exit rim → `04D` seam angle & ALL obstacle clearances:
      (∀ i : J,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let j := idx.2.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        let θ_p : BoundaryS1 := ⟨rotAngle2D (γ_p i) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi R_v δ_r q₁ : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          1 < R_v - 2 * δ_r ∧ R_v + 2 * δ_r < 9 / 8 ∧ 0 < δ_r ∧ 0 < q₁ ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A_ext i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A_ext i).F (handleToEuc4 q.1) = (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_q, R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1, R_hi • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            (B_shell i).F (handleToEuc4 q.1) = (S1.t k).torusMap j
              (if isB i then
                torusThickMap (rotAngle2D (s₂_exit i) torusAntiE0)
                  (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
                  (rotAngle2D (s₂_exit i) torusAntiE0) ((R_v + (δ_r / 8) * q.1.2.1 1) • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            let a_tgt := sub24Prot_chordToAngle (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) a_exit)
            (B_shell i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4
                (a_tgt + swP1Wire02TurnFrame (isB i) (sgn i) q₁ (δ_r / 8) q.1.2.1,
                  (R_v + 2 * δ_r) • q.1.1.1)))) ∧
          Disjoint ((B_shell i).F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
          (∀ m : Qv.Q.S.κ, Disjoint ((B_shell i).F '' cdx25B_annulus) (S1.T m).stage.toThickened.thickening) ∧
          Disjoint ((B_shell i).F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪
              (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
                SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪ Z_tube_extra) ∧
          (∀ j' : J, Disjoint ((B_shell i).F '' cdx25B_annulus) (D_thin j')) ∧
          (∀ j' : J, Disjoint ((B_shell i).F '' cdx25B_annulus) (TopFull j')) ∧
          Disjoint ((A_ext i).F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
          (∀ m : Qv.Q.S.κ, Disjoint ((A_ext i).F '' cdx25B_annulus) (S1.T m).stage.toThickened.thickening) ∧
          (∀ j' : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (D_thin j')) ∧
          (∀ j' : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (TopFull j'))) := by
  classical
  intro J
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  -- 1. Obtain the complete `SwPosGenus_03` two-bank donor / top-cap / `A_ext` package:
  obtain ⟨R, CA_ext, CB_ext, A_ext, hR_pw, hR_lf, hTop_lf, hTop_props, _,
    hA_pw, hA_lf, hA_props⟩ :=
    swPosGenus03_framed_twoDonorBanks_topCaps_receiving_and_exteriorTubes (sep := sep) Sel hFull probe
      hClear H hExtra hZeb_cl hM1_clear_Zeb hZeb_disj_ang hZte_cl hRet_clear_Zte hTor_clear_Zte
      flipW ρ_cap hρcap
  let D_thin (i : J) : Set M :=
    (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  let TopFull (i : J) : Set M :=
    Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
  choose z_p b_q a_exit δ_out ρ_pole R_lo R_hi hpole hδo hρp0 hρple hRlo hRlh hRhi
    hball hAin hAout _ _ _ hAwall _ hAS1 hAdthin hAtop using hA_props
  -- 2. Closed global obstacle `Z_glob` cleared by EVERY Stage-1 torus:
  have hDthin_lf : LocallyFinite D_thin := hR_lf.subset fun i => by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hw), rfl⟩
  have hDthin_cl (i : J) : IsClosed (D_thin i) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        (fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz))))).isClosed
  have hTop_cl (i : J) : IsClosed (TopFull i) :=
    (isCompact_range (CA_ext i).disc.framing.continuous).isClosed.union
      (isCompact_range (CB_ext i).disc.framing.continuous).isClosed
  have hAext_cl (i : J) : IsClosed ((A_ext i).F '' cdx25B_annulus) :=
    (cdx25B_regular_annulus_compact (A_ext i)).isClosed
  let Z_glob : Set M := (⋃ i : J, (A_ext i).F '' cdx25B_annulus) ∪
    (⋃ i : J, D_thin i) ∪ (⋃ i : J, TopFull i) ∪ Z_tube_extra
  have hZglob_cl : IsClosed Z_glob :=
    (((hA_lf.isClosed_iUnion hAext_cl).union (hDthin_lf.isClosed_iUnion hDthin_cl)).union
      (hTop_lf.isClosed_iUnion hTop_cl)).union hZte_cl
  have hTor_clear_Zglob (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) Z_glob := by
    have hsub : (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D ⊆ (S1.T t.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]
      exact (Set.subset_iUnion (fun m => (S1.t t.1).torusMap m '' modelPuncturedTorus4D) t.2.1).trans subset_union_right
    refine (((disjoint_iUnion_right.mpr fun i => (hAS1 i t.1).symm.mono_left hsub).union_right
      (disjoint_iUnion_right.mpr fun i => ?_)).union_right
      (disjoint_iUnion_right.mpr fun i => ((hTop_props i).2.2.2.2.2.2.2.2.2.2 t.1).symm.mono_left hsub)).union_right
      (hTor_clear_Zte t.1 t.2.1 t.2.2)
    obtain ⟨_, _, _, _, _, _, _, _, _, hStage, _, _, _⟩ := cdxSolUltra_receivingAnnulus_fullWallClear (R i.1) i.2
    exact ((hStage t.1).mono_left subset_union_left).symm.mono_left hsub
  -- 3. Pairwise-disjoint, locally-finite open neighborhoods `U_tor t ⊇ K_tor t`:
  let K_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D
  have hKtor_pw : Pairwise (Disjoint on K_tor) := fun t₁ t₂ hne => by
    by_cases hk : t₁.1 = t₂.1
    · rcases t₁ with ⟨k₁, j₁, hp₁⟩; rcases t₂ with ⟨k₂, j₂, hp₂⟩
      dsimp only at hk; subst hk
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact (S1.t k₁).htor_pw hj
    · refine (S1.stage1_pw hk).mono ?_ ?_
      · dsimp only; rw [S1.stage1_thickening_eq]
        exact (Set.subset_iUnion (fun m => (S1.t t₁.1).torusMap m '' modelPuncturedTorus4D) t₁.2.1).trans subset_union_right
      · dsimp only; rw [S1.stage1_thickening_eq]
        exact (Set.subset_iUnion (fun m => (S1.t t₂.1).torusMap m '' modelPuncturedTorus4D) t₂.2.1).trans subset_union_right
  have hKtor_lf : LocallyFinite K_tor := by
    intro x
    obtain ⟨U, hU, hfin⟩ := extra05E_stage1_thickening_lf S1 x
    have hfib : ∀ k : Qv.Q.S.κ, {t : SwarmV5.SwarmStage1ParPunctureIdx S1 | t.1 = k}.Finite := fun k => by
      let g : {t : SwarmV5.SwarmStage1ParPunctureIdx S1 // t.1 = k} → Fin (S1.C k).g :=
        fun t => t.2 ▸ t.1.2.1
      have hg_inj : Function.Injective g := by
        rintro ⟨⟨k₁, j₁, hp₁⟩, hk₁⟩ ⟨⟨k₂, j₂, hp₂⟩, hk₂⟩ hEq
        dsimp only at hk₁ hk₂
        subst hk₁; subst hk₂
        have hj : j₁ = j₂ := hEq
        subst hj; rfl
      exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)
    refine ⟨U, hU, (hfin.biUnion fun k _ => hfib k).subset ?_⟩
    rintro t ⟨y, hyK, hyU⟩
    refine mem_biUnion (x := t.1) ⟨y, ?_, hyU⟩ rfl
    dsimp only; rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyK⟩)
  have hKtor_cl (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsClosed (K_tor t) :=
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono ((S1.t t.1).htor_dom t.2.1))).isClosed
  let Z_oth (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M := ⋃ t' : {t' // t' ≠ t}, K_tor t'.1
  have hZoth_cl (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsClosed (Z_oth t) :=
    (hKtor_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun t' => hKtor_cl t'.1
  let d_sep (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (x : M) : ℝ :=
    if (Z_oth t).Nonempty then Metric.infDist x (Z_oth t) / 3 else 1
  let U_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set M :=
    (⋃ x ∈ K_tor t, Metric.ball x (d_sep t x)) ∩ (⋃ x ∈ K_tor t, r ⁻¹' Metric.ball (r x) 1)
  have hUtor_open (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsOpen (U_tor t) :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball.preimage P.continuous_r)
  have hKtor_sub_U (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : K_tor t ⊆ U_tor t := fun x hx => by
    have hdpos : 0 < d_sep t x := by
      dsimp only [d_sep]; split_ifs with hne
      · have hnot : x ∉ Z_oth t := by
          intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨t', ht'⟩, hy⟩
          exact Set.disjoint_left.mp (hKtor_pw ht'.symm) hx hy
        exact div_pos (((hZoth_cl t).notMem_iff_infDist_pos hne).mp hnot) (by norm_num)
      · exact zero_lt_one
    exact ⟨mem_biUnion hx (Metric.mem_ball_self hdpos), mem_biUnion hx (Metric.mem_ball_self zero_lt_one)⟩
  have hUtor_pw : Pairwise (Disjoint on U_tor) := fun t₁ t₂ hne => by
    change Disjoint _ _; rw [Set.disjoint_left]; rintro y ⟨hy1, _⟩ ⟨hy2, _⟩
    rcases mem_iUnion₂.mp hy1 with ⟨x₁, hx₁, hb₁⟩
    rcases mem_iUnion₂.mp hy2 with ⟨x₂, hx₂, hb₂⟩
    have hne1 : (Z_oth t₁).Nonempty := ⟨x₂, mem_iUnion.mpr ⟨⟨t₂, hne.symm⟩, hx₂⟩⟩
    have hne2 : (Z_oth t₂).Nonempty := ⟨x₁, mem_iUnion.mpr ⟨⟨t₁, hne⟩, hx₁⟩⟩
    have h1 : dist y x₁ < Metric.infDist x₁ (Z_oth t₁) / 3 := by simpa [d_sep, hne1] using Metric.mem_ball.mp hb₁
    have h2 : dist y x₂ < Metric.infDist x₂ (Z_oth t₂) / 3 := by simpa [d_sep, hne2] using Metric.mem_ball.mp hb₂
    have hi1 : Metric.infDist x₁ (Z_oth t₁) ≤ dist x₁ x₂ :=
      Metric.infDist_le_dist_of_mem (mem_iUnion.mpr ⟨⟨t₂, hne.symm⟩, hx₂⟩)
    have hi2 : Metric.infDist x₂ (Z_oth t₂) ≤ dist x₂ x₁ :=
      Metric.infDist_le_dist_of_mem (mem_iUnion.mpr ⟨⟨t₁, hne⟩, hx₁⟩)
    have htri := dist_triangle x₁ y x₂
    rw [dist_comm y x₁] at h1; rw [dist_comm x₂ x₁] at hi2
    linarith [dist_nonneg (x := x₁) (y := x₂)]
  have hUtor_lf : LocallyFinite U_tor := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hKtor_lf fun R_b =>
      ⟨R_b + 1, fun t y hy hR => ?_⟩
    rcases mem_iUnion₂.mp hy.2 with ⟨x, hxK, hball_r⟩
    have hd : |(r y).1 - (r x).1| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hball_r
    exact ⟨x, hxK, by linarith [(abs_lt.mp hd).1]⟩
  -- 4. Build per-flank `Euc4` bridges and combine compact `K_ang` per torus `t`:
  let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
  let a_tgt (i : J) : Euc 2 :=
    sub24Prot_chordToAngle (sub24Prot_collarQInv (b_q i) ((S1.C (torOf i).1).u (torOf i).2.1)
      ((S1.δ (torOf i).1).1 (torOf i).2.1) (a_exit i))
  have ha_tgt_b (i : J) : |a_tgt i 0| ≤ 7 / 16 ∧ |a_tgt i 1| < 3 / 4 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt i 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a_tgt i 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have hb := hball i (a_exit i) (Metric.mem_closedBall_self (hδo i).le)
    set q_t := sub24Prot_collarQInv (b_q i) ((S1.C (torOf i).1).u (torOf i).2.1)
      ((S1.δ (torOf i).1).1 (torOf i).2.1) (a_exit i)
    have hq_lt1 : ‖q_t‖ < 1 := hb.2.2.2.trans (by norm_num)
    have hcb := sub24Prot_04C_chordToAngle_bounds hq_lt1
    have hcoord_le : ∀ idx : Fin 2, |a_tgt i idx| ≤ 7 / 16 := fun idx => by
      have hqi : |q_t idx| < 1 / 4 + 1 / 1024 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_t idx).trans_lt hb.2.2.2
      have hq_abs : |q_t idx / 2| < 7 / 32 * (3 / 4) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsin_gt : |q_t idx / 2| < Real.sin (7 / 32) := by
        have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 32); linarith
      have hpi := Real.pi_gt_three
      have harc : |Real.arcsin (q_t idx / 2)| < 7 / 32 := by
        refine abs_lt.mpr ⟨?_, ?_⟩
        · have h1 := Real.arcsin_lt_arcsin (x := Real.sin (-(7 / 32))) (y := q_t idx / 2)
            (Real.neg_one_le_sin (-(7 / 32)))
            (by rw [Real.sin_neg]; linarith [(abs_lt.mp hsin_gt).1])
            (by linarith [(abs_lt.mp hq_abs).2])
          rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1
        · have h2 := Real.arcsin_lt_arcsin
            (by linarith [(abs_lt.mp hq_abs).1])
            (abs_lt.mp hsin_gt).2 (Real.sin_le_one _)
          rwa [Real.arcsin_sin (by linarith) (by linarith)] at h2
      have hval : a_tgt i idx = 2 * Real.arcsin (q_t idx / 2) := by
        fin_cases idx <;> rfl
      rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    refine ⟨hcoord_le 0, (hcoord_le 1).trans_lt (by norm_num), ?_⟩
    rw [hcb.2.2.1]; nlinarith only [hb.2.2.1]
  choose K_i q_max δ_max hKi_cpt hqm0 hδm0 hKi_good hBridge_euc using fun i : J =>
    swP1Wire02_exitRim_to_targetAngle_euc4 (isB i) (sgn i) (a_tgt i)
      (hγ_lt i) (hs_ne i) (hs_le i) (hstart_lo i) (hstart_hi i)
      (ha_tgt_b i).1 (ha_tgt_b i).2.1 (ha_tgt_b i).2.2
  have hFib_fin (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : {i : J | torOf i = t}.Finite :=
    ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (s2b_inTor_finite Sel t)).subset
      fun ⟨_, _⟩ hp => ⟨Set.mem_univ _, hp⟩
  let K_t (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : Set (Euc 2) :=
    ⋃ i ∈ {i : J | torOf i = t}, K_i i
  have hKt_cpt (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : IsCompact (K_t t) :=
    (hFib_fin t).isCompact_biUnion fun i _ => hKi_cpt i
  have hKt_good (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      ∀ a ∈ K_t t, |a 0| < Real.pi ∧ |a 1| < Real.pi ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl := fun a ha => by
    rcases mem_iUnion₂.mp ha with ⟨i, _, hai⟩; exact hKi_good i a hai
  have hKt_patch_clear (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint (((S1.t t.1).torusMap t.2.1 ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_t t ×ˢ Metric.closedBall (0 : Euc 2) 1))) (Z_glob ∪ (U_tor t)ᶜ) := by
    have hsub_Ktor : ((S1.t t.1).torusMap t.2.1 ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_t t ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆ K_tor t := by
      rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      exact ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)),
        ⟨((θ, φ), ⟨v, hv⟩), ⟨(hKt_good t a ha).2.2.1.le, trivial⟩,
          by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩, rfl⟩
    exact ((hTor_clear_Zglob t).union_right (disjoint_compl_right_iff_subset.mpr (hKtor_sub_U t))).mono_left hsub_Ktor
  choose V_tor ε_tor hV_open hV_sub hV_cd hV_bij hV_inj hεt0 hεt8 hIn_V hDisj_t using
    fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
      swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom (sep := sep) hFull hClear t.1 t.2.1 t.2.2
        (K_t t) (hKt_cpt t) (fun a ha => ⟨(hKt_good t a ha).1, (hKt_good t a ha).2.1⟩)
        (fun a ha => (hKt_good t a ha).2.2.1) (fun a ha => (hKt_good t a ha).2.2.2)
        (Z_glob ∪ (U_tor t)ᶜ) (hZglob_cl.union (hUtor_open t).isClosed_compl) (hKt_patch_clear t)
  -- Cap `ε_tor t` so every `δ_r` fits inside `min ((R_v - 1)/4) (δ_max i)` for all `i ∈ Fib t`:
  let ε_cap (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : ℝ :=
    if hne : {i : J | torOf i = t}.Nonempty then
      min (ε_tor t) ((hFib_fin t).toFinset.inf' ((Set.Finite.toFinset_nonempty _).mpr hne) δ_max)
    else ε_tor t
  have hεcap0 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : 0 < ε_cap t := by
    dsimp only [ε_cap]; split_ifs with hne
    · refine lt_min (hεt0 t) ?_
      rw [Finset.lt_inf'_iff]; intro i _; exact hδm0 i
    · exact hεt0 t
  have hεcap_le_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) : ε_cap t ≤ ε_tor t := by
    dsimp only [ε_cap]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hεcap_le_δ (i : J) : ε_cap (torOf i) ≤ δ_max i := by
    have hne : {i' : J | torOf i' = torOf i}.Nonempty := ⟨i, rfl⟩
    dsimp only [ε_cap]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans
      (Finset.inf'_le δ_max (show i ∈ (hFib_fin (torOf i)).toFinset from (Set.Finite.mem_toFinset _).mpr rfl))
  -- 5. Allocate globally pairwise-disjoint exterior radial bands via `SwMultiGlue_01A1`:
  obtain ⟨R_v, δ_r, hBand_props, hBand_pw⟩ :=
    swMultiGlue_actual_exterior_bands_global Sel ε_cap hεcap0
  -- 6. Build and lift every `B_shell i` through `(S1.t (torOf i).1).torusMap (torOf i).2.1 ∘ sub24Prot_torAngleChart`:
  have hδr_le_max (i : J) : δ_r i.2 i.1 ≤ min ((R_v i.2 i.1 - 1) / 4) (δ_max i) := by
    have hb := hBand_props i.2 i.1
    refine le_min hb.2.2.2 ?_
    have h1 : R_v i.2 i.1 + 2 * δ_r i.2 i.1 < 1 + ε_cap (torOf i) := hb.2.1.trans_le (min_le_right _ _)
    have h2 : ε_cap (torOf i) ≤ δ_max i := hεcap_le_δ i
    linarith [hb.1, hb.2.2.1]
  choose A_euc hAe_in hAe_out hAe_bd using fun i : J =>
    hBridge_euc i (hBand_props i.2 i.1).1 ((hBand_props i.2 i.1).2.1.trans_le (min_le_left _ _))
      (hBand_props i.2 i.1).2.2.1 (hδr_le_max i) (hδm0 i |> fun _ => hqm0 i) le_rfl
  have hAe_sub_V (i : J) : (A_euc i).F '' cdx25B_annulus ⊆ V_tor (torOf i) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ha, _, hvhi⟩ := hAe_bd i z hz
    have h1 : R_v i.2 i.1 + 2 * δ_r i.2 i.1 < 1 + ε_tor (torOf i) :=
      ((hBand_props i.2 i.1).2.1.trans_le (min_le_right _ _)).trans_le (by linarith [hεcap_le_tor (torOf i)])
    have hmem := hIn_V (torOf i) _ (mem_biUnion (show i ∈ {i' : J | torOf i' = torOf i} from rfl) ha)
      (euc4ToEuc2Prod ((A_euc i).F z)).2 (hvhi.trans h1.le)
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at hmem
  let B_shell (i : J) : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular (A_euc i) (hV_open (torOf i)) (hV_cd (torOf i)) (hV_bij (torOf i))
      (hV_inj (torOf i)) (hAe_sub_V i)
  have hB_in_shell (i : J) : (B_shell i).F '' cdx25B_annulus ⊆
      ((S1.t (torOf i).1).torusMap (torOf i).2.1 ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_t (torOf i) ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor (torOf i)})) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ha, hvlo, hvhi⟩ := hAe_bd i z hz
    have h1 : R_v i.2 i.1 + 2 * δ_r i.2 i.1 < 1 + ε_tor (torOf i) :=
      ((hBand_props i.2 i.1).2.1.trans_le (min_le_right _ _)).trans_le (by linarith [hεcap_le_tor (torOf i)])
    refine ⟨(A_euc i).F z, ⟨euc4ToEuc2Prod ((A_euc i).F z),
      ⟨mem_biUnion (show i ∈ {i' : J | torOf i' = torOf i} from rfl) ha,
       (hBand_props i.2 i.1).1.trans_le hvlo, hvhi.trans h1.le⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩, rfl⟩
  have hB_clear_all (i : J) := (hDisj_t (torOf i)).mono_left (hB_in_shell i)
  have hB_sub_U (i : J) : (B_shell i).F '' cdx25B_annulus ⊆ U_tor (torOf i) :=
    disjoint_compl_right_iff_subset.mp
      ((hB_clear_all i).mono_right (subset_union_right.trans subset_union_right))
  have hB_pw : Pairwise (Disjoint on fun i : J => (B_shell i).F '' cdx25B_annulus) := fun i₁ i₂ hne => by
    change Disjoint _ _
    by_cases ht : torOf i₁ = torOf i₂
    · rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hne_swap : (i₁.2, i₁.1) ≠ (i₂.2, i₂.1) := fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      have hdisj_band := hBand_pw i₁.2 i₁.1 i₂.2 i₂.1 ht hne_swap
      have hEq_cast : ((S1.t (torOf i₁).1).torusMap (torOf i₁).2.1 ∘ sub24Prot_torAngleChart) ((A_euc i₁).F z₁) =
          ((S1.t (torOf i₁).1).torusMap (torOf i₁).2.1 ∘ sub24Prot_torAngleChart) ((A_euc i₂).F z₂) := by
        have h1 : (B_shell i₁).F z₁ = (B_shell i₂).F z₂ := hEq.symm
        change ((S1.t (torOf i₁).1).torusMap (torOf i₁).2.1 ∘ sub24Prot_torAngleChart) ((A_euc i₁).F z₁) =
          ((S1.t (torOf i₂).1).torusMap (torOf i₂).2.1 ∘ sub24Prot_torAngleChart) ((A_euc i₂).F z₂) at h1
        exact h1.trans (congrFun (congrArg (fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
          (S1.t t.1).torusMap t.2.1 ∘ sub24Prot_torAngleChart) ht.symm) ((A_euc i₂).F z₂))
      have h2V : (A_euc i₂).F z₂ ∈ V_tor (torOf i₁) := by rw [ht]; exact hAe_sub_V i₂ ⟨z₂, hz₂, rfl⟩
      have hweq := hV_inj (torOf i₁) (hAe_sub_V i₁ ⟨z₁, hz₁, rfl⟩) h2V hEq_cast
      have h1 := (hAe_bd i₁ z₁ hz₁).2
      have h2 := (hAe_bd i₂ z₂ hz₂).2
      rw [hweq] at h1
      exact Set.disjoint_left.mp hdisj_band ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩
    · exact (hUtor_pw ht).mono (hB_sub_U i₁) (hB_sub_U i₂)
  have hB_lf : LocallyFinite (fun i : J => (B_shell i).F '' cdx25B_annulus) := fun x => by
    obtain ⟨U, hU, hfin⟩ := hUtor_lf x
    refine ⟨U, hU, (hfin.biUnion fun t _ => hFib_fin t).subset ?_⟩
    rintro i ⟨y, hyB, hyU⟩
    exact mem_biUnion (x := torOf i) ⟨y, hB_sub_U i hyB, hyU⟩ rfl
  refine ⟨R, CA_ext, CB_ext, A_ext, B_shell, hB_pw, hB_lf, hA_pw, hA_lf,
    fun i j => (hB_clear_all i).mono_right ((Set.subset_iUnion (fun l => (A_ext l).F '' cdx25B_annulus) j).trans
      (((subset_union_left.trans subset_union_left).trans subset_union_left).trans
        (subset_union_left.trans subset_union_right))),
    hR_pw, hR_lf, hTop_lf,
    fun i => ⟨(hTop_props i).1, (hTop_props i).2.1, (hTop_props i).2.2.1, (hTop_props i).2.2.2.1,
      (hTop_props i).2.2.2.2.1, (hTop_props i).2.2.2.2.2.2.2.2.2.2⟩, fun i => ?_⟩
  refine ⟨z_p i, b_q i, a_exit i, δ_out i, ρ_pole i, R_lo i, R_hi i, R_v i.2 i.1, δ_r i.2 i.1, q_max i,
    hpole i, hδo i, hρp0 i, hρple i, hRlo i, hRlh i, hRhi i,
    (hBand_props i.2 i.1).1, (hBand_props i.2 i.1).2.1.trans_le (min_le_left _ _),
    (hBand_props i.2 i.1).2.2.1, hqm0 i, hAin i, hAout i,
    fun q => by change (S1.t (torOf i).1).torusMap (torOf i).2.1 (sub24Prot_torAngleChart ((A_euc i).F _)) = _; rw [hAe_in i q],
    fun q => by change (S1.t (torOf i).1).torusMap (torOf i).2.1 (sub24Prot_torAngleChart ((A_euc i).F _)) = _; rw [hAe_out i q],
    (hB_clear_all i).mono_right (subset_union_right.trans subset_union_left),
    fun m => (hB_clear_all i).mono_right ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) m).trans
      (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_left)),
    ?_,
    fun j' => (hB_clear_all i).mono_right ((Set.subset_iUnion D_thin j').trans
      (((subset_union_right.trans subset_union_left).trans subset_union_left).trans
        (subset_union_left.trans subset_union_right))),
    fun j' => (hB_clear_all i).mono_right ((Set.subset_iUnion TopFull j').trans
      ((subset_union_right.trans subset_union_left).trans (subset_union_left.trans subset_union_right))),
    hAwall i, hAS1 i, hAdthin i, hAtop i⟩
  refine (hB_clear_all i).mono_right ?_
  rintro x ((hW | hM1) | hZ)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
  · exact Or.inl (Or.inl (Or.inr hM1))
  · exact Or.inr (Or.inl (Or.inr hZ))

end GlobalSimultaneousBridges

#print axioms swP1Wire02_goodTheta_of_mem_Icc
#print axioms swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom
#print axioms swP1Wire02_straightSlide_euc4
#print axioms swP1Wire02_polygonal_angleSlide_euc4
#print axioms swP1Wire02_exitRim_to_targetAngle_euc4
#print axioms swP1Wire02_simultaneous_twoFlank_shellBridges_with_posGenus03

end Poincare4DModern.Core
