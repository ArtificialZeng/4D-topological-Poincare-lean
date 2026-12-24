/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_06_BPartnerActualTorusFingerAndExitRims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_08_CombinedABBranchBaseCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Simultaneous Shrunk B-Partner (`isB = true`) Docks & Exit Rims (`SwV3BGlue_07`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_07_SimultaneousParBShrinkAndAllCrossingsDocks4D`)

Exact B-partner (`isB = true`) twin of `SwAlphaBody_08` built on compiled `SwV3BGlue_06`:
1. **`swV3BGlue07_torusWedgeB_disjoint_wedgeA`**: Every B-partner wedge `swV3BGlue07TorusWedgeB`
   (`t_B ∈ [-5/4, -3/4]`, `lam_B ≤ 1`) is **unconditionally disjoint** from every A-partner wedge
   `swAlphaBody08TorusWedgeA` even on the **exact same** Stage-1 `.parallelTorus` handle `(k, j)`
   (via opposite signs of `(torusThickInvPhi w) 0`: `cos(t_B + z₀) > 0` vs `-cos(z₁) < -1/2 < 0`).
2. **`swV3BGlue07_torusDockB_shrink_and_twoHitFinger`**: Composes `SwV3BGlue_06`'s B-partner chart
   with angular scaling `lam ∈ (0, 1]` and secondary radial squeeze `ρ_ex`, shrinking the full 4D
   docking box `Φ_sub '' U_sub`, lifted 2-hit finger push `Φ_pushB`, and both literal `#235` exit
   rims `(A_plus, A_minus)` into **any** prescribed open `W_open ⊇ swV3BGlue07TorusWedgeB` while
   preserving regularity (`ContMDiffOn`, `Bijective fderiv`, `InjOn`), the exact `basisB` docking
   point, full-4D-normal-fiber plateau push, **ZERO `v6StepDKbB Qv` hits on the entire pushed 4D
   sheet and both `#235` exit rims**, and exact `#235` inner + outer rim formulas.
3. **`swV3BGlue07_simultaneous_parB_givenAngles_twoHitFinger_and_exitRims`**: Accepts **any**
   caller-supplied separated `(t_p, lam)` in `[-5/4, -3/4]` (matching `Sub24Seal_10` & `SwM1Donor_06`
   verbatim!) and emits globally pairwise-disjoint, locally finite shrunk B-partner docks, 2-hit
   finger pushes, and `2n` `#235` exit rims inside arbitrary open `W_req p`.
4. **`swV3BGlue07_simultaneous_parB_angularSeparated_twoHitFinger_and_exitRims`**: Default geometric
   angular separation in `[-5/4, -3/4]` mirroring `SwAlphaBody_08` across any finite-per-torus `J_B`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section BPartnerSimultaneousSeparation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Compact B-partner (`isB = true`) wedge on `(S1.t k).torusMap j` centered at `φ`-angle `t_p`
with angular half-width `lam / 4`. -/
def swV3BGlue07TorusWedgeB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (t_p lam : ℝ) : Set M :=
  (S1.t k).torusMap j ''
    (swV3BGlue06TorusDockBModel t_p ''
      {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1})

private lemma swV3BGlue07_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma swV3BGlue07_euc4Snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma swV3BGlue07_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring

private lemma swV3BGlue07_rotAngle2D_torusBaseE0_injOn :
    Set.InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro a ha b hb hEq
  have h1 := congrArg (fun u : Euc 2 => u 1) hEq
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_one, mul_zero, add_zero] at h1
  exact Real.strictMonoOn_sin.injOn ha hb h1

private lemma swV3BGlue07_contDiff_dockBModel (t_p : ℝ) :
    ContDiff ℝ ∞ (swV3BGlue06TorusDockBModel t_p) := by
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot : ∀ (α : Euc4 → ℝ) (u₀ : Euc 2), ContDiff ℝ ∞ α →
      ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) u₀) := fun α u₀ hα => by
    have hEq : (fun z : Euc4 => rotAngle2D (α z) u₀) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
            Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1] := by
      funext z; ext i; fin_cases i <;> rfl
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub
            ((Real.contDiff_sin.comp hα).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add
            ((Real.contDiff_cos.comp hα).mul contDiff_const))
  have hth := hrot (fun z => swV3BGlue06ThetaAng (z 1)) torusAntiE0
    (contDiff_const.add (contDiff_const.mul (hcoord 1)))
  have hph := hrot (fun z => t_p + z 0) torusBaseE0 (contDiff_const.add (hcoord 0))
  have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact (hcoord 2).neg; exact hcoord 3)
  unfold swV3BGlue06TorusDockBModel torusThickMap
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv))).smul hth).prodMk
     ((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv))).smul hph))

private lemma swV3BGlue07_wedgeB_sub_model {t_p lam : ℝ}
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) (hlam1 : lam ≤ 1) :
    swV3BGlue06TorusDockBModel t_p ''
        {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆
      modelPuncturedTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z 2), z 3], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, swV3BGlue07_euc4Snd_norm_sq]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2), norm_nonneg (euc4SndCLM z), hz.2.2]⟩
  refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
  have ht_lo : -(3 / 2 : ℝ) ≤ t_p + z 0 := by linarith [(abs_le.mp hz.1).1]
  have ht_hi : t_p + z 0 ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hz.1).2]
  have hsin_le : Real.sin (t_p + z 0) ≤ -Real.sin (1 / 2) := by
    rw [← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
  have hsin_lb : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
  have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
  rw [Fin.sum_univ_two] at hsq
  have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p + z 0) := by simp [φ, rotAngle2D, torusBaseE0]
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖, sq_nonneg (((φ : Euc 2) - torusBaseE0) 0)]

private lemma swV3BGlue07_isCompact_wedgeB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {t_p lam : ℝ}
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) (hlam1 : lam ≤ 1) :
    IsCompact (swV3BGlue07TorusWedgeB Qv hLift S1 k j t_p lam) := by
  let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK0_cl : IsClosed K0 :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hK0_cpt : IsCompact K0 := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swV3BGlue07_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  exact (hK0_cpt.image (swV3BGlue07_contDiff_dockBModel t_p).continuous).image_of_continuousOn
    (((S1.t k).htor_cd j).continuousOn.mono
      ((swV3BGlue07_wedgeB_sub_model htp_lo htp_hi hlam1).trans ((S1.t k).htor_dom j)))

/-- **Automatic A/B Wedge Disjointness on the Same Stage-1 Torus (`swV3BGlue07_torusWedgeB_disjoint_wedgeA`)**:
Every B-partner wedge (`t_B ∈ [-5/4, -3/4]`, `lam_B ≤ 1`) has `(torusThickInvPhi w) 0 = cos(t_B + z₀) > 0`,
whereas every A-partner wedge (`SwAlphaBody_08`) has `(torusThickInvPhi w) 0 = -cos(z₁) < -1/2 < 0`. -/
theorem swV3BGlue07_torusWedgeB_disjoint_wedgeA
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {t_B lam_B : ℝ} (htB_lo : -(5 / 4 : ℝ) ≤ t_B) (htB_hi : t_B ≤ -(3 / 4 : ℝ)) (hlamB1 : lam_B ≤ 1)
    (t_A lam_A : ℝ) :
    Disjoint (swV3BGlue07TorusWedgeB Qv hLift S1 k j t_B lam_B)
      (swAlphaBody08TorusWedgeA Qv hLift S1 k j t_A lam_A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨zB, hzB, rfl⟩, rfl⟩ ⟨_, ⟨zA, hzA, rfl⟩, hEq⟩
  have hA_mem : swAlphaBody07TorusDockAModel t_A zA ∈ modelPuncturedTorus4D := by
    let θ : BoundaryS1 := ⟨rotAngle2D (t_A + zA 0) torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (zA 1) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let v : ClosedD2 := ⟨euc4SndCLM zA, mem_closedBall_zero_iff.mpr hzA.2.2⟩
    refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have hcos : (1 / 2 : ℝ) < Real.cos (zA 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := zA 1)
      have h2 : (zA 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (zA 1), hzA.2.1]
      linarith
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (zA 1) - 1 := by
      simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖, sq_nonneg (((φ : Euc 2) - torusBaseE0) 1)]
  have hmod := (S1.t k).htor_inj j
    (swV3BGlue07_wedgeB_sub_model htB_lo htB_hi hlamB1 ⟨zB, hzB, rfl⟩) hA_mem hEq.symm
  let vB : Euc 2 := WithLp.toLp 2 ![-(zB 2), zB 3]
  have hvB0 : |vB 0| < 2 := by
    change |-(zB 2)| < 2; rw [abs_neg]
    exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zB) (0 : Fin 2)).trans hzB.2.2).trans_lt (by norm_num)
  have hvB1 : |vB 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zB) (1 : Fin 2)).trans hzB.2.2).trans_lt (by norm_num)
  have hvA0 : |euc4SndCLM zA 0| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zA) (0 : Fin 2)).trans hzA.2.2).trans_lt (by norm_num)
  have hvA1 : |euc4SndCLM zA 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM zA) (1 : Fin 2)).trans hzA.2.2).trans_lt (by norm_num)
  have hθBn : ‖rotAngle2D (swV3BGlue06ThetaAng (zB 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφBn : ‖rotAngle2D (t_B + zB 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hθAn : ‖rotAngle2D (t_A + zA 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hφAn : ‖rotAngle2D (zA 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  obtain ⟨_, hφB, _, _⟩ := torusThickInv_leftInverse_open hθBn hφBn hvB0 hvB1
  obtain ⟨_, hφA, _, _⟩ := torusThickInv_leftInverse_open hθAn hφAn hvA0 hvA1
  have hφEq : rotAngle2D (t_B + zB 0) torusBaseE0 = rotAngle2D (zA 1) torusAntiE0 := by
    have h := congrArg torusThickInvPhi hmod
    dsimp only [swV3BGlue06TorusDockBModel, swAlphaBody07TorusDockAModel] at h
    rwa [hφB, hφA] at h
  have h0Eq : Real.cos (t_B + zB 0) = -Real.cos (zA 1) := by
    have h := congrArg (fun u : Euc 2 => u 0) hφEq
    simpa [rotAngle2D, torusBaseE0, torusAntiE0] using h
  have hcosB : 0 < Real.cos (t_B + zB 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).1],
      by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).2]⟩
  have hcosA : (1 / 2 : ℝ) < Real.cos (zA 1) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := zA 1)
    have h2 : (zA 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (zA 1), hzA.2.1]
    linarith
  linarith

/-- **Shrunk Angular-Wedge B-Partner (`isB = true`) Torus Docking Chart + 2-Hit Finger + Two `#235` Exit Rims**:
Exact B-partner twin of `SwAlphaBody_08.swAlphaBody08_torusDockA_shrink_and_twoHitFinger`, additionally
exporting chart regularity (`ContMDiffOn`, `Bijective fderiv`, `InjOn`) and the exact `basisB` docking
point (`Φ_sub !₂[0, 57/200, 1, 0]`) for zero-impedance consumption by `SwMultiGlue_04/05`! -/
theorem swV3BGlue07_torusDockB_shrink_and_twoHitFinger
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {t_p lam : ℝ} (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {W_open : Set M} (hW_open : IsOpen W_open)
    (hW_sub : swV3BGlue07TorusWedgeB Qv hLift S1 k j t_p lam ⊆ W_open) :
    let φ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let θ_plus : ℝ := swV3BGlue06ThetaAng (1 / 2 + 1 / 64) - Real.pi
    let θ_minus : ℝ := swV3BGlue06ThetaAng (-(1 / 2) - 1 / 64) + Real.pi
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
    ∃ (c_tot R_v'' δ_r'' : ℝ) (Φ_sub : Euc4 → M) (Φ_pushB : SmoothDiffeo4D M)
      (A_plus A_minus : Cdx25B2RegularAnnulus M),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧
      1 < R_v'' ∧ R_v'' < 9 / 8 ∧ 0 < δ_r'' ∧ δ_r'' ≤ (R_v'' - 1) / 4 ∧
      (-Real.pi + 3 / 8 ≤ θ_plus ∧ θ_plus ≤ 7 / 16) ∧
      (-Real.pi + 3 / 8 ≤ θ_minus ∧ θ_minus ≤ 7 / 16) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub ∧
      (∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z)) ∧
      Set.InjOn Φ_sub U_sub ∧
      Φ_sub '' U_sub ⊆ W_open ∧
      (∀ z ∈ U_sub, Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      Φ_sub (WithLp.toLp 2 ![0, 57 / 200, 1, 0]) =
        (S1.t k).torusMap j (torusThickMap torusAntiE0 φ_p.1 (WithLp.toLp 2 ![-1, 0])) ∧
      (∀ x : M, x ∉ Φ_sub '' B_supp → Φ_pushB x = x) ∧
      MapsTo Φ_pushB (Φ_sub '' B_supp) (Φ_sub '' B_supp) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB (Φ_sub (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) =
          Φ_sub (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂])) ∧
      (∀ s₁ s₂ dv v₂ : ℝ, |s₁| ≤ 1 / 16 → |s₂| < 11 / 16 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB (Φ_sub (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ s₂ v₂ : ℝ, |s₂| < 11 / 16 → |v₂| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        Φ_pushB (Φ_sub (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
          (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
        Φ_pushB (Φ_sub (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      (∀ q : attachingRegion,
        A_plus.F (handleToEuc4 q.1) =
          Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, 1 / 2 + (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (handleToEuc4 q.1) =
          Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, -(1 / 2) - (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D θ_plus torusBaseE0)
            (rotAngle2D ((lam / 32) * q.1.2.1 0) φ_p.1)
            ((R_v'' + δ_r'' * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D θ_minus torusBaseE0)
            (rotAngle2D ((lam / 32) * q.1.2.1 0) φ_p.1)
            ((R_v'' + δ_r'' * q.1.2.1 1) • q.1.1.1))) := by
  intro φ_p θ_plus θ_minus U_sub B_supp
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, _, _,
      hΦ_cd, hΦ_bij, hΦ_inj, hMod_iff, hWall_clear⟩ :=
    swV3BGlue06_torusDockB_chart_and_wallClear Qv hLift hCorner_pw S1 hKind hExt k j l sgn hk htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ (swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq)
  -- Step 1: Compact-tube secondary radial squeeze `ρ_ex` + angular scaling `lam` into `W_open`.
  let K_w : Set Euc4 := {z : Euc4 | |z 0| ≤ lam * (3 / 16) ∧ |z 1| ≤ 11 / 16 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKw_cl : IsClosed K_w :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKw_cpt : IsCompact K_w := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKw_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swV3BGlue07_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  let U_preW : Set Euc4 := U_box ∩ Φ_sq ⁻¹' W_open
  have hUpreW_open : IsOpen U_preW := hΦ_cd.continuousOn.isOpen_inter_preimage hUbox_open hW_open
  have hKw_sub : K_w ⊆ U_preW := fun z hz => by
    refine ⟨⟨by nlinarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    apply hW_sub
    refine ⟨swV3BGlue06TorusDockBModel t_p (Ψ_sq z), ⟨Ψ_sq z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
    · change |z 0| ≤ lam / 4; nlinarith [hz.1]
    · change |z 1| ≤ 3 / 4; linarith [hz.2.1]
    · have hs : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hs]; exact (hρ_le1 _).mpr hz.2.2
  obtain ⟨δ_w, hδw0, hδw_sub⟩ := hKw_cpt.exists_thickening_subset_open hUpreW_open hKw_sub
  let c_ex : ℝ := min (δ_w / 2) (1 / 2)
  have hcex0 : 0 < c_ex := lt_min (half_pos hδw0) (by norm_num)
  have hcex_lt1 : c_ex < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcex_lt_δ : c_ex < δ_w := (min_le_left _ _).trans_lt (half_lt_self hδw0)
  obtain ⟨ρ_ex, _, _, hρex_lin, hρex_le1, hρex_lt2⟩ := swAlphaBody07_radialSqueeze2D hcex0 hcex_lt1
  have hUsub_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let Ψ_ex : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam * z 0, z 1], ρ_ex.toEquiv (euc4SndCLM z))
  let Ψ_ex_inv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam⁻¹ * w 0, w 1], ρ_ex.toEquiv.symm (euc4SndCLM w))
  let Φ_sub : Euc4 → M := Φ_sq ∘ Ψ_ex
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΨex_cd : ContDiff ℝ ∞ Ψ_ex :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const.mul (hcoord 0); exact hcoord 1)).prodMk
        (ρ_ex.contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨex_inv_cd : ContDiff ℝ ∞ Ψ_ex_inv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const.mul (hcoord 0); exact hcoord 1)).prodMk
        (ρ_ex.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hΨex_left : Function.LeftInverse Ψ_ex_inv Ψ_ex := fun z => by
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have h0 : Ψ_ex z 0 = lam * z 0 := rfl; have h1 : Ψ_ex z 1 = z 1 := rfl
    dsimp only [Ψ_ex_inv]; rw [hs, h0, h1, ρ_ex.toEquiv.symm_apply_apply, inv_mul_cancel_left₀ hlam0.ne']
    ext i; fin_cases i <;> rfl
  have hΨex_inj : Function.Injective Ψ_ex := hΨex_left.injective
  have hΨex_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ_ex z) := fun z => by
    have hcomp : fderiv ℝ Ψ_ex_inv (Ψ_ex z) ∘L fderiv ℝ Ψ_ex z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hΨex_inv_cd.differentiable (by simp) _) (hΨex_cd.differentiable (by simp) z),
        show Ψ_ex_inv ∘ Ψ_ex = id from funext hΨex_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_ex z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨex_in : ∀ z ∈ U_sub, Ψ_ex z ∈ U_preW := fun z hz => by
    have h0 : |Ψ_ex z 0| ≤ lam * (3 / 16) := by
      change |lam * z 0| ≤ lam * (3 / 16)
      rw [abs_mul, abs_of_pos hlam0]; exact mul_le_mul_of_nonneg_left hz.1.le hlam0.le
    have h1 : |Ψ_ex z 1| ≤ 11 / 16 := hz.2.1.le
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have hvn : ‖euc4SndCLM (Ψ_ex z)‖ < 1 + c_ex := by rw [hs]; exact hρex_lt2 _ hz.2.2
    apply hδw_sub; rw [Metric.mem_thickening_iff]
    by_cases hle1 : ‖euc4SndCLM (Ψ_ex z)‖ ≤ 1
    · exact ⟨Ψ_ex z, ⟨h0, h1, hle1⟩, by simpa using hδw0⟩
    · have hgt1 : 1 < ‖euc4SndCLM (Ψ_ex z)‖ := not_le.mp hle1
      have hpos : 0 < ‖euc4SndCLM (Ψ_ex z)‖ := by linarith
      let w0 : Euc 2 := ‖euc4SndCLM (Ψ_ex z)‖⁻¹ • euc4SndCLM (Ψ_ex z)
      have hw0_n : ‖w0‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
      let z_proj : Euc4 := euc2ProdToEuc4 (euc4FstCLM (Ψ_ex z), w0)
      have hzproj_K : z_proj ∈ K_w :=
        ⟨h0, h1, by rw [show euc4SndCLM z_proj = w0 by ext i; fin_cases i <;> rfl, hw0_n]⟩
      have hdist : dist (Ψ_ex z) z_proj = ‖euc4SndCLM (Ψ_ex z)‖ - 1 := by
        rw [dist_eq_norm]
        have hdiff : Ψ_ex z - z_proj =
            euc2ProdToEuc4 (0, (1 - ‖euc4SndCLM (Ψ_ex z)‖⁻¹) • euc4SndCLM (Ψ_ex z)) := by
          ext i; fin_cases i <;>
            simp [z_proj, w0, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sub_smul]
        rw [hdiff]
        have hn_euc : ∀ v : Euc 2, ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := fun v => by
          have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
        rw [hn_euc, norm_smul, Real.norm_of_nonneg (by
          have : ‖euc4SndCLM (Ψ_ex z)‖⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hgt1; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      exact ⟨z_proj, hzproj_K, by rw [hdist]; linarith⟩
  obtain ⟨_, hSub_cd, hSub_bij⟩ :=
    cdx25B2_precomp_regular hUsub_open hUbox_open hΦ_cd hΦ_bij hΨex_cd.contDiffOn (fun z _ => hΨex_bij z)
  have hSub_sub_inter : U_sub ⊆ U_sub ∩ Ψ_ex ⁻¹' U_box := fun z hz => ⟨hz, (hΨex_in z hz).1⟩
  have hΦsub_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub := hSub_cd.mono hSub_sub_inter
  have hΦsub_bij : ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z) :=
    fun z hz => hSub_bij z (hSub_sub_inter hz)
  have hΦsub_inj : Set.InjOn Φ_sub U_sub := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΨex_inj (hΦ_inj (hΨex_in z₁ hz₁).1 (hΨex_in z₂ hz₂).1 hEq)
  have hΦsub_W : Φ_sub '' U_sub ⊆ W_open := by rintro _ ⟨z, hz, rfl⟩; exact (hΨex_in z hz).2
  have hΦsub_mod : ∀ z ∈ U_sub,
      Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := fun z hz => by
    change Φ_sq (Ψ_ex z) ∈ _ ↔ _
    rw [hMod_iff (Ψ_ex z) (hΨex_in z hz).1,
      show euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) by ext i; fin_cases i <;> rfl, hρex_le1]
  -- Preserve wall-clearance verbatim under `Ψ_ex` (`Ψ_ex z 1 = z 1`, radial squeeze shrinks `|z 3|`).
  have hΦsub_wall : ∀ z ∈ U_sub,
      (3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2) →
      Φ_sub z ∉ v6StepDKbB Qv := by
    intro z hz hcase
    apply hWall_clear (Ψ_ex z) (hΨex_in z hz).1
    rcases hcase with hfl | ⟨hgt1, hz3⟩
    · exact Or.inl hfl
    · right
      have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      refine ⟨by rw [hs]; exact lt_of_not_ge fun h => not_le.mpr hgt1 ((hρex_le1 _).mp h), ?_⟩
      have hv_ne0 : ‖euc4SndCLM z‖ ≠ 0 := by linarith
      let u_hat : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
      have hu_n : ‖u_hat‖ = 1 := by
        dsimp only [u_hat]; rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_cancel₀ hv_ne0]
      have hvec : euc4SndCLM z = ‖euc4SndCLM z‖ • u_hat := by
        dsimp only [u_hat]; rw [smul_smul, mul_inv_cancel₀ hv_ne0, one_smul]
      have hρ_eq : ρ_ex.toEquiv (euc4SndCLM z) = (1 + c_ex * (‖euc4SndCLM z‖ - 1)) • u_hat := by
        conv_lhs => rw [hvec]; exact hρex_lin ‖euc4SndCLM z‖ u_hat (by linarith) hu_n
      change |(ρ_ex.toEquiv (euc4SndCLM z)) 1| ≤ 1 / 2
      rw [hρ_eq]; dsimp only [u_hat]; simp only [PiLp.smul_apply, smul_eq_mul]
      have hfac : 0 ≤ (1 + c_ex * (‖euc4SndCLM z‖ - 1)) * ‖euc4SndCLM z‖⁻¹ ∧
          (1 + c_ex * (‖euc4SndCLM z‖ - 1)) * ‖euc4SndCLM z‖⁻¹ ≤ 1 := by
        refine ⟨by positivity, ?_⟩
        rw [← div_eq_mul_inv, div_le_one (by linarith)]; nlinarith
      rw [← mul_assoc, abs_mul, abs_of_nonneg hfac.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hfac.2).trans hz3
  -- Step 2: Lift flank-safe 2-hit finger diffeo + BOTH `#235` quarter-bend exit rims through `Φ_sub`.
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm, hΦe_fix, hΦe_flP, hΦe_flN, hΦe_mid, _, _, hΦe_out⟩ :=
    swV3BGlue06_model2HitFinger_flankSafe
  let K_supp : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 5 / 8 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 9 / 8}
  have hBsupp_open : IsOpen B_supp :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_cl : IsClosed K_supp :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_sub : K_supp ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq := swV3BGlue07_euc4Snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hKsupp_cpt : IsCompact K_supp := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKsupp_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swV3BGlue07_euc4_norm_sq_split z
    have hsq2 := swV3BGlue07_euc4Snd_norm_sq z
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  let g_euc : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm⟩
  have hg_fix : ∀ z : Euc4, z ∉ B_supp → g_euc.toEquiv z = z := fun z hz => by
    apply (hΦe_fix z _).1; by_contra hnot; push Not at hnot; exact hz hnot
  obtain ⟨Φ_pushB, hPush_on_K, hPush_fix, hPush_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hUsub_open hBsupp_open hKsupp_cpt
      (fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩) hKsupp_sub
      hΦsub_cd hΦsub_bij hΦsub_inj g_euc hg_fix
  obtain ⟨Ap_euc, _, hAp_in_f, hAp_out_f, hAp_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Am_euc, _, hAm_in_f, hAm_out_f, hAm_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (-(1 / 2)) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let reflU : Euc4 ≃L[ℝ] Euc4 :=
    { toFun := fun z => euc2ProdToEuc4 (tgReflX2D false (euc4FstCLM z), euc4SndCLM z)
      invFun := fun z => euc2ProdToEuc4 (tgReflX2D false (euc4FstCLM z), euc4SndCLM z)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [tgReflX2D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]; try ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [tgReflX2D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      left_inv := fun z => by ext i; fin_cases i <;> simp [tgReflX2D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      right_inv := fun z => by ext i; fin_cases i <;> simp [tgReflX2D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod]
      continuous_toFun := euc2ProdToEuc4CLM.continuous.comp
        (((tgReflX2D false).continuous.comp euc4FstCLM.continuous).prodMk euc4SndCLM.continuous)
      continuous_invFun := euc2ProdToEuc4CLM.continuous.comp
        (((tgReflX2D false).continuous.comp euc4FstCLM.continuous).prodMk euc4SndCLM.continuous) }
  have hrefl_ann (z : Euc4) (hz : z ∈ cdx25B_annulus) : reflU z ∈ cdx25B_annulus := by
    have h1 : euc4ToEuc2Prod (reflU z) = (tgReflX2D false (euc4FstCLM z), euc4SndCLM z) := by
      ext i <;> (fin_cases i <;> rfl)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, tgReflX2D_norm]; exact hz.1
    · rw [h1, tgReflX2D_norm]; exact hz.2.1
    · rw [h1]; exact hz.2.2
  have liftQ : ∀ (A_e : Cdx25B2RegularAnnulus Euc4),
      (∀ z ∈ cdx25B_annulus, A_e.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (A_e.F z)‖ ∧
        3 / 8 ≤ |(A_e.F z) 1| ∧ |(A_e.F z) 1| ≤ 5 / 8) →
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z ∈ cdx25B_annulus, A_M.F z = Φ_sub (A_e.F (reflU z))) ∧
        A_M.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
        Disjoint (A_M.F '' cdx25B_annulus) ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
        Disjoint (A_M.F '' cdx25B_annulus) (v6StepDKbB Qv) := by
    intro A_e hAe
    obtain ⟨hW1_o, hC1_cd, hC1_bij⟩ := cdx25B2_precomp_regular A_e.hU hUsub_open hΦsub_cd hΦsub_bij
      (contMDiffOn_iff_contDiffOn.mp A_e.hcd) (fun z hz => by simpa [chartAt_self_eq] using A_e.hbij z hz)
    obtain ⟨hW2_o, hC2_cd, hC2_bij⟩ := cdx25B2_precomp_regular isOpen_univ hW1_o hC1_cd hC1_bij
      reflU.contDiff.contDiffOn (fun z _ => by rw [reflU.fderiv]; exact reflU.bijective)
    refine ⟨⟨Set.univ ∩ reflU ⁻¹' (A_e.U ∩ A_e.F ⁻¹' U_sub), (Φ_sub ∘ A_e.F) ∘ reflU, hW2_o,
      fun z hz => ⟨trivial, A_e.hSub (hrefl_ann z hz), (hAe _ (hrefl_ann z hz)).1⟩, hC2_cd, hC2_bij,
      fun z₁ hz₁ z₂ hz₂ hEq => reflU.injective (A_e.hinj (hrefl_ann z₁ hz₁) (hrefl_ann z₂ hz₂)
        (hΦsub_inj (hAe _ (hrefl_ann z₁ hz₁)).1 (hAe _ (hrefl_ann z₂ hz₂)).1 hEq))⟩,
      fun _ _ => rfl, by rintro _ ⟨z, hz, rfl⟩; exact ⟨A_e.F (reflU z), (hAe _ (hrefl_ann z hz)).1, rfl⟩,
      Set.disjoint_left.mpr (by
        rintro _ ⟨z, hz, rfl⟩ hmod
        linarith [(hΦsub_mod _ (hAe _ (hrefl_ann z hz)).1).mp hmod, (hAe _ (hrefl_ann z hz)).2.1]),
      Set.disjoint_left.mpr (by
        rintro _ ⟨z, hz, rfl⟩ hkb
        exact hΦsub_wall _ (hAe _ (hrefl_ann z hz)).1 (Or.inl (hAe _ (hrefl_ann z hz)).2.2) hkb)⟩
  have hAp_in : ∀ z ∈ cdx25B_annulus, Ap_euc.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (Ap_euc.F z)‖ ∧
      3 / 8 ≤ |(Ap_euc.F z) 1| ∧ |(Ap_euc.F z) 1| ≤ 5 / 8 := by
    intro z hz; obtain ⟨h0, h1, hlo, hhi⟩ := hAp_bds z hz
    have hab := abs_le.mp h1
    refine ⟨⟨by linarith, by rw [abs_lt]; constructor <;> linarith, by linarith⟩, by linarith,
      by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith⟩
  have hAm_in : ∀ z ∈ cdx25B_annulus, Am_euc.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (Am_euc.F z)‖ ∧
      3 / 8 ≤ |(Am_euc.F z) 1| ∧ |(Am_euc.F z) 1| ≤ 5 / 8 := by
    intro z hz; obtain ⟨h0, h1, hlo, hhi⟩ := hAm_bds z hz
    have hab := abs_le.mp h1
    refine ⟨⟨by linarith, by rw [abs_lt]; constructor <;> linarith, by linarith⟩, by linarith,
      by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
  obtain ⟨A_plus, hApM_eq, hApM_sub, hApM_disjT, hApM_disjB⟩ := liftQ Ap_euc hAp_in
  obtain ⟨A_minus, hAmM_eq, hAmM_sub, hAmM_disjT, hAmM_disjB⟩ := liftQ Am_euc hAm_in
  let c_tot : ℝ := c_sq * c_ex
  let R_v'' : ℝ := 1 + c_tot * (67 / 64 - 1)
  let δ_r'' : ℝ := c_tot * (1 / 256)
  have hctot0 : 0 < c_tot := mul_pos hcsq0 hcex0
  have hctot16 : c_tot ≤ 1 / 16 := by dsimp only [c_tot]; nlinarith
  have hEval (s₁ s₂ r_v : ℝ) (u : Euc 2) (hr : 3 / 4 ≤ r_v) (hu : ‖u‖ = 1) :
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) φ_p.1)
          ((1 + c_tot * (r_v - 1)) • u)) := by
    change (S1.t k).torusMap j (torusThickMap _ _ _) = _
    congr 1
    have hsnd0 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)) =
        r_v • tgReflX2D false u := by ext i; fin_cases i <;> rfl
    have hρex_v : ρ_ex.toEquiv (r_v • tgReflX2D false u) =
        (1 + c_ex * (r_v - 1)) • tgReflX2D false u :=
      hρex_lin r_v (tgReflX2D false u) hr (by rw [tgReflX2D_norm]; exact hu)
    have hsnd1 : euc4SndCLM (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u))) =
        (1 + c_ex * (r_v - 1)) • tgReflX2D false u := by
      have h1 : euc4SndCLM (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u))) =
          ρ_ex.toEquiv (euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u))) := by
        ext i; fin_cases i <;> rfl
      rw [h1, hsnd0, hρex_v]
    have hρsq_v : ρ_sq.toEquiv ((1 + c_ex * (r_v - 1)) • tgReflX2D false u) =
        (1 + c_tot * (r_v - 1)) • tgReflX2D false u := by
      rw [hρ_lin (1 + c_ex * (r_v - 1)) (tgReflX2D false u) (by nlinarith) (by rw [tgReflX2D_norm]; exact hu)]
      congr 1; dsimp only [c_tot]; ring
    have h0 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)))) 0 = lam * s₁ := rfl
    have h1 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)))) 1 = s₂ := rfl
    have h2 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)))) 2 =
        ((1 + c_tot * (r_v - 1)) • tgReflX2D false u) 0 := by
      change (ρ_sq.toEquiv (euc4SndCLM (Ψ_ex _))) 0 = _; rw [hsnd1, hρsq_v]
    have h3 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u)))) 3 =
        ((1 + c_tot * (r_v - 1)) • tgReflX2D false u) 1 := by
      change (ρ_sq.toEquiv (euc4SndCLM (Ψ_ex _))) 1 = _; rw [hsnd1, hρsq_v]
    have hrot : rotAngle2D (t_p + lam * s₁) torusBaseE0 = rotAngle2D (lam * s₁) φ_p.1 := by
      dsimp only [φ_p]; rw [add_comm]; exact (swV3BGlue07_rotAngle2D_add (lam * s₁) t_p torusBaseE0).symm
    have hv_eq : (WithLp.toLp 2 ![-(Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u))) 2),
        Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • tgReflX2D false u))) 3] : Euc 2) =
        (1 + c_tot * (r_v - 1)) • u := by
      rw [h2, h3]; ext i; fin_cases i <;> simp [tgReflX2D]
    rw [h0, h1, hrot, hv_eq]
  have hrefl_att (q : attachingRegion) :
      let q' : attachingRegion := ⟨(⟨tgReflX2D false q.1.1.1, mem_closedBall_zero_iff.mpr
        (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.1.2)⟩, q.1.2),
        mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
      reflU (handleToEuc4 q.1) = handleToEuc4 q'.1 ∧
      reflU (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
    intro q'
    constructor <;> (ext i; fin_cases i <;>
      simp [reflU, handleToEuc4, q', tgReflX2D, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod])
  have hpi3 := Real.pi_gt_three; have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hAnn_in (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
  have hAnn_out (q : attachingRegion) : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
    cdx25B2_param_mem (by norm_num) le_rfl q
  have hSheet_wall (s₁ s₂ dv v₂ : ℝ) (hs₁ : |s₁| ≤ 1 / 16) (hs₂ : |s₂| < 11 / 16)
      (hdv : |dv| ≤ 1 / 128) (hv₂ : |v₂| ≤ 1 / 16) :
      Φ_pushB (Φ_sub (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv := by
    let z0 : Euc4 := WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂]
    have hz0_0 : z0 0 = s₁ := rfl; have hz0_1 : z0 1 = s₂ := rfl
    have hz0_2 : z0 2 = 9 / 8 + dv := rfl; have hz0_3 : z0 3 = v₂ := rfl
    have hz0_U : z0 ∈ U_sub := by
      refine ⟨by rw [hz0_0]; linarith, by rw [hz0_1]; exact hs₂, ?_⟩
      have hsq := swV3BGlue07_euc4Snd_norm_sq z0
      have h2 : |z0 2| ≤ 145 / 128 := by
        rw [hz0_2]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩
      have h2s : (z0 2) ^ 2 ≤ (145 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z0 2)]
      have h3s : (z0 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs, hz0_3]; nlinarith [abs_nonneg v₂, hv₂]
      nlinarith [norm_nonneg (euc4SndCLM z0)]
    by_cases hmid : |s₂| ≤ 3 / 8
    · have hz0_K : z0 ∈ K_supp :=
        ⟨by rw [hz0_0]; exact hs₁.trans (by norm_num), by rw [hz0_1]; exact hmid.trans (by norm_num),
          by rw [hz0_2]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
          by rw [hz0_3]; exact hv₂.trans (by norm_num)⟩
      rw [hPush_on_K z0 hz0_K]
      change Φ_sub (Φ_euc (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv
      rw [hΦe_mid s₁ s₂ dv v₂ hs₁ hmid hdv hv₂]
      let w : Euc4 := WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂]
      have hw0 : w 0 = s₁ := rfl; have hw1 : w 1 = s₂ := rfl
      have hw2 : w 2 = -(9 / 8) + dv := rfl; have hw3 : w 3 = v₂ := rfl
      have hw_U : w ∈ U_sub := by
        refine ⟨by rw [hw0]; linarith, by rw [hw1]; exact hs₂, ?_⟩
        have hsq := swV3BGlue07_euc4Snd_norm_sq w
        have h2 : |w 2| ≤ 145 / 128 := by
          rw [hw2]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩
        have h2s : (w 2) ^ 2 ≤ (145 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 2)]
        have h3s : (w 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs, hw3]; nlinarith [abs_nonneg v₂, hv₂]
        nlinarith [norm_nonneg (euc4SndCLM w)]
      apply hΦsub_wall w hw_U; right
      refine ⟨?_, by rw [hw3]; linarith⟩
      have hsq := swV3BGlue07_euc4Snd_norm_sq w
      have h2l : (w 2) ^ 2 ≥ (143 / 128 : ℝ) ^ 2 := by rw [hw2]; nlinarith [(abs_le.mp hdv).2]
      nlinarith [norm_nonneg (euc4SndCLM w), sq_nonneg (w 3)]
    · by_cases hout : 5 / 8 ≤ |s₂|
      · have hfix : Φ_pushB (Φ_sub z0) = Φ_sub z0 := hPush_fix (Φ_sub z0) fun ⟨u, hu, hEq⟩ => by
          have heq := hΦsub_inj hz0_U (hKsupp_sub ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩) hEq.symm
          have h1 : s₂ = u 1 := by rw [← hz0_1, heq]
          rw [h1] at hout; linarith [hu.2.1]
        rw [hfix]; apply hΦsub_wall z0 hz0_U; right
        refine ⟨?_, by rw [hz0_3]; linarith⟩
        have hsq := swV3BGlue07_euc4Snd_norm_sq z0
        have h2l : (z0 2) ^ 2 ≥ (143 / 128 : ℝ) ^ 2 := by rw [hz0_2]; nlinarith [(abs_le.mp hdv).1]
        nlinarith [norm_nonneg (euc4SndCLM z0), sq_nonneg (z0 3)]
      · push Not at hmid hout
        have hz0_K : z0 ∈ K_supp :=
          ⟨by rw [hz0_0]; exact hs₁.trans (by norm_num), by rw [hz0_1]; exact hout.le,
            by rw [hz0_2]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
            by rw [hz0_3]; exact hv₂.trans (by norm_num)⟩
        rw [hPush_on_K z0 hz0_K]
        have hΦz_B : Φ_euc z0 ∈ B_supp := by
          by_contra hnot
          have hfp := (hΦe_fix (Φ_euc z0) (by by_contra hn; push Not at hn; exact hnot hn)).2
          rw [Φ_euc.symm_apply_apply z0] at hfp
          rw [← hfp] at hnot
          exact hnot ⟨by rw [hz0_0]; exact hs₁.trans_lt (by norm_num), by rw [hz0_1]; exact hout,
            by rw [hz0_2]; exact abs_lt.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
            by rw [hz0_3]; exact hv₂.trans_lt (by norm_num)⟩
        have hΦz_U : Φ_euc z0 ∈ U_sub :=
          hKsupp_sub ⟨hΦz_B.1.le, hΦz_B.2.1.le, hΦz_B.2.2.1.le, hΦz_B.2.2.2.le⟩
        change Φ_sub (Φ_euc z0) ∉ v6StepDKbB Qv
        apply hΦsub_wall (Φ_euc z0) hΦz_U; left
        rcases lt_or_ge (0 : ℝ) s₂ with hs_pos | hs_nonpos
        · have hfl := hΦe_flP z0 (by
            rw [hz0_1]; rw [abs_of_pos hs_pos] at hmid hout
            exact abs_lt.mpr ⟨by linarith, by linarith⟩)
          have h1 := abs_lt.mp hfl
          exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith⟩
        · have hfl := hΦe_flN z0 (by
            rw [hz0_1]; rw [abs_of_nonpos hs_nonpos] at hmid hout
            exact abs_lt.mpr ⟨by linarith, by linarith⟩)
          have h1 := abs_lt.mp hfl
          exact ⟨by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
  refine ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus,
    hctot0, hctot16, by dsimp [R_v'']; nlinarith, by dsimp [R_v'']; nlinarith,
    by dsimp [δ_r'']; positivity, by dsimp [R_v'', δ_r'']; nlinarith,
    ⟨by unfold θ_plus swV3BGlue06ThetaAng; linarith, by unfold θ_plus swV3BGlue06ThetaAng; linarith⟩,
    ⟨by unfold θ_minus swV3BGlue06ThetaAng; linarith, by unfold θ_minus swV3BGlue06ThetaAng; linarith⟩,
    hΦsub_cd, hΦsub_bij, hΦsub_inj, hΦsub_W, hΦsub_mod, ?_, hPush_fix, hPush_maps,
    ?_, hSheet_wall, ?_, ?_, union_subset hApM_sub hAmM_sub,
    hApM_disjT.union_left hAmM_disjT, hApM_disjB.union_left hAmM_disjB, ?_, ?_, ?_, ?_⟩
  · -- Exact `basisB` attaching point identity:
    have hpt : (WithLp.toLp 2 ![(0 : ℝ), 57 / 200, 1, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, 57 / 200], (1 : ℝ) • tgReflX2D false (WithLp.toLp 2 ![-1, 0])) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, tgReflX2D]
    rw [hpt, hEval 0 (57 / 200) 1 (WithLp.toLp 2 ![-1, 0]) (by norm_num) (by
      rw [show (WithLp.toLp 2 ![-1, 0] : Euc 2) = torusAntiE0 from rfl, norm_torusAntiE0])]
    have hth0 : swV3BGlue06ThetaAng (57 / 200) = 0 := by unfold swV3BGlue06ThetaAng; norm_num
    have hrot0 : ∀ u : Euc 2, rotAngle2D 0 u = u := fun u => by ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hth0, mul_zero, hrot0, hrot0]; simp
  · -- Full 4D normal-fiber plateau push:
    intro s₁ s₂ dv v₂ hs₁ hs₂ hdv hv₂
    have hzK : (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂] : Euc4) ∈ K_supp :=
      ⟨hs₁.trans (by norm_num), hs₂.trans (by norm_num),
        by change |9 / 8 + dv| ≤ 73 / 64; exact abs_le.mpr ⟨by linarith [(abs_le.mp hdv).1], by linarith [(abs_le.mp hdv).2]⟩,
        hv₂.trans (by norm_num)⟩
    rw [hPush_on_K _ hzK]; exact congrArg Φ_sub (hΦe_mid s₁ s₂ dv v₂ hs₁ hs₂ hdv hv₂)
  · -- Outside the two excised flank ellipses clears `T_y` AND `v6StepDKbB Qv`:
    intro s₂ v₂ hs₂ hv₂ houtP houtN
    refine ⟨?_, by simpa using hSheet_wall 0 s₂ 0 v₂ (by norm_num) hs₂ (by norm_num) hv₂⟩
    let z0 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]
    have hz0_0 : z0 0 = 0 := rfl; have hz0_1 : z0 1 = s₂ := rfl
    have hz0_2 : z0 2 = 9 / 8 := rfl; have hz0_3 : z0 3 = v₂ := rfl
    by_cases h58 : |s₂| < 5 / 8
    · have hzK : z0 ∈ K_supp :=
        ⟨by rw [hz0_0]; norm_num, by rw [hz0_1]; exact h58.le,
         by rw [hz0_2]; norm_num, by rw [hz0_3]; exact hv₂.trans (by norm_num)⟩
      rw [hPush_on_K z0 hzK]
      have hgt := hΦe_out s₂ v₂ hv₂ houtP houtN
      have hΦz_B : Φ_euc z0 ∈ B_supp := by
        by_contra hnot
        have hfp := (hΦe_fix (Φ_euc z0) (by by_contra hn; push Not at hn; exact hnot hn)).2
        rw [Φ_euc.symm_apply_apply z0] at hfp
        rw [← hfp] at hnot
        exact hnot ⟨by rw [hz0_0]; norm_num, by rw [hz0_1]; exact h58,
          by rw [hz0_2]; norm_num, by rw [hz0_3]; exact hv₂.trans_lt (by norm_num)⟩
      have hΦz_U : Φ_euc z0 ∈ U_sub :=
        hKsupp_sub ⟨hΦz_B.1.le, hΦz_B.2.1.le, hΦz_B.2.2.1.le, hΦz_B.2.2.2.le⟩
      change Φ_sub (Φ_euc z0) ∉ _
      rw [hΦsub_mod _ hΦz_U]; push Not
      have hsq := swV3BGlue07_euc4Snd_norm_sq (Φ_euc z0)
      nlinarith [norm_nonneg (euc4SndCLM (Φ_euc z0))]
    · have hz0_U : z0 ∈ U_sub := by
        refine ⟨by rw [hz0_0]; norm_num, by rw [hz0_1]; exact hs₂, ?_⟩
        have hsq := swV3BGlue07_euc4Snd_norm_sq z0
        have h3s : (z0 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs, hz0_3]; nlinarith [abs_nonneg v₂, hv₂]
        rw [hz0_2] at hsq
        nlinarith [norm_nonneg (euc4SndCLM z0)]
      have hfix : Φ_pushB (Φ_sub z0) = Φ_sub z0 := hPush_fix (Φ_sub z0) fun ⟨u, hu, hEq⟩ => by
        have heq := hΦsub_inj hz0_U (hKsupp_sub ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩) hEq.symm
        have h1 : s₂ = u 1 := by rw [← hz0_1, heq]
        rw [h1] at h58; exact h58 hu.2.1
      rw [hfix, hΦsub_mod z0 hz0_U]; push Not
      have hsq := swV3BGlue07_euc4Snd_norm_sq z0; rw [hz0_2] at hsq
      nlinarith [norm_nonneg (euc4SndCLM z0), sq_nonneg (z0 3)]
  · -- Disjointness of `A_plus` and `A_minus`:
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hApM_eq z₁ hz₁, hAmM_eq z₂ hz₂] at hEq
    have hEq' := congrArg (fun z : Euc4 => z 1)
      (hΦsub_inj (hAp_in _ (hrefl_ann z₁ hz₁)).1 (hAm_in _ (hrefl_ann z₂ hz₂)).1 hEq.symm)
    linarith [(abs_le.mp (hAp_bds _ (hrefl_ann z₁ hz₁)).2.1).1, (abs_le.mp (hAm_bds _ (hrefl_ann z₂ hz₂)).2.1).2]
  · intro q; rw [hApM_eq _ (hAnn_in q), (hrefl_att q).1, hAp_in_f]
    congr 1; simp
  · intro q; rw [hAmM_eq _ (hAnn_in q), (hrefl_att q).1, hAm_in_f]
    congr 1; simp; ring_nf
  · intro q; rw [hApM_eq _ (hAnn_out q), (hrefl_att q).2, hAp_out_f]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hEval ((1 / 32 : ℝ) * q.1.2.1 0) (1 / 2 + 1 / 64)
      (67 / 64 + 1 / 256 * q.1.2.1 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1])
      (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_tot * (67 / 64 + 1 / 256 * q.1.2.1 1 - 1) = R_v'' + δ_r'' * q.1.2.1 1 := by
      dsimp only [R_v'', δ_r'']; ring
    have hang : lam * (1 / 32 * q.1.2.1 0) = (lam / 32) * q.1.2.1 0 := by ring
    have hth : rotAngle2D (swV3BGlue06ThetaAng (1 / 2 + 1 / 64)) torusAntiE0 =
        rotAngle2D θ_plus torusBaseE0 := by
      dsimp only [θ_plus]; ext i; fin_cases i
      · simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_sub_pi]
      · simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.sin_sub_pi]
    rw [show (if true = true then (1 : ℝ) else -1) = 1 from rfl, one_mul]
    rw [hsc, hang, hth] at h1; exact h1
  · intro q; rw [hAmM_eq _ (hAnn_out q), (hrefl_att q).2, hAm_out_f]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hEval ((1 / 32 : ℝ) * q.1.2.1 0) (-(1 / 2) - 1 / 64)
      (67 / 64 + 1 / 256 * q.1.2.1 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1])
      (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_tot * (67 / 64 + 1 / 256 * q.1.2.1 1 - 1) = R_v'' + δ_r'' * q.1.2.1 1 := by
      dsimp only [R_v'', δ_r'']; ring
    have hang : lam * (1 / 32 * q.1.2.1 0) = (lam / 32) * q.1.2.1 0 := by ring
    have hth : rotAngle2D (swV3BGlue06ThetaAng (-(1 / 2) - 1 / 64)) torusAntiE0 =
        rotAngle2D θ_minus torusBaseE0 := by
      dsimp only [θ_minus]; ext i; fin_cases i
      · simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add_pi]
      · simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.sin_add_pi]
    have hs_eq : -(1 / 2 : ℝ) + (-1 : ℝ) * (1 / 64 : ℝ) = -(1 / 2 : ℝ) - 1 / 64 := by norm_num
    rw [show (if false then (1 : ℝ) else -1) = -1 from rfl, hs_eq]
    rw [hsc, hang, hth] at h1; exact h1

/-- **Simultaneous Multi-Crossing B-Partner Docks for Prescribed Separated Angles `(t_p, lam)`**:
Directly accepts the monotone B-partner angles `(t_p, lam)` produced by `Sub24Seal_10` / `SwM1Donor_06`
(`-(5/4) ≤ t_p p ≤ -(3/4)`, `0 < lam p ≤ 1/4`, `lam p / 4 + lam q / 4 < |t_p p - t_p q|` on the
same torus `(k, j)`) and shrinks ALL docking boxes, 2-hit finger pushes, and `2n` `#235` exit rims
into globally pairwise-disjoint, locally finite open subsets of arbitrary `W_req p`! -/
theorem swV3BGlue07_simultaneous_parB_givenAngles_twoHitFinger_and_exitRims
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {J_B : Type} (tor_of : J_B → Σ k : Qv.Q.S.κ, Fin (S1.C k).g)
    (hpar_of : ∀ p : J_B, S1.isParTorus (tor_of p).1 (tor_of p).2)
    (hFinTor : ∀ t, {p : J_B | tor_of p = t}.Finite)
    (t_p lam : J_B → ℝ)
    (htp_lo : ∀ p, -(5 / 4 : ℝ) ≤ t_p p) (htp_hi : ∀ p, t_p p ≤ -(3 / 4 : ℝ))
    (hlam0 : ∀ p, 0 < lam p) (hlam4 : ∀ p, lam p ≤ 1 / 4)
    (hAngSep : ∀ p q : J_B, p ≠ q → tor_of p = tor_of q → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (W_req : J_B → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, swV3BGlue07TorusWedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p) ⊆ W_req p) :
    let θ_plus : ℝ := swV3BGlue06ThetaAng (1 / 2 + 1 / 64) - Real.pi
    let θ_minus : ℝ := swV3BGlue06ThetaAng (-(1 / 2) - 1 / 64) + Real.pi
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
    ∃ (c_tot R_v'' δ_r'' : J_B → ℝ) (Φ_sub : J_B → Euc4 → M)
      (Φ_pushB : J_B → SmoothDiffeo4D M) (A_plus A_minus : J_B → Cdx25B2RegularAnnulus M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ 1 < R_v'' p ∧ R_v'' p < 9 / 8 ∧
        0 < δ_r'' p ∧ δ_r'' p ≤ (R_v'' p - 1) / 4) ∧
      (-Real.pi + 3 / 8 ≤ θ_plus ∧ θ_plus ≤ 7 / 16) ∧
      (-Real.pi + 3 / 8 ≤ θ_minus ∧ θ_minus ≤ 7 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U_sub) ∧
      (∀ p z, z ∈ U_sub → Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U_sub) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : J_B => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : J_B => Φ_sub p '' U_sub) ∧
      (∀ p z, z ∈ U_sub →
        (Φ_sub p z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)) ∧
      (∀ p, Φ_sub p (WithLp.toLp 2 ![0, 57 / 200, 1, 0]) =
        (S1.t (tor_of p).1).torusMap (tor_of p).2
          (torusThickMap torusAntiE0 (rotAngle2D (t_p p) torusBaseE0) (WithLp.toLp 2 ![-1, 0]))) ∧
      (∀ p (x : M), x ∉ Φ_sub p '' B_supp → Φ_pushB p x = x) ∧
      (∀ p, MapsTo (Φ_pushB p) (Φ_sub p '' B_supp) (Φ_sub p '' B_supp)) ∧
      (∀ p s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) =
          Φ_sub p (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂])) ∧
      (∀ p s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| < 11 / 16 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ p s₂ v₂, |s₂| < 11 / 16 → |v₂| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
          (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ∧
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus) ((A_minus p).F '' cdx25B_annulus)) ∧
      (∀ p, (A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus ⊆ Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus)
        ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (handleToEuc4 q.1) =
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, 1 / 2 + (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (handleToEuc4 q.1) =
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, -(1 / 2) - (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D θ_plus torusBaseE0)
            (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
            ((R_v'' p + δ_r'' p * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D θ_minus torusBaseE0)
            (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
            ((R_v'' p + δ_r'' p * q.1.2.1 1) • q.1.1.1))) := by
  classical
  intro θ_plus θ_minus U_sub B_supp
  have hpi3 := Real.pi_gt_three; have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let K_w : J_B → Set M := fun p =>
    swV3BGlue07TorusWedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p)
  have hKw_cl (p : J_B) : IsClosed (K_w p) :=
    (swV3BGlue07_isCompact_wedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2
      (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num))).isClosed
  have hKw_sub_tor (p : J_B) :
      K_w p ⊆ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D :=
    Set.image_mono (swV3BGlue07_wedgeB_sub_model (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num)))
  have hKw_pw : Pairwise (Disjoint on K_w) := by
    intro p q hpq
    by_cases hk : (tor_of p).1 = (tor_of q).1
    · by_cases ht : tor_of p = tor_of q
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, hEq⟩, hEqM⟩
        have hEqM' : (S1.t (tor_of p).1).torusMap (tor_of p).2 (swV3BGlue06TorusDockBModel (t_p p) z₁) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (swV3BGlue06TorusDockBModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn ht (hEqM.symm.trans (congrArg _ hEq.symm))
        have hmod := (S1.t (tor_of p).1).htor_inj (tor_of p).2
          (swV3BGlue07_wedgeB_sub_model (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num)) ⟨z₁, hz₁, rfl⟩)
          (swV3BGlue07_wedgeB_sub_model (htp_lo q) (htp_hi q) ((hlam4 q).trans (by norm_num)) ⟨z₂, hz₂, rfl⟩) hEqM'
        let v₁ : Euc 2 := WithLp.toLp 2 ![-(z₁ 2), z₁ 3]
        let v₂ : Euc 2 := WithLp.toLp 2 ![-(z₂ 2), z₂ 3]
        have hv10 : |v₁ 0| < 2 := by
          change |-(z₁ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (0 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |v₁ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (1 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv20 : |v₂ 0| < 2 := by
          change |-(z₂ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (0 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hv21 : |v₂ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (1 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₁ 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hθ2n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₂ 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        obtain ⟨_, hφ1, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv10 hv11
        obtain ⟨_, hφ2, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv20 hv21
        have hrot_eq : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvPhi hmod
          dsimp only [swV3BGlue06TorusDockBModel] at this; rwa [hφ1, hφ2] at this
        have ha1 : t_p p + z₁ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo p, (abs_le.mp hz₁.1).1, hlam4 p],
           by linarith [htp_hi p, (abs_le.mp hz₁.1).2, hlam4 p]⟩
        have ha2 : t_p q + z₂ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo q, (abs_le.mp hz₂.1).1, hlam4 q],
           by linarith [htp_hi q, (abs_le.mp hz₂.1).2, hlam4 q]⟩
        have hAng := swV3BGlue07_rotAngle2D_torusBaseE0_injOn ha1 ha2 hrot_eq
        have hsep := hAngSep p q hpq ht
        have hdiff : |t_p p - t_p q| ≤ lam p / 4 + lam q / 4 := by
          have h1 : t_p p - t_p q = z₂ 0 - z₁ 0 := by linarith
          rw [h1]
          exact (abs_sub (z₂ 0) (z₁ 0)).trans (by linarith [hz₁.1, hz₂.1])
        linarith
      · have hdisj_k : ∀ {k₁ k₂ : Qv.Q.S.κ} (j₁ : Fin (S1.C k₁).g) (j₂ : Fin (S1.C k₂).g),
            k₁ = k₂ → (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
            Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
              ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
          rintro k _ j₁ j₂ rfl hne; exact (S1.t k).htor_pw fun h => hne (by rw [h])
        exact (hdisj_k (tor_of p).2 (tor_of q).2 hk ht).mono (hKw_sub_tor p) (hKw_sub_tor q)
    · exact (S1.torus_pw_cross hk).mono
        ((hKw_sub_tor p).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2))
        ((hKw_sub_tor q).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of q).1).torusMap j '' modelPuncturedTorus4D) (tor_of q).2))
  have hN_ex : ∀ k : Qv.Q.S.κ, ∃ N : Set M, IsOpen N ∧ (S1.T k).stage.toThickened.thickening ⊆ N ∧
      HasControlDiameter r (stage4CapSepRadius_A3 η) N := fun k =>
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T k).stage.toThickened.isCompact_thickening (S1.stage1_small_capSep k)
  choose N hN_open hN_sub hN_diam using hN_ex
  have hN_lf : LocallyFinite N :=
    swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r
      (s2b_stage1_thickening_lf S1)
      (fun k => by
        obtain ⟨y, hy⟩ := SwarmV5.swarmGuide_boundary_range_nonempty (Qv.Q.S.b_W k)
        have hyT : y ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.bdry_subset hy
        exact ⟨y, hN_sub k hyT, hyT⟩) hN_diam
  have hFin_k : ∀ k : Qv.Q.S.κ, {p : J_B | (tor_of p).1 = k}.Finite := fun k => by
    have hEq : {p : J_B | (tor_of p).1 = k} = ⋃ j : Fin (S1.C k).g, {p : J_B | tor_of p = ⟨k, j⟩} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨h ▸ (tor_of p).2, Sigma.ext h (by cases h; rfl)⟩, fun ⟨j, hj⟩ => by rw [hj]⟩
    rw [hEq]; exact Set.finite_iUnion fun j => hFinTor ⟨k, j⟩
  have hN_pull_lf : LocallyFinite (fun p : J_B => N (tor_of p).1) := fun x => by
    obtain ⟨U, hUx, hFin⟩ := hN_lf x
    refine ⟨U, hUx, ?_⟩
    have hSub : {p : J_B | (N (tor_of p).1 ∩ U).Nonempty} ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ | (N k ∩ U).Nonempty}, {p : J_B | (tor_of p).1 = k} := fun p hp =>
      Set.mem_biUnion hp rfl
    exact (hFin.biUnion fun k _ => hFin_k k).subset hSub
  have hKw_sub_N (p : J_B) : K_w p ⊆ N (tor_of p).1 :=
    (hKw_sub_tor p).trans
      ((Set.subset_iUnion (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2).trans
        (subset_union_right.trans (by rw [← S1.stage1_thickening_eq (tor_of p).1]; exact hN_sub (tor_of p).1)))
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hKw_cl hKw_pw (hN_pull_lf.subset hKw_sub_N)
  have hOne (p : J_B) :
      ∃ (c_tot R_v'' δ_r'' : ℝ) (Φ_sub : Euc4 → M) (Φ_pushB : SmoothDiffeo4D M)
        (A_plus A_minus : Cdx25B2RegularAnnulus M),
        0 < c_tot ∧ c_tot ≤ 1 / 16 ∧ 1 < R_v'' ∧ R_v'' < 9 / 8 ∧ 0 < δ_r'' ∧ δ_r'' ≤ (R_v'' - 1) / 4 ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub ∧
        (∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z)) ∧
        Set.InjOn Φ_sub U_sub ∧
        Φ_sub '' U_sub ⊆ V_sep p ∩ W_req p ∩ N (tor_of p).1 ∧
        (∀ z ∈ U_sub, Φ_sub z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
        Φ_sub (WithLp.toLp 2 ![0, 57 / 200, 1, 0]) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2
            (torusThickMap torusAntiE0 (rotAngle2D (t_p p) torusBaseE0) (WithLp.toLp 2 ![-1, 0])) ∧
        (∀ x : M, x ∉ Φ_sub '' B_supp → Φ_pushB x = x) ∧
        MapsTo Φ_pushB (Φ_sub '' B_supp) (Φ_sub '' B_supp) ∧
        (∀ s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
          Φ_pushB (Φ_sub (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) =
            Φ_sub (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂])) ∧
        (∀ s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| < 11 / 16 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
          Φ_pushB (Φ_sub (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv) ∧
        (∀ s₂ v₂, |s₂| < 11 / 16 → |v₂| ≤ 1 / 16 →
          (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
          (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
          Φ_pushB (Φ_sub (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
            (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ∧
          Φ_pushB (Φ_sub (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
        Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
        A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
        Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
          ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D) ∧
        Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
        (∀ q : attachingRegion,
          A_plus.F (handleToEuc4 q.1) =
            Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, 1 / 2 + (1 / 256 : ℝ) * q.1.2.1 1],
              (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A_minus.F (handleToEuc4 q.1) =
            Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, -(1 / 2) - (1 / 256 : ℝ) * q.1.2.1 1],
              (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
              (rotAngle2D θ_plus torusBaseE0)
              (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
              ((R_v'' + δ_r'' * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
              (rotAngle2D θ_minus torusBaseE0)
              (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
              ((R_v'' + δ_r'' * q.1.2.1 1) • q.1.1.1))) := by
    cases hk : S1.kind (tor_of p).1 (tor_of p).2 with
    | parallelTorus l sgn α ρ hα hρ hρ' hA hB =>
      obtain ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus,
          h1, h2, h3, h4, h5, h6, _, _, hcd, hbij, hinj, hW, hmod, hpt, hfix, hmaps,
          hmid, hwall, hout, hAA, hAsub, hAtor, hAv6, hApIn, hAmIn, hApOut, hAmOut⟩ :=
        swV3BGlue07_torusDockB_shrink_and_twoHitFinger Qv hLift hCorner_pw S1 hKind hExt
          (tor_of p).1 (tor_of p).2 l sgn hk (htp_lo p) (htp_hi p) (hlam0 p) ((hlam4 p).trans (by norm_num))
          (((hVsep_open p).inter (hW_open p)).inter (hN_open (tor_of p).1))
          (subset_inter (subset_inter (hVsep_sub p) (hW_sub p)) (hKw_sub_N p))
      exact ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus,
        h1, h2, h3, h4, h5, h6, hcd, hbij, hinj, hW, hmod, hpt, hfix, hmaps,
        hmid, hwall, hout, hAA, hAsub, hAtor, hAv6, hApIn, hAmIn, hApOut, hAmOut⟩
    | localFill =>
      have hpar := hpar_of p; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  choose c_tot R_v'' δ_r'' Φ_sub Φ_pushB A_plus A_minus hP using hOne
  exact ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus,
    fun p => ⟨(hP p).1, (hP p).2.1, (hP p).2.2.1, (hP p).2.2.2.1, (hP p).2.2.2.2.1, (hP p).2.2.2.2.2.1⟩,
    ⟨by unfold θ_plus swV3BGlue06ThetaAng; linarith, by unfold θ_plus swV3BGlue06ThetaAng; linarith⟩,
    ⟨by unfold θ_minus swV3BGlue06ThetaAng; linarith, by unfold θ_minus swV3BGlue06ThetaAng; linarith⟩,
    fun p => (hP p).2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_right),
    fun p q hpq => (hVsep_pw hpq).mono
      ((hP p).2.2.2.2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left))
      ((hP q).2.2.2.2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left)),
    hN_pull_lf.subset fun p => (hP p).2.2.2.2.2.2.2.2.2.1.trans inter_subset_right,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Simultaneous Multi-Crossing Angular-Separated B-Partner (`isB = true`) 2-Hit Fingers & `2n` `#235` Exit Rims**:
Exact B-partner twin of `SwAlphaBody_08.swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims`
with default geometric angular separation inside `[-5/4, -3/4]`! -/
theorem swV3BGlue07_simultaneous_parB_angularSeparated_twoHitFinger_and_exitRims
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {J_B : Type} (tor_of : J_B → Σ k : Qv.Q.S.κ, Fin (S1.C k).g)
    (hpar_of : ∀ p : J_B, S1.isParTorus (tor_of p).1 (tor_of p).2)
    (hFinTor : ∀ t, {p : J_B | tor_of p = t}.Finite)
    (W_req : J_B → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, ∀ t_p lam : ℝ, -(5 / 4 : ℝ) ≤ t_p → t_p ≤ -(3 / 4 : ℝ) → 0 < lam → lam ≤ 1 / 4 →
      swV3BGlue07TorusWedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2 t_p lam ⊆ W_req p) :
    let θ_plus : ℝ := swV3BGlue06ThetaAng (1 / 2 + 1 / 64) - Real.pi
    let θ_minus : ℝ := swV3BGlue06ThetaAng (-(1 / 2) - 1 / 64) + Real.pi
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
    ∃ (t_p lam c_tot R_v'' δ_r'' : J_B → ℝ) (Φ_sub : J_B → Euc4 → M)
      (Φ_pushB : J_B → SmoothDiffeo4D M) (A_plus A_minus : J_B → Cdx25B2RegularAnnulus M),
      (∀ p, -(5 / 4 : ℝ) ≤ t_p p ∧ t_p p ≤ -(3 / 4 : ℝ) ∧ 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ 1 < R_v'' p ∧ R_v'' p < 9 / 8 ∧
        0 < δ_r'' p ∧ δ_r'' p ≤ (R_v'' p - 1) / 4) ∧
      (-Real.pi + 3 / 8 ≤ θ_plus ∧ θ_plus ≤ 7 / 16) ∧
      (-Real.pi + 3 / 8 ≤ θ_minus ∧ θ_minus ≤ 7 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U_sub) ∧
      (∀ p z, z ∈ U_sub → Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U_sub) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : J_B => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : J_B => Φ_sub p '' U_sub) ∧
      (∀ p z, z ∈ U_sub →
        (Φ_sub p z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)) ∧
      (∀ p, Φ_sub p (WithLp.toLp 2 ![0, 57 / 200, 1, 0]) =
        (S1.t (tor_of p).1).torusMap (tor_of p).2
          (torusThickMap torusAntiE0 (rotAngle2D (t_p p) torusBaseE0) (WithLp.toLp 2 ![-1, 0]))) ∧
      (∀ p (x : M), x ∉ Φ_sub p '' B_supp → Φ_pushB p x = x) ∧
      (∀ p, MapsTo (Φ_pushB p) (Φ_sub p '' B_supp) (Φ_sub p '' B_supp)) ∧
      (∀ p s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| ≤ 3 / 8 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) =
          Φ_sub p (WithLp.toLp 2 ![s₁, s₂, -(9 / 8) + dv, v₂])) ∧
      (∀ p s₁ s₂ dv v₂, |s₁| ≤ 1 / 16 → |s₂| < 11 / 16 → |dv| ≤ 1 / 128 → |v₂| ≤ 1 / 16 →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![s₁, s₂, 9 / 8 + dv, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ p s₂ v₂, |s₂| < 11 / 16 → |v₂| ≤ 1 / 16 →
        (17 / 144 < |s₂ - 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ - 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        (17 / 144 < |s₂ + 1 / 2| ∨ (17 / 16 : ℝ) ^ 2 < (9 * (s₂ + 1 / 2)) ^ 2 + ((35 / 2 : ℝ) * v₂) ^ 2) →
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
          (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ∧
        Φ_pushB p (Φ_sub p (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus) ((A_minus p).F '' cdx25B_annulus)) ∧
      (∀ p, (A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus ⊆ Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus)
        ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (handleToEuc4 q.1) =
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, 1 / 2 + (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (handleToEuc4 q.1) =
          Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![(1 / 32 : ℝ) * q.1.2.1 0, -(1 / 2) - (1 / 256 : ℝ) * q.1.2.1 1],
            (67 / 64 + 1 / 64 : ℝ) • tgReflX2D false q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D θ_plus torusBaseE0)
            (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
            ((R_v'' p + δ_r'' p * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D θ_minus torusBaseE0)
            (rotAngle2D ((lam p / 32) * q.1.2.1 0) (rotAngle2D (t_p p) torusBaseE0))
            ((R_v'' p + δ_r'' p * q.1.2.1 1) • q.1.1.1))) := by
  classical
  have hIdx_ex : ∀ t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g,
      ∃ f : {p : J_B // tor_of p = t} → ℕ, Function.Injective f := fun t => by
    have : Finite {p : J_B // tor_of p = t} := (hFinTor t).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : J_B // tor_of p = t}
    exact ⟨fun x => (e x).val, Fin.val_injective.comp e.injective⟩
  choose fIdx hfIdx using hIdx_ex
  let idx : J_B → ℕ := fun p => fIdx (tor_of p) ⟨p, rfl⟩
  have hidx_inj : ∀ {p q : J_B}, tor_of p = tor_of q → idx p = idx q → p = q := by
    intro p q ht hEq
    have h : ∀ {t₁ t₂} (_ : t₁ = t₂) (a : {x : J_B // tor_of x = t₁})
        (b : {x : J_B // tor_of x = t₂}), fIdx t₁ a = fIdx t₂ b → a.1 = b.1 := by
      rintro t _ rfl a b hab; exact congrArg Subtype.val (hfIdx t hab)
    exact h ht ⟨p, rfl⟩ ⟨q, rfl⟩ hEq
  let t_p : J_B → ℝ := fun p => -(3 / 4 : ℝ) - (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1)
  let lam : J_B → ℝ := fun p => (1 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1)
  have hpow2 (p : J_B) : (2 : ℝ) ≤ (2 : ℝ) ^ (idx p + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le (idx p)))
  have hlam0 (p : J_B) : 0 < lam p := div_pos (by norm_num) (by positivity)
  have hlam4 (p : J_B) : lam p ≤ 1 / 4 :=
    div_le_self (by norm_num) ((by norm_num : (1 : ℝ) ≤ 2).trans (hpow2 p))
  have htp_lo (p : J_B) : -(5 / 4 : ℝ) ≤ t_p p := by
    have hdiv : (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1) ≤ (3 / 4 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hpow2 p)
    dsimp only [t_p]; linarith
  have htp_hi (p : J_B) : t_p p ≤ -(3 / 4 : ℝ) := by
    have hpos : (0 : ℝ) < (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1) := div_pos (by norm_num) (by positivity)
    dsimp only [t_p]; linarith
  have hAngSep (p q : J_B) (hpq : p ≠ q) (ht : tor_of p = tor_of q) :
      lam p / 4 + lam q / 4 < |t_p p - t_p q| := by
    have hne : idx p ≠ idx q := fun h => hpq (hidx_inj ht h)
    have hdisj : ∀ a b : J_B, idx a < idx b → t_p a + lam a / 4 < t_p b - lam b / 4 := fun a b hlt => by
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (idx a + 1) ≤ (2 : ℝ) ^ (idx b + 1) := by
        calc (2 : ℝ) * (2 : ℝ) ^ (idx a + 1) = (2 : ℝ) ^ (idx a + 2) := (pow_succ' (2 : ℝ) (idx a + 1)).symm
          _ ≤ (2 : ℝ) ^ (idx b + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hpos_a : (0 : ℝ) < (2 : ℝ) ^ (idx a + 1) := by positivity
      have hdiv : (13 / 16 : ℝ) / (2 : ℝ) ^ (idx b + 1) ≤ (13 / 16 : ℝ) / (2 * (2 : ℝ) ^ (idx a + 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      have hstep : (13 / 16 : ℝ) / (2 * (2 : ℝ) ^ (idx a + 1)) < (11 / 16 : ℝ) / (2 : ℝ) ^ (idx a + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hpos_a]; nlinarith
      have hA : t_p a + lam a / 4 = -(3 / 4 : ℝ) - (11 / 16 : ℝ) / (2 : ℝ) ^ (idx a + 1) := by
        dsimp only [t_p, lam]; ring
      have hB : t_p b - lam b / 4 = -(3 / 4 : ℝ) - (13 / 16 : ℝ) / (2 : ℝ) ^ (idx b + 1) := by
        dsimp only [t_p, lam]; ring
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hdisj p q hlt; rw [abs_of_neg (by linarith [hlam0 p, hlam0 q])]; linarith
    · have h := hdisj q p hgt; rw [abs_of_pos (by linarith [hlam0 p, hlam0 q])]; linarith
  obtain ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus, hRest⟩ :=
    swV3BGlue07_simultaneous_parB_givenAngles_twoHitFinger_and_exitRims Qv hLift hCorner_pw S1 hKind hExt
      tor_of hpar_of hFinTor t_p lam htp_lo htp_hi hlam0 hlam4 hAngSep W_req hW_open
      (fun p => hW_sub p (t_p p) (lam p) (htp_lo p) (htp_hi p) (hlam0 p) (hlam4 p))
  exact ⟨t_p, lam, c_tot, R_v'', δ_r'', Φ_sub, Φ_pushB, A_plus, A_minus,
    fun p => ⟨htp_lo p, htp_hi p, hlam0 p, hlam4 p⟩, hRest⟩

end BPartnerSimultaneousSeparation

#print axioms swV3BGlue07_torusWedgeB_disjoint_wedgeA
#print axioms swV3BGlue07_torusDockB_shrink_and_twoHitFinger
#print axioms swV3BGlue07_simultaneous_parB_givenAngles_twoHitFinger_and_exitRims
#print axioms swV3BGlue07_simultaneous_parB_angularSeparated_twoHitFinger_and_exitRims

end Poincare4DModern.Core
