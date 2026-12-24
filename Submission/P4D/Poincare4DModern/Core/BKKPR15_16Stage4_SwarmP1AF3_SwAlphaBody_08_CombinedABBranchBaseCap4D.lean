/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_07_ActualPartnerTubeAndTwoFlankFingerPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_06_ActualBranch2DCoreToV3BBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02_ArbitraryReflAndPoleToHandleClosure4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Combined A+B Multi-Crossing Branch Base Cap Closure (`SwAlphaBody_08`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_08_CombinedABBranchBaseCap4D`)

Compact (`≤ 26 KB`), zero-overlap completion of `SwAlphaBody_06/07` + `SwBBPush_06` + `SwRSplice_02`
directly feeding `Sub24_08D` / `SwV3BSub32_04` / `CdxSolUltra_04C` → unconditional `hP1A_v3`:

1. **`swAlphaBody08_torusDockA_shrink_and_twoHitFinger`**:
   Composes `SwAlphaBody_07`'s A-partner torus docking chart `Φ_sq` with an angular wedge scaling
   `z 0 ↦ lam * z 0` (`0 < lam ≤ 1`) and a secondary radial squeeze `ρ_ex` (`c_tot = c_sq * c_ex`),
   shrinking the entire 4D docking box, lifted 2-hit finger push `Φ_pushA`, AND both full-framed
   `#235` exit rims `(A_plus, A_minus)` into **ANY** prescribed open neighborhood `W_open` of the
   compact lower-quadrant wedge `swAlphaBody08TorusWedgeA`, while keeping `100% v6StepDKbB Qv`
   clearance and exact `#235` exterior-shell rim formulas!
2. **`swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims`**:
   For ANY finite-per-torus A-partner crossing family `J_A` (including multiple crossings landing on
   the **EXACT SAME** Stage-1 `.parallelTorus` handle `(k, j)`!), assigns pairwise-disjoint angular
   wedges inside `[-5/8, -1/4] ⊂ [-π/2 + 1/4, -1/4]` and produces **globally pairwise-disjoint,
   locally finite, `v6StepDKbB Qv`-clear** A-partner 4D docking boxes, 2-hit finger pushes, and
   `2n` mutually-disjoint `#235` exit rims!
3. **`swAlphaBody08_isClosed_emptyBranchCores`**:
   Proves that the union of all zero-puncture original cap cores
   `⋃ z : {z : I // Sel.P z = ∅}, Set.range (G.C z.1).disc.core` is ALWAYS closed!
4. **`swAlphaBody08_singleBranch_mixedAB_P1Base`** &
   **`swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases`**:
   Unites A-partner (`isB = false`, 100% `v6StepDKbB Qv`-clear, ZERO wall patch) and B-partner
   (`isB = true`, generalized-affine real-wall patches from `SwV3BGlue_05`/`Sub24Seal_07` via
   `SwBBPush_06`) across **ALL positive-crossing branches `∀ x : Ipos`** simultaneously, delivering
   pairwise-disjoint, zero-puncture-core-avoiding, `swBBPush06ParBranchP1Obs`-clear,
   `extra05E_r1BodyRadius`-controlled `V3B` pre-puncture base caps `(C' x, ρ_ext x)` ready for
   `Sub24_08D` / `SwV3BSub32_04` / `CdxSolUltra_04C`!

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

/-! ## Section 1: Shrunk Angular-Wedge A-Partner Torus Docking Chart & Simultaneous Multi-Crossing Separation -/

section APartnerSimultaneousSeparation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Compact lower-quadrant A-partner wedge on `(S1.t k).torusMap j` centered at `t_p` with angular
half-width `lam / 4`. -/
def swAlphaBody08TorusWedgeA
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (t_p lam : ℝ) : Set M :=
  (S1.t k).torusMap j ''
    (swAlphaBody07TorusDockAModel t_p ''
      {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1})

private lemma swAlphaBody08_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma swAlphaBody08_euc4Snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma swAlphaBody08_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma swAlphaBody08_rotAngle2D_torusBaseE0_injOn :
    Set.InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro a ha b hb hEq
  have h1 := congrArg (fun u : Euc 2 => u 1) hEq
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_one, mul_zero, add_zero] at h1
  exact Real.strictMonoOn_sin.injOn ha hb h1

private lemma swAlphaBody08_wedge_sub_model (t_p lam : ℝ) :
    swAlphaBody07TorusDockAModel t_p ''
        {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆
      modelPuncturedTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  let θ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2⟩
  refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
  have hcos : (1 / 2 : ℝ) < Real.cos (z 1) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z 1)
    have h2 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    linarith
  have hphi_sq : ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ≥ (3 / 2 : ℝ) ^ 2 := by
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z 1) - 1 := by
      simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1)]
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]

private lemma swAlphaBody08_contDiff_dockAModel (t_p : ℝ) :
    ContDiff ℝ ∞ (swAlphaBody07TorusDockAModel t_p) := by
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
  have hth := hrot (fun z => t_p + z 0) torusBaseE0 (contDiff_const.add (hcoord 0))
  have hph := hrot (fun z => z 1) torusAntiE0 (hcoord 1)
  unfold swAlphaBody07TorusDockAModel torusThickMap
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).smul hth).prodMk
     ((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).smul hph))

private lemma swAlphaBody08_isCompact_wedge
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (t_p : ℝ) {lam : ℝ} (hlam1 : lam ≤ 1) :
    IsCompact (swAlphaBody08TorusWedgeA Qv hLift S1 k j t_p lam) := by
  let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK0_cl : IsClosed K0 :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hK0_cpt : IsCompact K0 := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swAlphaBody08_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  exact (hK0_cpt.image (swAlphaBody08_contDiff_dockAModel t_p).continuous).image_of_continuousOn
    (((S1.t k).htor_cd j).continuousOn.mono
      ((swAlphaBody08_wedge_sub_model t_p lam).trans ((S1.t k).htor_dom j)))

/-- **Shrunk Angular-Wedge A-Partner Torus Docking Chart + Lifted 2-Hit Finger + Two `#235` Exit Rims**:
Composes `SwAlphaBody_07`'s A-partner chart `Φ_sq` with angular wedge scaling `lam ∈ (0, 1]` and a
secondary radial squeeze `ρ_ex` so that the ENTIRE 4D docking box `Φ_sub '' U_sub` (hence the
support of `Φ_pushA` AND BOTH `#235` exit rims `A_plus, A_minus`) sits strictly inside **ANY**
prescribed open neighborhood `W_open` of `swAlphaBody08TorusWedgeA Qv hLift S1 k j t_p lam`, while
staying **100% DISJOINT from literal full-width `v6StepDKbB Qv`**! -/
theorem swAlphaBody08_torusDockA_shrink_and_twoHitFinger
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hExt : V0Stage1ExtClear S1)
    {t_p lam : ℝ} (htp_lo : -(Real.pi / 2) + 1 / 4 ≤ t_p) (htp_hi : t_p ≤ -(1 / 4))
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {W_open : Set M} (hW_open : IsOpen W_open)
    (hW_sub : swAlphaBody08TorusWedgeA Qv hLift S1 k j t_p lam ⊆ W_open) :
    let θ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    ∃ (c_tot R_v'' δ_r'' : ℝ) (Φ_sub : Euc4 → M) (Φ_pushA : SmoothDiffeo4D M)
      (A_plus A_minus : Cdx25B2RegularAnnulus M),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧
      1 < R_v'' ∧ R_v'' < 9 / 8 ∧ 0 < δ_r'' ∧ δ_r'' ≤ (R_v'' - 1) / 4 ∧
      let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
      let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
      Φ_sub '' U_sub ⊆ W_open ∧
      Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv) ∧
      (∀ x : M, x ∉ Φ_sub '' B_supp → Φ_pushA x = x) ∧
      MapsTo Φ_pushA (Φ_sub '' B_supp) (Φ_sub '' B_supp) ∧
      (∀ s₂ v₂ : ℝ, |s₂| ≤ 3 / 8 → |v₂| ≤ 1 / 16 →
        Φ_pushA (Φ_sub (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) =
          Φ_sub (WithLp.toLp 2 ![0, s₂, -(9 / 8), v₂])) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D ((lam / 32) * (q.1.2 : Euc 2) 0) θ_p.1)
            (rotAngle2D (1 / 2 + 1 / 64) torusAntiE0)
            ((R_v'' + δ_r'' * (q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D ((lam / 32) * (q.1.2 : Euc 2) 0) θ_p.1)
            (rotAngle2D (-(1 / 2) - 1 / 64) torusAntiE0)
            ((R_v'' + δ_r'' * (q.1.2 : Euc 2) 1) • q.1.1.1))) := by
  intro θ_p
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, _, _,
      hΦ_cd, hΦ_bij, hΦ_inj, hDisj_v6, hMod_iff⟩ :=
    swAlphaBody07_torusDockA_chart_and_v6KbB_clear Qv hLift hCorner_pw S1 k j l sgn hk
      hClear hExt htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ (swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq)
  -- Step 1: Compact-tube radial squeeze into `W_open` around `K_w ⊆ U_box`.
  let K_w : Set Euc4 := {z : Euc4 | |z 0| ≤ lam * (3 / 16) ∧ |z 1| ≤ 11 / 16 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKw_cl : IsClosed K_w :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKw_cpt : IsCompact K_w := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKw_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swAlphaBody08_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  let U_preW : Set Euc4 := U_box ∩ Φ_sq ⁻¹' W_open
  have hUpreW_open : IsOpen U_preW := hΦ_cd.continuousOn.isOpen_inter_preimage hUbox_open hW_open
  have hKw_sub : K_w ⊆ U_preW := fun z hz => by
    refine ⟨⟨by nlinarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    apply hW_sub
    refine ⟨swAlphaBody07TorusDockAModel t_p (Ψ_sq z), ⟨Ψ_sq z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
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
  let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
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
          (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_const.mul (hcoord 0)
            · exact hcoord 1)).prodMk (ρ_ex.contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨex_inv_cd : ContDiff ℝ ∞ Ψ_ex_inv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_const.mul (hcoord 0)
            · exact hcoord 1)).prodMk (ρ_ex.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hΨex_left : Function.LeftInverse Ψ_ex_inv Ψ_ex := fun z => by
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have h0 : Ψ_ex z 0 = lam * z 0 := rfl
    have h1 : Ψ_ex z 1 = z 1 := rfl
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
    cdx25B2_precomp_regular hUsub_open hUbox_open hΦ_cd hΦ_bij hΨex_cd.contDiffOn
      (fun z _ => hΨex_bij z)
  have hSub_sub_inter : U_sub ⊆ U_sub ∩ Ψ_ex ⁻¹' U_box := fun z hz => ⟨hz, (hΨex_in z hz).1⟩
  have hΦsub_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub := hSub_cd.mono hSub_sub_inter
  have hΦsub_bij : ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z) :=
    fun z hz => hSub_bij z (hSub_sub_inter hz)
  have hΦsub_inj : Set.InjOn Φ_sub U_sub := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΨex_inj (hΦ_inj (hΨex_in z₁ hz₁).1 (hΨex_in z₂ hz₂).1 hEq)
  have hΦsub_W : Φ_sub '' U_sub ⊆ W_open := by rintro _ ⟨z, hz, rfl⟩; exact (hΨex_in z hz).2
  have hΦsub_v6 : Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv) :=
    hDisj_v6.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact ⟨Ψ_ex z, (hΨex_in z hz).1, rfl⟩)
  have hΦsub_mod : ∀ z ∈ U_sub,
      Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := fun z hz => by
    change Φ_sq (Ψ_ex z) ∈ _ ↔ _
    rw [hMod_iff (Ψ_ex z) (hΨex_in z hz).1,
      show euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) by ext i; fin_cases i <;> rfl, hρex_le1]
  -- Step 2: Lift `SwBBPush_01` 2-hit finger diffeo + BOTH `#235` quarter-bend exit rims through `Φ_sub`.
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm_cd, hΦe_fix, hΦe_mid, _, _, _⟩ :=
    swBBPush_model2HitFingerDiffeo4D
      (R := 9 / 8) (R₁ := 17 / 16) (δ_v := 1 / 64) (ρ₁ := 1 / 16)
      (r_a := 1 / 8) (r₀ := 1 / 2) (R_b := 35 / 32) (R_c := 9 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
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
    have hsq := swAlphaBody08_euc4Snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hKsupp_cpt : IsCompact K_supp := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKsupp_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  let g_euc : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm_cd⟩
  have hg_fix : ∀ z : Euc4, z ∉ B_supp → g_euc.toEquiv z = z := fun z hz => by
    apply (hΦe_fix z _).1
    by_contra hnot; push Not at hnot
    exact hz ⟨by linarith [hnot.1], hnot.2.1, by linarith [hnot.2.2.1], hnot.2.2.2⟩
  obtain ⟨Φ_pushA, hPush_on_K, hPush_fix, hPush_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hUsub_open hBsupp_open hKsupp_cpt
      (fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩) hKsupp_sub
      hΦsub_cd hΦsub_bij hΦsub_inj g_euc hg_fix
  obtain ⟨Ap_euc, _, _, hAp_out, hAp_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Am_euc, _, _, hAm_out, hAm_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (-(1 / 2)) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have liftQ : ∀ (A_e : Cdx25B2RegularAnnulus Euc4),
      (∀ z ∈ cdx25B_annulus, A_e.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (A_e.F z)‖) →
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z ∈ cdx25B_annulus, A_M.F z = Φ_sub (A_e.F z)) ∧
        A_M.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
        Disjoint (A_M.F '' cdx25B_annulus) ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    intro A_e hAe
    obtain ⟨hW_o, hC_cd, hC_bij⟩ := cdx25B2_precomp_regular A_e.hU hUsub_open hΦsub_cd hΦsub_bij
      (contMDiffOn_iff_contDiffOn.mp A_e.hcd) (fun z hz => by simpa [chartAt_self_eq] using A_e.hbij z hz)
    refine ⟨⟨A_e.U ∩ A_e.F ⁻¹' U_sub, Φ_sub ∘ A_e.F, hW_o, fun z hz => ⟨A_e.hSub hz, (hAe z hz).1⟩,
      hC_cd, hC_bij, fun z₁ hz₁ z₂ hz₂ hEq => A_e.hinj hz₁ hz₂ (hΦsub_inj (hAe z₁ hz₁).1 (hAe z₂ hz₂).1 hEq)⟩,
      fun _ _ => rfl, by rintro _ ⟨z, hz, rfl⟩; exact ⟨A_e.F z, (hAe z hz).1, rfl⟩,
      Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩ hmod; linarith [(hΦsub_mod _ (hAe z hz).1).mp hmod, (hAe z hz).2])⟩
  have hAp_in : ∀ z ∈ cdx25B_annulus, Ap_euc.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (Ap_euc.F z)‖ := by
    intro z hz; obtain ⟨h0, h1, hlo, hhi⟩ := hAp_bds z hz
    have hs1 : |Ap_euc.F z 1| < 11 / 16 := by
      have := abs_sub_abs_le_abs_sub (Ap_euc.F z 1) (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
    exact ⟨⟨by linarith, hs1, by linarith⟩, by linarith⟩
  have hAm_in : ∀ z ∈ cdx25B_annulus, Am_euc.F z ∈ U_sub ∧ 1 < ‖euc4SndCLM (Am_euc.F z)‖ := by
    intro z hz; obtain ⟨h0, h1, hlo, hhi⟩ := hAm_bds z hz
    have hs1 : |Am_euc.F z 1| < 11 / 16 := by
      have := abs_sub_abs_le_abs_sub (Am_euc.F z 1) (-(1 / 2))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
    exact ⟨⟨by linarith, hs1, by linarith⟩, by linarith⟩
  obtain ⟨A_plus, hApM_eq, hApM_sub, hApM_disjT⟩ := liftQ Ap_euc hAp_in
  obtain ⟨A_minus, hAmM_eq, hAmM_sub, hAmM_disjT⟩ := liftQ Am_euc hAm_in
  let c_tot : ℝ := c_sq * c_ex
  let R_v'' : ℝ := 1 + c_tot * (67 / 64 - 1)
  let δ_r'' : ℝ := c_tot * (1 / 256)
  have hctot0 : 0 < c_tot := mul_pos hcsq0 hcex0
  have hctot16 : c_tot ≤ 1 / 16 := by dsimp only [c_tot]; nlinarith
  have hOut_mem : ∀ q : attachingRegion, euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
    fun q => ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2]; norm_num,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2]; norm_num,
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
  have hEval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap (rotAngle2D (lam * s₁) θ_p.1) (rotAngle2D s₂ torusAntiE0)
          ((1 + c_tot * (r_v - 1)) • u)) := fun s₁ s₂ r_v u hr hu => by
    change (S1.t k).torusMap j (torusThickMap _ _ _) = _
    congr 1
    have hsnd0 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = r_v • u := by
      ext i; fin_cases i <;> rfl
    have hsnd1 : euc4SndCLM (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) =
        (1 + c_ex * (r_v - 1)) • u := by
      have h1 : euc4SndCLM (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) =
          ρ_ex.toEquiv (r_v • u) := by dsimp only [Ψ_ex]; rw [hsnd0]; ext i; fin_cases i <;> rfl
      rw [h1, hρex_lin r_v u hr hu]
    have hsnd2 : euc4SndCLM (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) =
        (1 + c_tot * (r_v - 1)) • u := by
      have h1 : euc4SndCLM (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) =
          ρ_sq.toEquiv ((1 + c_ex * (r_v - 1)) • u) := by
        dsimp only [Ψ_sq]; rw [hsnd1]; ext i; fin_cases i <;> rfl
      rw [h1, hρ_lin (1 + c_ex * (r_v - 1)) u (by nlinarith) hu]
      congr 1; dsimp only [c_tot]; ring
    have hrot : rotAngle2D (t_p + lam * s₁) torusBaseE0 = rotAngle2D (lam * s₁) θ_p.1 := by
      rw [add_comm]; exact (swAlphaBody08_rotAngle2D_add (lam * s₁) t_p torusBaseE0).symm
    have h0 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) 0 = lam * s₁ := rfl
    have h1 : (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) 1 = s₂ := rfl
    rw [h0, h1, hsnd2, hrot]
  refine ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
    hctot0, hctot16, by dsimp [R_v'']; nlinarith, by dsimp [R_v'']; nlinarith,
    by dsimp [δ_r'']; positivity, by dsimp [R_v'', δ_r'']; nlinarith,
    hΦsub_W, hΦsub_v6, hPush_fix, hPush_maps, ?_, ?_, union_subset hApM_sub hAmM_sub,
    hApM_disjT.union_left hAmM_disjT,
    (hΦsub_v6.mono_left hApM_sub).union_left (hΦsub_v6.mono_left hAmM_sub), ?_, ?_⟩
  · intro s₂ v₂ hs₂ hv₂
    have hzK : (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂] : Euc4) ∈ K_supp :=
      ⟨by simp, by simpa using hs₂.trans (by norm_num), by simp; norm_num, by simpa using hv₂.trans (by norm_num)⟩
    rw [hPush_on_K _ hzK]; exact congrArg Φ_sub (hΦe_mid s₂ v₂ hs₂ (by linarith))
  · rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hApM_eq z₁ hz₁, hAmM_eq z₂ hz₂] at hEq
    have hEq' := congrArg (fun z : Euc4 => z 1) (hΦsub_inj (hAp_in z₁ hz₁).1 (hAm_in z₂ hz₂).1 hEq.symm)
    linarith [(abs_le.mp (hAp_bds z₁ hz₁).2.1).1, (abs_le.mp (hAm_bds z₂ hz₂).2.1).2]
  · intro q
    rw [hApM_eq _ (hOut_mem q), hAp_out q]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hEval ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) (1 / 2 + 1 / 64)
      (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1])
      (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_tot * (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 - 1) = R_v'' + δ_r'' * (q.1.2 : Euc 2) 1 := by
      dsimp only [R_v'', δ_r'']; ring
    have hang : lam * (1 / 32 * (q.1.2 : Euc 2) 0) = (lam / 32) * (q.1.2 : Euc 2) 0 := by ring
    rw [show (if true = true then (1 : ℝ) else -1) = 1 from rfl, one_mul]
    rw [hsc, hang] at h1; exact h1
  · intro q
    rw [hAmM_eq _ (hOut_mem q), hAm_out q]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h1 := hEval ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) (-(1 / 2) - 1 / 64)
      (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1) q.1.1.1 (by linarith [(abs_le.mp hq1).1])
      (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_tot * (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 - 1) = R_v'' + δ_r'' * (q.1.2 : Euc 2) 1 := by
      dsimp only [R_v'', δ_r'']; ring
    have hang : lam * (1 / 32 * (q.1.2 : Euc 2) 0) = (lam / 32) * (q.1.2 : Euc 2) 0 := by ring
    have hs_eq : -(1 / 2 : ℝ) + (-1 : ℝ) * (1 / 64 : ℝ) = -(1 / 2 : ℝ) - 1 / 64 := by norm_num
    rw [show (if false then (1 : ℝ) else -1) = -1 from rfl, hs_eq]
    rw [hsc, hang] at h1; exact h1

/-- **Simultaneous Multi-Crossing Angular-Separated A-Partner 2-Hit Fingers & `2n` `#235` Exit Rims**:
For ANY finite-per-torus A-partner crossing index family `J_A` (even when multiple crossings share
the **EXACT SAME** Stage-1 `.parallelTorus` handle `(k, j)`!), assigns geometric pairwise-disjoint
angular wedges inside `[-5/8, -1/4] ⊂ [-π/2 + 1/4, -1/4]` and produces **globally pairwise-disjoint,
locally finite, `v6StepDKbB Qv`-clear** 4D docking boxes `Φ_sub p '' U_sub ⊆ W_req p`, lifted
2-hit finger pushes `Φ_pushA p`, AND `2n` mutually-disjoint `#235` exit rims `(A_plus p, A_minus p)`! -/
theorem swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hExt : V0Stage1ExtClear S1)
    {J_A : Type} (tor_of : J_A → Σ k : Qv.Q.S.κ, Fin (S1.C k).g)
    (hpar_of : ∀ p : J_A, S1.isParTorus (tor_of p).1 (tor_of p).2)
    (hFinTor : ∀ t, {p : J_A | tor_of p = t}.Finite)
    (W_req : J_A → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, ∀ t_p lam : ℝ, -(3 / 4 : ℝ) ≤ t_p → t_p ≤ -(1 / 4) → 0 < lam → lam ≤ 1 / 4 →
      swAlphaBody08TorusWedgeA Qv hLift S1 (tor_of p).1 (tor_of p).2 t_p lam ⊆ W_req p) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
    ∃ (t_p lam c_tot R_v'' δ_r'' : J_A → ℝ) (Φ_sub : J_A → Euc4 → M)
      (Φ_pushA : J_A → SmoothDiffeo4D M) (A_plus A_minus : J_A → Cdx25B2RegularAnnulus M),
      (∀ p, -(Real.pi / 2) + 1 / 4 ≤ t_p p ∧ t_p p ≤ -(1 / 4) ∧ 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ 1 < R_v'' p ∧ R_v'' p < 9 / 8 ∧
        0 < δ_r'' p ∧ δ_r'' p ≤ (R_v'' p - 1) / 4) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : J_A => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : J_A => Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (v6StepDKbB Qv)) ∧
      (∀ p (x : M), x ∉ Φ_sub p '' B_supp → Φ_pushA p x = x) ∧
      (∀ p, MapsTo (Φ_pushA p) (Φ_sub p '' B_supp) (Φ_sub p '' B_supp)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus) ((A_minus p).F '' cdx25B_annulus)) ∧
      (∀ p, (A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus ⊆ Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus)
        ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D (1 / 2 + 1 / 64) torusAntiE0)
            ((R_v'' p + δ_r'' p * (q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D (-(1 / 2) - 1 / 64) torusAntiE0)
            ((R_v'' p + δ_r'' p * (q.1.2 : Euc 2) 1) • q.1.1.1))) := by
  classical
  intro U_sub B_supp
  have hpi := Real.pi_gt_three
  -- Step 1: Per-torus injective indexing into `ℕ` and pairwise-disjoint geometric angular intervals.
  have hIdx_ex : ∀ t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g,
      ∃ f : {p : J_A // tor_of p = t} → ℕ, Function.Injective f := fun t => by
    have : Finite {p : J_A // tor_of p = t} := (hFinTor t).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {p : J_A // tor_of p = t}
    exact ⟨fun x => (e x).val, Fin.val_injective.comp e.injective⟩
  choose fIdx hfIdx using hIdx_ex
  let idx : J_A → ℕ := fun p => fIdx (tor_of p) ⟨p, rfl⟩
  have hidx_inj : ∀ {p q : J_A}, tor_of p = tor_of q → idx p = idx q → p = q := by
    intro p q ht hEq
    have h : ∀ {t₁ t₂} (_ : t₁ = t₂) (a : {x : J_A // tor_of x = t₁})
        (b : {x : J_A // tor_of x = t₂}), fIdx t₁ a = fIdx t₂ b → a.1 = b.1 := by
      rintro t _ rfl a b hab; exact congrArg Subtype.val (hfIdx t hab)
    exact h ht ⟨p, rfl⟩ ⟨q, rfl⟩ hEq
  let t_p : J_A → ℝ := fun p => -(1 / 4 : ℝ) - (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1)
  let lam : J_A → ℝ := fun p => (1 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1)
  have hpow2 (p : J_A) : (2 : ℝ) ≤ (2 : ℝ) ^ (idx p + 1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le (idx p)))
    simpa using h
  have hlam_pos (p : J_A) : 0 < lam p := div_pos (by norm_num) (by positivity)
  have hlam_le4 (p : J_A) : lam p ≤ 1 / 4 :=
    div_le_self (by norm_num) ((by norm_num : (1 : ℝ) ≤ 2).trans (hpow2 p))
  have htp_lo75 (p : J_A) : -(3 / 4 : ℝ) ≤ t_p p := by
    have hdiv : (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1) ≤ (3 / 4 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hpow2 p)
    dsimp only [t_p]; linarith
  have htp_hi (p : J_A) : t_p p ≤ -(1 / 4 : ℝ) := by
    have hpos : (0 : ℝ) < (3 / 4 : ℝ) / (2 : ℝ) ^ (idx p + 1) := div_pos (by norm_num) (by positivity)
    dsimp only [t_p]; linarith
  have htp_lo (p : J_A) : -(Real.pi / 2) + 1 / 4 ≤ t_p p := by linarith [htp_lo75 p]
  -- Step 2: Compact wedges `K_w p` are pairwise disjoint & locally finite.
  let K_w : J_A → Set M := fun p =>
    swAlphaBody08TorusWedgeA Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p)
  have hKw_cl (p : J_A) : IsClosed (K_w p) :=
    (swAlphaBody08_isCompact_wedge Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p)
      ((hlam_le4 p).trans (by norm_num))).isClosed
  have hKw_sub_tor (p : J_A) :
      K_w p ⊆ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D :=
    Set.image_mono (swAlphaBody08_wedge_sub_model (t_p p) (lam p))
  have hKw_pw : Pairwise (Disjoint on K_w) := by
    intro p q hpq
    by_cases hk : (tor_of p).1 = (tor_of q).1
    · by_cases ht : tor_of p = tor_of q
      · -- Same `(k, j)`: disjoint angular intervals inside `(-π/2, 0)`.
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, hEq⟩, hEqM⟩
        have hEqM' : (S1.t (tor_of p).1).torusMap (tor_of p).2
            (swAlphaBody07TorusDockAModel (t_p p) z₁) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2
            (swAlphaBody07TorusDockAModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn ht (hEqM.symm.trans (congrArg _ hEq.symm))
        have hmod := (S1.t (tor_of p).1).htor_inj (tor_of p).2
          (swAlphaBody08_wedge_sub_model (t_p p) (lam p) ⟨z₁, hz₁, rfl⟩)
          (swAlphaBody08_wedge_sub_model (t_p q) (lam q) ⟨z₂, hz₂, rfl⟩) hEqM'
        have hv01 : |euc4SndCLM z₁ 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (0 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |euc4SndCLM z₁ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (1 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv02 : |euc4SndCLM z₂ 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (0 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hv12 : |euc4SndCLM z₂ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (1 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ1n : ‖rotAngle2D (z₁ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hθ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ2n : ‖rotAngle2D (z₂ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        obtain ⟨hθ1, _, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv01 hv11
        obtain ⟨hθ2, _, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv02 hv12
        have hrot_eq : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvTheta hmod
          dsimp only [swAlphaBody07TorusDockAModel] at this
          rwa [hθ1, hθ2] at this
        have ha1 : t_p p + z₁ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo p, (abs_le.mp hz₁.1).1, hlam_le4 p],
           by linarith [htp_hi p, (abs_le.mp hz₁.1).2, hlam_le4 p]⟩
        have ha2 : t_p q + z₂ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo q, (abs_le.mp hz₂.1).1, hlam_le4 q],
           by linarith [htp_hi q, (abs_le.mp hz₂.1).2, hlam_le4 q]⟩
        have hAng := swAlphaBody08_rotAngle2D_torusBaseE0_injOn ha1 ha2 hrot_eq
        have hne_idx : idx p ≠ idx q := fun h => hpq (hidx_inj ht h)
        have hdisj_int : ∀ a b : J_A, idx a < idx b → t_p a + lam a / 4 < t_p b - lam b / 4 := fun a b hlt => by
          have hpow : (2 : ℝ) * (2 : ℝ) ^ (idx a + 1) ≤ (2 : ℝ) ^ (idx b + 1) := by
            calc (2 : ℝ) * (2 : ℝ) ^ (idx a + 1) = (2 : ℝ) ^ (idx a + 2) := (pow_succ' (2 : ℝ) (idx a + 1)).symm
              _ ≤ (2 : ℝ) ^ (idx b + 1) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          have hpos_a : (0 : ℝ) < (2 : ℝ) ^ (idx a + 1) := by positivity
          have hdiv : (13 / 16 : ℝ) / (2 : ℝ) ^ (idx b + 1) ≤ (13 / 16 : ℝ) / (2 * (2 : ℝ) ^ (idx a + 1)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
          have hstep : (13 / 16 : ℝ) / (2 * (2 : ℝ) ^ (idx a + 1)) < (11 / 16 : ℝ) / (2 : ℝ) ^ (idx a + 1) := by
            rw [div_lt_div_iff₀ (by positivity) hpos_a]; nlinarith
          have hA : t_p a + lam a / 4 = -(1 / 4 : ℝ) - (11 / 16 : ℝ) / (2 : ℝ) ^ (idx a + 1) := by
            dsimp only [t_p, lam]; ring
          have hB : t_p b - lam b / 4 = -(1 / 4 : ℝ) - (13 / 16 : ℝ) / (2 : ℝ) ^ (idx b + 1) := by
            dsimp only [t_p, lam]; ring
          linarith
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · linarith [hdisj_int p q hlt, (abs_le.mp hz₁.1).2, (abs_le.mp hz₂.1).1]
        · linarith [hdisj_int q p hgt, (abs_le.mp hz₂.1).2, (abs_le.mp hz₁.1).1]
      · -- Same `k`, distinct `j`: `(S1.t k).htor_pw`.
        have hdisj_k : ∀ {k₁ k₂ : Qv.Q.S.κ} (j₁ : Fin (S1.C k₁).g) (j₂ : Fin (S1.C k₂).g),
            k₁ = k₂ → (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
            Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
              ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
          rintro k _ j₁ j₂ rfl hne; exact (S1.t k).htor_pw fun h => hne (by rw [h])
        exact (hdisj_k (tor_of p).2 (tor_of q).2 hk ht).mono (hKw_sub_tor p) (hKw_sub_tor q)
    · -- Distinct `k`: `S1.torus_pw_cross`.
      exact (S1.torus_pw_cross hk).mono
        ((hKw_sub_tor p).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2))
        ((hKw_sub_tor q).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of q).1).torusMap j '' modelPuncturedTorus4D) (tor_of q).2))
  -- Step 3: Locally-finite open control neighborhoods `N_k ⊇ S1.T k` + pairwise-disjoint `V_sep p`.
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
        have hyT : y ∈ (S1.T k).stage.toThickened.thickening :=
          (S1.T k).stage.toThickened.bdry_subset hy
        exact ⟨y, hN_sub k hyT, hyT⟩) hN_diam
  have hFin_k : ∀ k : Qv.Q.S.κ, {p : J_A | (tor_of p).1 = k}.Finite := fun k => by
    have hEq : {p : J_A | (tor_of p).1 = k} = ⋃ j : Fin (S1.C k).g, {p : J_A | tor_of p = ⟨k, j⟩} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨h ▸ (tor_of p).2, Sigma.ext h (by cases h; rfl)⟩, fun ⟨j, hj⟩ => by rw [hj]⟩
    rw [hEq]; exact Set.finite_iUnion fun j => hFinTor ⟨k, j⟩
  have hN_pull_lf : LocallyFinite (fun p : J_A => N (tor_of p).1) := fun x => by
    obtain ⟨U, hUx, hFin⟩ := hN_lf x
    refine ⟨U, hUx, ?_⟩
    have hSub : {p : J_A | (N (tor_of p).1 ∩ U).Nonempty} ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ | (N k ∩ U).Nonempty}, {p : J_A | (tor_of p).1 = k} := fun p hp =>
      Set.mem_biUnion hp rfl
    exact (hFin.biUnion fun k _ => hFin_k k).subset hSub
  have hKw_sub_N (p : J_A) : K_w p ⊆ N (tor_of p).1 :=
    (hKw_sub_tor p).trans
      ((Set.subset_iUnion (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2).trans
        (subset_union_right.trans (by rw [← S1.stage1_thickening_eq (tor_of p).1]; exact hN_sub (tor_of p).1)))
  have hKw_lf : LocallyFinite K_w := hN_pull_lf.subset hKw_sub_N
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hKw_cl hKw_pw hKw_lf
  -- Step 4: Instantiate `swAlphaBody08_torusDockA_shrink_and_twoHitFinger` on EVERY `p : J_A`.
  have hOne (p : J_A) :
      ∃ (c_tot R_v'' δ_r'' : ℝ) (Φ_sub : Euc4 → M) (Φ_pushA : SmoothDiffeo4D M)
        (A_plus A_minus : Cdx25B2RegularAnnulus M),
        0 < c_tot ∧ c_tot ≤ 1 / 16 ∧ 1 < R_v'' ∧ R_v'' < 9 / 8 ∧ 0 < δ_r'' ∧ δ_r'' ≤ (R_v'' - 1) / 4 ∧
        Φ_sub '' U_sub ⊆ V_sep p ∩ W_req p ∩ N (tor_of p).1 ∧
        Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv) ∧
        (∀ x : M, x ∉ Φ_sub '' B_supp → Φ_pushA x = x) ∧
        MapsTo Φ_pushA (Φ_sub '' B_supp) (Φ_sub '' B_supp) ∧
        Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
        A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus ⊆ Φ_sub '' U_sub ∧
        Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
          ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D) ∧
        Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
        (∀ q : attachingRegion,
          A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
              (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
              (rotAngle2D (1 / 2 + 1 / 64) torusAntiE0)
              ((R_v'' + δ_r'' * (q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
              (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
              (rotAngle2D (-(1 / 2) - 1 / 64) torusAntiE0)
              ((R_v'' + δ_r'' * (q.1.2 : Euc 2) 1) • q.1.1.1))) := by
    cases hk : S1.kind (tor_of p).1 (tor_of p).2 with
    | localFill =>
      exfalso; have hp := hpar_of p
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
    | parallelTorus l sgn α ρ hα hρ hρ' hA hB =>
      obtain ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
        h1, h2, h3, h4, h5, h6, hW, hv6, hfix, hmaps, _, hdisj, hsubU, hdisjT, hdisjV, hp_out, hm_out⟩ :=
        swAlphaBody08_torusDockA_shrink_and_twoHitFinger Qv hLift hCorner_pw S1
          (tor_of p).1 (tor_of p).2 l sgn hk hClear hExt (htp_lo p) (htp_hi p)
          (hlam_pos p) ((hlam_le4 p).trans (by norm_num))
          (((hVsep_open p).inter (hW_open p)).inter (hN_open (tor_of p).1))
          (subset_inter (subset_inter (hVsep_sub p) (hW_sub p (t_p p) (lam p) (htp_lo75 p) (htp_hi p)
            (hlam_pos p) (hlam_le4 p))) (hKw_sub_N p))
      exact ⟨c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
        h1, h2, h3, h4, h5, h6, hW, hv6, hfix, hmaps, hdisj, hsubU, hdisjT, hdisjV, hp_out, hm_out⟩
  choose c_tot R_v'' δ_r'' Φ_sub Φ_pushA A_plus A_minus hProps using hOne
  refine ⟨t_p, lam, c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
    fun p => ⟨htp_lo p, htp_hi p, hlam_pos p, hlam_le4 p⟩,
    fun p => ⟨(hProps p).1, (hProps p).2.1, (hProps p).2.2.1, (hProps p).2.2.2.1,
      (hProps p).2.2.2.2.1, (hProps p).2.2.2.2.2.1⟩,
    fun p => (hProps p).2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_right),
    fun p q hpq => (hVsep_pw hpq).mono
      ((hProps p).2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left))
      ((hProps q).2.2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left)),
    hN_pull_lf.subset fun p => (hProps p).2.2.2.2.2.2.1.trans inter_subset_right,
    fun p => (hProps p).2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hProps p).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end APartnerSimultaneousSeparation

/-! ## Section 2: Zero-Puncture Core Union Closedness & Simultaneous Mixed A+B All-Positive-Branch `P₁` Bases -/

section CombinedABPositiveBranchBases

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- The union of all zero-puncture original cap cores (`Sel.P z = ∅`) is ALWAYS closed in `M`! -/
theorem swAlphaBody08_isClosed_emptyBranchCores
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) :
    IsClosed (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
      Set.range (G.C z.1).disc.core) := by
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((G.lf.comp_injective Subtype.val_injective).subset
    fun z => (G.C z.1).disc.range_core_subset).isClosed_iUnion
    fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed

/-- **Single Positive-Branch Mixed A+B `P₁` Pre-Puncture Base Cap (`swAlphaBody08_singleBranch_mixedAB_P1Base`)**:
Unites A-partner (`isB i = false`, 100% `v6StepDKbB Qv`-clear, zero wall patch) and B-partner
(`isB i = true`, generalized-affine real-wall patches from `SwV3BGlue_05` / `Sub24Seal_07` via
`SwBBPush_06`) on ONE positive branch `x`, automatically preserving avoidance of ALL 6
`swBBPush06ParBranchP1Obs sep x` obstacles, ALL zero-puncture original cap cores `Sel.P z = ∅`,
and ANY extra closed obstacle `Z_extra`, inside open branch room `U_env` (`HasControlDiameter r
(extra05E_r1BodyRadius η_fill)`), with ALL THREE `V3B` pre-puncture invariants + smooth `ρ_ext`! -/
theorem swAlphaBody08_singleBranch_mixedAB_P1Base
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    {Z_extra U_env : Set M} (hZ_cl : IsClosed Z_extra) (hU_open : IsOpen U_env)
    (hU_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) U_env)
    (hC_P1 : Disjoint (Set.range C.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra))
    (hC_emp : ∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
      Disjoint (Set.range (G.C z.1).disc.core) (Set.range C.disc.framing))
    (hC_U : Set.range C.disc.framing ⊆ U_env)
    {g m : ℕ} (isB : Fin m → Bool)
    {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall : Fin m → ℝ)
    (hr0 : ∀ i, isB i = true → 0 < r_wall i)
    (hrM : ∀ i, isB i = true → r_wall i < R_mid i)
    (hMo : ∀ i, isB i = true → R_mid i < R_out i)
    (hoW : ∀ i, isB i = true → R_out i ≤ R_wall i)
    (hc_in : ∀ i, isB i = true → ‖c i‖ + R_wall i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m =>
      isB i₁ = true → isB i₂ = true → R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), isB i = true → R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (A_of : Fin m → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ i, isB i = true → |θ_of i| ≤ 3 / 4)
    (he0_of : ∀ i, isB i = true → e_of i ≠ 0)
    (he_of : ∀ i, isB i = true → |e_of i| ≤ 1 / 4)
    (hdet_of : ∀ i, isB i = true → swBBPush03Det2 (A_of i) ≠ 0)
    (hbox_in : ∀ i, isB i = true → ∀ u' : Euc 2, ‖u' - c i‖ < R_out i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of i) (c i))
    (hseg_strict : ∀ i, isB i = true →
      Real.sqrt ((1 - Real.sin (θ_of i) ^ 2) * (A_of i 0 0 ^ 2 + A_of i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of i)| < r_wall i)
    (hcore_eq : ∀ i, isB i = true → ∀ u' : Euc 2, ‖u' - c i‖ < R_out i →
      swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', 0)) = C.disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ i, isB i = true → ∀ u' : Euc 2, u' ∈ closedBall (c i) (r_wall i) → ∀ n : ClosedD2,
      let pt := swBBPush06GenAffineWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (A_of i) (c i)
        (euc2ProdToEuc4 (u', n.1))
      pt ∉ (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) ∧
      (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
        pt ∉ Set.range (G.C z.1).disc.core) ∧
      pt ∈ U_env)
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, isB i = true → R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D (extra05E_sub25_parBdry x)) (ρ_ext : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, isB i = true → R_out i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      Set.range C'.disc.framing ⊆ U_env ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C'.disc.framing) ∧
      Disjoint (Set.range C'.disc.framing) Z_extra ∧
      (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
        Disjoint (Set.range (G.C z.1).disc.core) (Set.range C'.disc.framing)) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.framing) (s2bLocalFillGropeUnion S1) ∧
      Disjoint (Set.range C'.disc.framing) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l →
        Disjoint (Set.range C'.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ m' : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
      (∀ m' : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.framing) ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  classical
  let Z_emp : Set M := ⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
    Set.range (G.C z.1).disc.core
  have hZemp_cl : IsClosed Z_emp := swAlphaBody08_isClosed_emptyBranchCores G Sel
  let eB := Fintype.equivFin {i : Fin m // isB i = true}
  let idxB : Fin (Fintype.card {i : Fin m // isB i = true}) → Fin m := fun k => (eB.symm k).1
  have hisB : ∀ k, isB (idxB k) = true := fun k => (eB.symm k).2
  have hC_P1' : Disjoint (Set.range C.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ (Z_extra ∪ Z_emp)) := by
    refine (hC_P1.mono_right subset_union_left).union_right ((hC_P1.mono_right subset_union_right).union_right ?_)
    exact Set.disjoint_iUnion_right.mpr fun z => (hC_emp z).symm
  obtain ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore', hext', hSubU, hDiam, hDisjZ,
      hS1f, hLF, hOCown, hOCf, hMB, hCr, hOut, hFib, hPath⟩ :=
    swBBPush06_actualParBranch_pure2DCore_to_P1Base hFull sep x C
      (hZ_cl.union hZemp_cl) hU_open hU_diam hC_P1' hC_U
      hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj
      (fun k => c (idxB k)) (fun k => r_wall (idxB k)) (fun k => R_mid (idxB k))
      (fun k => R_out (idxB k)) (fun k => R_wall (idxB k))
      (fun k => hr0 (idxB k) (hisB k)) (fun k => hrM (idxB k) (hisB k))
      (fun k => hMo (idxB k) (hisB k)) (fun k => hoW (idxB k) (hisB k))
      (fun k => hc_in (idxB k) (hisB k))
      (fun k₁ k₂ hne => hc_disj (fun h => hne (eB.symm.injective (Subtype.ext h))) (hisB k₁) (hisB k₂))
      (fun k j => hc_avoid_u (idxB k) j (hisB k))
      (fun k => l_of (idxB k)) (fun k => θ_of (idxB k)) (fun k => θ₀_of (idxB k))
      (fun k => e_of (idxB k)) (fun k => A_of (idxB k))
      (fun k => hθ_of (idxB k) (hisB k)) (fun k => he0_of (idxB k) (hisB k))
      (fun k => he_of (idxB k) (hisB k)) (fun k => hdet_of (idxB k) (hisB k))
      (fun k => hbox_in (idxB k) (hisB k)) (fun k => hseg_strict (idxB k) (hisB k))
      (fun k => hcore_eq (idxB k) (hisB k))
      (fun k u' hu n => by
        obtain ⟨h1, h2, h3⟩ := hDock_clear (idxB k) (hisB k) u' hu n
        refine ⟨?_, h3⟩
        rintro (hP | hZ | hE)
        · exact h1 (Or.inl hP)
        · exact h1 (Or.inr hZ)
        · rcases Set.mem_iUnion.mp hE with ⟨z, hz⟩; exact h2 z hz)
      (fun u' hu'1 hu'p hout v => hOutside_C u' hu'1 hu'p
        (fun i hiB => by simpa [idxB] using hout (eB ⟨i, hiB⟩)) v)
  refine ⟨C', ρ_ext, hρ_cd, hρ_bd, hρ_bdy, hcore',
    fun z hz => hext' z fun k => hz (idxB k) (hisB k),
    hSubU, hDiam, hDisjZ.mono_right subset_union_left,
    fun z => ((hDisjZ.mono_right subset_union_right).mono_right (Set.subset_iUnion _ z)).symm,
    hS1f, hLF, hOCown, hOCf, hMB, hCr, hOut, hFib, hPath⟩

/-- **Simultaneous All-Positive-Branches (`∀ x : Ipos`) Pairwise-Disjoint Mixed A+B `P₁` Base Caps**:
Upgrades an entire positive-branch family (`x : {x : I // Sel.P x ≠ ∅}`) sitting inside pairwise-disjoint
open rooms `U_env x` simultaneously into `∀ x : Ipos, (C' x, ρ_ext x)` carrying:
- Global **pairwise disjointness** `Pairwise (Disjoint on fun x : Ipos => Set.range (C' x).disc.framing)`,
- Global **zero-puncture original cap core avoidance** (for `CdxSolUltra_04C`!),
- ALL 6 per-branch `SwV3BSub32P1Good` obstacle clearances + `HasControlDiameter r (extra05E_r1BodyRadius η_fill)`,
- ALL THREE `V3B` pre-puncture invariants + smooth `ρ_ext x` ready for `Sub24_08D` / `SwV3BSub32_04`! -/
theorem swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (U_env : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hU_open : ∀ x, IsOpen (U_env x))
    (hU_pw : Pairwise (Disjoint on U_env))
    (hU_diam : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (U_env x))
    (Z_extra : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hZ_cl : ∀ x, IsClosed (Z_extra x))
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (hC_P1 : ∀ x, Disjoint (Set.range (C x).disc.framing) (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x))
    (hC_emp : ∀ x (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅}),
      Disjoint (Set.range (G.C z.1).disc.core) (Set.range (C x).disc.framing))
    (hC_U : ∀ x, Set.range (C x).disc.framing ⊆ U_env x)
    (g m : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (isB : ∀ x, Fin (m x) → Bool)
    (R_src R_bdy : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc_lt : ∀ x, R_src x < R_bdy x) (hRb1 : ∀ x, R_bdy x < 1)
    (u_p : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j)
    (hu_in : ∀ x j, ‖u_p x j‖ + δ x j < R_src x)
    (hu_disj : ∀ x, Pairwise fun j₁ j₂ : Fin (g x) => δ x j₁ + δ x j₂ < ‖u_p x j₁ - u_p x j₂‖)
    (c : ∀ x, Fin (m x) → Euc 2) (r_wall R_mid R_out R_wall : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, isB x i = true → 0 < r_wall x i)
    (hrM : ∀ x i, isB x i = true → r_wall x i < R_mid x i)
    (hMo : ∀ x i, isB x i = true → R_mid x i < R_out x i)
    (hoW : ∀ x i, isB x i = true → R_out x i ≤ R_wall x i)
    (hc_in : ∀ x i, isB x i = true → ‖c x i‖ + R_wall x i < R_src x)
    (hc_disj : ∀ x, Pairwise fun i₁ i₂ : Fin (m x) =>
      isB x i₁ = true → isB x i₂ = true → R_wall x i₁ + R_wall x i₂ < ‖c x i₁ - c x i₂‖)
    (hc_avoid_u : ∀ x (i : Fin (m x)) (j : Fin (g x)), isB x i = true → R_wall x i + δ x j < ‖c x i - u_p x j‖)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (A_of : ∀ x, Fin (m x) → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ x i, isB x i = true → |θ_of x i| ≤ 3 / 4)
    (he0_of : ∀ x i, isB x i = true → e_of x i ≠ 0)
    (he_of : ∀ x i, isB x i = true → |e_of x i| ≤ 1 / 4)
    (hdet_of : ∀ x i, isB x i = true → swBBPush03Det2 (A_of x i) ≠ 0)
    (hbox_in : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of x i) (c x i))
    (hseg_strict : ∀ x i, isB x i = true →
      Real.sqrt ((1 - Real.sin (θ_of x i) ^ 2) * (A_of x i 0 0 ^ 2 + A_of x i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of x i)| < r_wall x i)
    (hcore_eq : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i) (A_of x i) (c x i)
        (euc2ProdToEuc4 (u', 0)) = (C x).disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ x i, isB x i = true → ∀ u' : Euc 2, u' ∈ closedBall (c x i) (r_wall x i) →
      ∀ n : ClosedD2,
        let pt := swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (A_of x i) (c x i) (euc2ProdToEuc4 (u', n.1))
        pt ∉ (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x) ∧
        (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
          pt ∉ Set.range (G.C z.1).disc.core) ∧
        pt ∈ U_env x)
    (hOutside_C : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
      (∀ i : Fin (m x), isB x i = true → R_mid x i ≤ ‖u' - c x i‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
        SmoothCap4D (extra05E_sub25_parBdry x.1))
      (ρ_ext : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Euc 2 → ℝ),
      Pairwise (Disjoint on fun x => Set.range (C' x).disc.framing) ∧
      (∀ (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅})
        (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
        Disjoint (Set.range (G.C z.1).disc.core) (Set.range (C' x).disc.framing)) ∧
      (∀ x, ContDiff ℝ ∞ (ρ_ext x) ∧
        (∀ u, 0 < ρ_ext x u ∧ ρ_ext x u ≤ 1) ∧
        (∀ u, R_bdy x ≤ ‖u‖ → ρ_ext x u = 1) ∧
        (∀ u : ClosedD2, (C' x).disc.core u = (C x).disc.core u) ∧
        (∀ z : Euc4, (∀ i : Fin (m x), isB x i = true → R_out x i ≤ ‖euc4FstCLM z - c x i‖) →
          (C' x).disc.extMap z =
            (C x).disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext x (euc4FstCLM z) • euc4SndCLM z))) ∧
        Set.range (C' x).disc.framing ⊆ U_env x ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range (C' x).disc.framing) ∧
        Disjoint (Set.range (C' x).disc.framing) (Z_extra x) ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (Set.range (C' x).disc.framing) (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (Set.range (C' x).disc.framing) (s2bLocalFillGropeUnion S1) ∧
        Disjoint (Set.range (C' x).disc.framing) ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (Set.range (C' x).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (Set.range (C' x).disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (Set.range (C' x).disc.framing) ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (∀ (u' : Euc 2) (v : ClosedD2), R_src x ≤ ‖u'‖ → ‖u'‖ < 1 →
          (C' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
        (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
          ∀ v : ClosedD2,
            (C' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
              (C' x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
        (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
          (∀ j : Fin (g x), δ x j < ‖u₀' - u_p x j‖) → (∀ j : Fin (g x), δ x j < ‖u₁' - u_p x j‖) →
          (C' x).disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
          (C' x).disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
          ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
            ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin (g x), δ x j < ‖β s - u_p x j‖) ∧
              (C' x).disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv)) := by
  classical
  have hEach (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) :=
    swAlphaBody08_singleBranch_mixedAB_P1Base hFull sep G Sel x.1 (C x)
      (hZ_cl x) (hU_open x) (hU_diam x) (hC_P1 x) (hC_emp x) (hC_U x) (isB x)
      (hRsrc_lt x) (hRb1 x) (u_p x) (δ x) (hδ0 x) (hu_in x) (hu_disj x)
      (c x) (r_wall x) (R_mid x) (R_out x) (R_wall x)
      (hr0 x) (hrM x) (hMo x) (hoW x) (hc_in x) (hc_disj x) (hc_avoid_u x)
      (l_of x) (θ_of x) (θ₀_of x) (e_of x) (A_of x)
      (hθ_of x) (he0_of x) (he_of x) (hdet_of x) (hbox_in x) (hseg_strict x)
      (hcore_eq x) (hDock_clear x) (hOutside_C x)
  choose C' ρ_ext hProps using hEach
  refine ⟨C', ρ_ext,
    fun x y hxy => (hU_pw hxy).mono (hProps x).2.2.2.2.2.1 (hProps y).2.2.2.2.2.1,
    fun z x => (hProps x).2.2.2.2.2.2.2.2.1 z,
    fun x => ?_⟩
  rcases hProps x with ⟨p1, p2, p3, p4, p5, p6, p7, p8, _, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩

end CombinedABPositiveBranchBases

#print axioms swAlphaBody08_torusDockA_shrink_and_twoHitFinger
#print axioms swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims
#print axioms swAlphaBody08_isClosed_emptyBranchCores
#print axioms swAlphaBody08_singleBranch_mixedAB_P1Base
#print axioms swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases

end Poincare4DModern.Core
