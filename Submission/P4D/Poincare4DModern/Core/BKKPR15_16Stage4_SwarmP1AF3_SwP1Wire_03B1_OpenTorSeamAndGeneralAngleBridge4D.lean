/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03A1_HelpersAndSeamCrossRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Open-Torus Seam Room & Generalized Angle Bridge (`SwP1Wire_03B1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B1_OpenTorSeamAndGeneralAngleBridge4D`)

Compact (`≤ 26 KB`) helper layer delivering the three `#463` upgrades (`W1/W2/W3`) cleanly on top
of compiled `SwP1Wire_03A1` & `SwP1Wire_02` without modifying `03A1/03A/03`:
1. **`swP1Wire03B_rotAngle2D_inj_Ioo`**, **`swP1Wire03B_torAngleChart_not_mem_basisAB`**,
   **`swP1Wire03B_torusChordMap_not_mem_basisAB`**:
   Exact angle-chart characterization on `(-(π - 1/8), π - 1/8)²` avoiding the `1/8`-wide bands
   `range torusBasisAMap ∪ range torusBasisBMap`.
2. **`swP1Wire03B_seamCross_and_extRoom_openTor`** (`W1`):
   Wraps `SwP1Wire_03A1.swP1Wire03_seamCross_and_extRoom` via a compact `B_ab` thickening mask so
   `Z_ext` only needs to avoid `modelPuncturedTorus4D \ (range torusBasisAMap ∪ range torusBasisBMap)`.
3. **`swP1Wire03B_general_exitRim_to_targetAngle_euc4`** (`W2 + W3`):
   Generalized Euclidean shell bridge for arbitrary `(θ_exit, φ_exit)` with `-π + 3/8 ≤ θ_exit ≤ 7/16`,
   `|φ_exit| < π - 1/4`, and `1/2 ≤ |θ_exit| ∨ 1/2 ≤ |φ_exit|` (supporting BOTH A-partner and real
   B-partner `swV3BGlue06ThetaAng` exits), keeping `K_ang ⊆ (-(π - 1/8), π - 1/8)²` and exporting
   sharp `W3` entrance-side separation (`R_v - δ_qb ≤ ‖v‖` everywhere, and
   `R_v + δ_r / 4 < ‖v‖ ∨ 0 ≤ s_dir * (exitCoord - exitAng)` with strict `0 <` on `cdx25B_openAnnulus`).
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

section OpenTorAndGeneralAngle

/-- `rotAngle2D · torusBaseE0` is injective on `(-π, π)`. -/
theorem swP1Wire03B_rotAngle2D_inj_Ioo {t₁ t₂ : ℝ}
    (ht₁ : |t₁| < Real.pi) (ht₂ : |t₂| < Real.pi)
    (hEq : rotAngle2D t₁ torusBaseE0 = rotAngle2D t₂ torusBaseE0) :
    t₁ = t₂ := by
  have hc : Real.cos t₁ = Real.cos t₂ := by
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    simpa [rotAngle2D_torusBaseE0] using h0
  have hs : Real.sin t₁ = Real.sin t₂ := by
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simpa [rotAngle2D_torusBaseE0] using h1
  have habs : |t₁| = |t₂| := by
    rw [← Real.cos_abs t₁, ← Real.cos_abs t₂] at hc
    exact Real.injOn_cos ⟨abs_nonneg t₁, ht₁.le⟩ ⟨abs_nonneg t₂, ht₂.le⟩ hc
  rcases abs_eq_abs.mp habs with h | h
  · exact h
  · rw [h, Real.sin_neg] at hs
    have hsin0 : Real.sin t₂ = 0 := by linarith
    have ht₂_eq : t₂ = 0 := by
      rcases lt_trichotomy t₂ 0 with hlt | rfl | hgt
      · have hpos : 0 < Real.sin (-t₂) :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp ht₂).1])
        rw [Real.sin_neg, hsin0, neg_zero] at hpos; linarith
      · rfl
      · have hpos : 0 < Real.sin t₂ := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp ht₂).2
        linarith
    rw [h, ht₂_eq, neg_zero]

private lemma swP1Wire03B_cos_band_sep {x t : ℝ} (hx : |x| < Real.pi - 1 / 8) (ht : |t| ≤ 1 / 8) :
    -Real.cos t < Real.cos x := by
  have hpi := Real.pi_gt_three
  have h1 : Real.cos (1 / 8 : ℝ) ≤ Real.cos |t| :=
    Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg t, by linarith⟩ ⟨by norm_num, by linarith⟩ ht
  rw [Real.cos_abs] at h1
  have h2 : Real.cos (Real.pi - 1 / 8) < Real.cos |x| :=
    Real.strictAntiOn_cos ⟨abs_nonneg x, by linarith⟩ ⟨by linarith, by linarith⟩ hx
  rw [Real.cos_abs, Real.cos_pi_sub] at h2
  linarith

/-- On `(-(π - 1/8), π - 1/8)² × ClosedD2`, `sub24Prot_torAngleChart` strictly avoids
`Set.range torusBasisAMap ∪ Set.range torusBasisBMap`. -/
theorem swP1Wire03B_torAngleChart_not_mem_basisAB {a v : Euc 2}
    (ha0 : |a 0| < Real.pi - 1 / 8) (ha1 : |a 1| < Real.pi - 1 / 8) (hv : ‖v‖ ≤ 1) :
    sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∉
      Set.range torusBasisAMap ∪ Set.range torusBasisBMap := by
  have hinv := torusThickInv_leftInverse
    (θ := rotAngle2D (a 0) torusBaseE0) (φ := rotAngle2D (a 1) torusBaseE0) (v := v)
    (by rw [norm_rotAngle2D, norm_torusBaseE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv
  rintro (⟨p, hp⟩ | ⟨p, hp⟩)
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hinv2 := torusThickInv_leftInverse
      (θ := p.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hφ : rotAngle2D (a 1) torusBaseE0 = rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 := by
      rw [← hinv.2.1, ← hinv2.2.1]
      exact congrArg torusThickInvPhi hp.symm
    have h0 := congrArg (fun w : Euc 2 => w 0) hφ
    simp only [rotAngle2D, torusBaseE0, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, mul_neg] at h0
    linarith [swP1Wire03B_cos_band_sep ha1 ht]
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hinv2 := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (φ := p.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hθ : rotAngle2D (a 0) torusBaseE0 = rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 := by
      rw [← hinv.1, ← hinv2.1]
      exact congrArg torusThickInvTheta hp.symm
    have h0 := congrArg (fun w : Euc 2 => w 0) hθ
    simp only [rotAngle2D, torusBaseE0, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, mul_neg] at h0
    linarith [swP1Wire03B_cos_band_sep ha0 ht]

/-- `torusChordMap (euc2ProdToEuc4 (q, v))` with `‖q‖ ≤ 3/8` and `‖v‖ ≤ 1` strictly avoids
`Set.range torusBasisAMap ∪ Set.range torusBasisBMap`. -/
theorem swP1Wire03B_torusChordMap_not_mem_basisAB {q v : Euc 2}
    (hq : ‖q‖ ≤ 3 / 8) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∉
      Set.range torusBasisAMap ∪ Set.range torusBasisBMap := by
  have hpi := Real.pi_gt_three
  have hq0 : |q 0| ≤ 3 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq
  have hq1 : |q 1| ≤ 3 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq
  have hinv := torusThickInv_leftInverse
    (θ := chordS1 (q 0)) (φ := chordS1 (q 1)) (v := v)
    (norm_chordS1 (hq0.trans (by norm_num)))
    (norm_chordS1 (hq1.trans (by norm_num))) hv
  have hch_pos : ∀ {s : ℝ}, |s| ≤ 3 / 8 → 0 < (chordS1 s) 0 := fun {s} hs => by
    simp only [chordS1, Matrix.cons_val_zero]
    have hsq : s ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    linarith
  have hanti_neg : ∀ {t : ℝ}, |t| ≤ 1 / 8 → (rotAngle2D t torusAntiE0) 0 < 0 := fun {t} ht => by
    simp only [rotAngle2D, torusAntiE0, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    linarith
  rintro (⟨p, hp⟩ | ⟨p, hp⟩)
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hinv2 := torusThickInv_leftInverse
      (θ := p.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hφ : chordS1 (q 1) = rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 := by
      rw [← hinv.2.1, ← hinv2.2.1]
      exact congrArg torusThickInvPhi hp.symm
    have h0 := congrArg (fun w : Euc 2 => w 0) hφ
    linarith [hch_pos hq1, hanti_neg ht]
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hinv2 := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (φ := p.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hθ : chordS1 (q 0) = rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 := by
      rw [← hinv.1, ← hinv2.1]
      exact congrArg torusThickInvTheta hp.symm
    have h0 := congrArg (fun w : Euc 2 => w 0) hθ
    linarith [hch_pos hq0, hanti_neg ht]

end OpenTorAndGeneralAngle

section OpenTorSeamRoom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

private lemma swP1Wire03B_torusBasis_mem_model :
    Set.range torusBasisAMap ∪ Set.range torusBasisBMap ⊆ modelPuncturedTorus4D := by
  have hpi := Real.pi_gt_three
  have hanti_dist : ∀ {t : ℝ}, |t| ≤ 1 / 8 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := fun {t} ht => by
    have h0 : (rotAngle2D t torusAntiE0 - torusBaseE0) 0 ≤ -1 := by
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
      linarith
    have hsq : 1 ≤ ((rotAngle2D t torusAntiE0 - torusBaseE0) 0) ^ 2 := by nlinarith
    have hle : ((rotAngle2D t torusAntiE0 - torusBaseE0) 0) ^ 2 ≤
        ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have h1 : |(rotAngle2D t torusAntiE0 - torusBaseE0) 0| ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      rw [← sq_abs ((rotAngle2D t torusAntiE0 - torusBaseE0) 0)]
      nlinarith [abs_nonneg ((rotAngle2D t torusAntiE0 - torusBaseE0) 0), norm_nonneg (rotAngle2D t torusAntiE0 - torusBaseE0)]
    linarith
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    refine ⟨((⟨p.1.1.1, p.2⟩,
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2
    linarith [hanti_dist ht, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  · have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      have hp0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
        ⟨p.1.1.1, p.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖p.1.1.1 - torusBaseE0‖ ^ 2
    linarith [hanti_dist ht, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

private lemma swP1Wire03B_isCompact_torusBasisAB :
    IsCompact (Set.range torusBasisAMap ∪ Set.range torusBasisBMap) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hAtt_cl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
    isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAtt_cl.isCompact
  have hrot_cont : ∀ {α : Type} [TopologicalSpace α] (f : α → ℝ) (v₀ : Euc 2),
      Continuous f → Continuous (fun x => rotAngle2D (f x) v₀) := fun f v₀ hf => by
    have hEq : (fun x => rotAngle2D (f x) v₀) = fun x =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (f x) * v₀ 0 - Real.sin (f x) * v₀ 1,
          Real.sin (f x) * v₀ 0 + Real.cos (f x) * v₀ 1] := by
      funext x; ext i; fin_cases i <;> rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((Real.continuous_cos.comp hf).mul continuous_const).sub ((Real.continuous_sin.comp hf).mul continuous_const)
    · exact ((Real.continuous_sin.comp hf).mul continuous_const).add ((Real.continuous_cos.comp hf).mul continuous_const)
  have hthick_cont : ∀ {α : Type} [TopologicalSpace α] (fθ fφ fv : α → Euc 2),
      Continuous fθ → Continuous fφ → Continuous fv → Continuous (fun x => torusThickMap (fθ x) (fφ x) (fv x)) :=
    fun fθ fφ fv hθ hφ hv => by
      have hEq : (fun x => torusThickMap (fθ x) (fφ x) (fv x)) = fun x =>
          euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * fv x 0) • fθ x, (1 + (1 / 4 : ℝ) * fv x 1) • fφ x) := rfl
      rw [hEq]
      refine euc2ProdToEuc4CLM.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp hv))).smul hθ
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp hv))).smul hφ
  have hp1 : Continuous (fun p : attachingRegion => p.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hp20 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * p.1.2.1 0) :=
    continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hp21 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * p.1.2.1 1) :=
    continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hcontA : Continuous torusBasisAMap :=
    hthick_cont _ _ _ hp1 (hrot_cont _ _ hp20) (hrot_cont _ _ hp21)
  have hcontB : Continuous torusBasisBMap :=
    hthick_cont _ _ _ (hrot_cont _ _ hp20) hp1 (hrot_cont _ _ hp21)
  exact (isCompact_range hcontA).union (isCompact_range hcontB)

/-- **`W1` Seam-Crossing Exterior Room Avoiding Only Open Torus (`swP1Wire03B_seamCross_and_extRoom_openTor`)**:
Exact drop-in upgrade of `SwP1Wire_03A1.swP1Wire03_seamCross_and_extRoom` where `Z_ext` ONLY
needs to clear `K_retHalf` and `(S1.t k).torusMap j '' (modelPuncturedTorus4D \ (range torusBasisAMap ∪ range torusBasisBMap))`
(so `G.C y` framings & route caps pass directly into `Z_ext`!). -/
theorem swP1Wire03B_seamCross_and_extRoom_openTor
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retHalf : Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))) Z_ext)
    (hZext_torOpen : Disjoint ((S1.t k).torusMap j ''
      (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap))) Z_ext) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • torusBaseE0
    ∃ (b_q : Bool) (η_s r_tor ε_cross : ℝ) (V_B_own : Set Euc4),
      0 < η_s ∧ η_s ≤ 1 / 2048 ∧ 0 < r_tor ∧ 0 < ε_cross ∧ ε_cross < 1 / 8 ∧
      IsOpen V_B_own ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B V_B_own ∧
      (∀ w ∈ V_B_own, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B w) ∘ Φ_B) w)) ∧
      Set.InjOn Φ_B V_B_own ∧
      Set.InjOn ((S1.t k).torusMap j) (Metric.thickening r_tor modelPuncturedTorus4D) ∧
      (let u_out := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
       ‖u_out‖ < 1 / 2 ∧ ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u_out - (S1.C k).u i‖) ∧
      (∀ u ∈ Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j), ∀ v : Euc 2,
        ‖v‖ ≤ 1 + ε_cross → euc2ProdToEuc4 (u, v) ∈ V_B_own) ∧
      ∀ u ∈ Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j), ∀ v : Euc 2,
        1 < ‖v‖ → ‖v‖ ≤ 1 + ε_cross →
        euc2ProdToEuc4 (u, v) ∈ V_B_own ∧
        Φ_B (euc2ProdToEuc4 (u, v)) ∈ interior (S1.B.N k) ∧
        (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧
        ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j ∧
        (∀ i : Fin (S1.C k).g, i ≠ j → (S1.δ k).1 i < ‖u - (S1.C k).u i‖) ∧
        Φ_B (euc2ProdToEuc4 (u, v)) =
          (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4
            (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u, v))) ∧
        torusChordMap (euc2ProdToEuc4
          (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u, v)) ∈
          Metric.thickening r_tor modelPuncturedTorus4D ∧
        Φ_B (euc2ProdToEuc4 (u, v)) ∉
          (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv ∪ v6StepDKbB Qv ∪
            (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
              Set.range (sep.M_B1 m).disc.core) ∪ Z_ext := by
  intro Φ_B u_seam
  let B_ab : Set M := (S1.t k).torusMap j '' (Set.range torusBasisAMap ∪ Set.range torusBasisBMap)
  have hBab_cpt : IsCompact B_ab :=
    swP1Wire03B_isCompact_torusBasisAB.image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono (swP1Wire03B_torusBasis_mem_model.trans ((S1.t k).htor_dom j)))
  let Q_seam : Set Euc4 := euc2ProdToEuc4 '' ({q : Euc 2 | (1 / 4 : ℝ) ≤ ‖q‖ ∧ ‖q‖ ≤ 3 / 8} ×ˢ ClosedD2)
  have hQseam_cpt : IsCompact Q_seam :=
    (((isCompact_closedBall (0 : Euc 2) (3 / 8)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous
  have hQseam_sub_mod : torusChordMap '' Q_seam ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
    exact torusChordMap_mem_modelPuncturedTorus4D
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.1)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hq.2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hv)
  let K_seam : Set M := (S1.t k).torusMap j '' (torusChordMap '' Q_seam)
  have hKseam_cpt : IsCompact K_seam :=
    (hQseam_cpt.image_of_continuousOn
      (contDiffOn_torusChordMap.continuousOn.mono (by
        rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).1‖ < 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hq.2]))).image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono (hQseam_sub_mod.trans ((S1.t k).htor_dom j)))
  let K_both : Set M := S1.B.swarmRetainedBase S1.ρ k ∪ K_seam
  have hKboth_cpt : IsCompact K_both := (s2b_isCompact_swarmRetainedBase S1 k).union hKseam_cpt
  obtain ⟨b_q0, hCol0⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  have hDisj_Bab : Disjoint B_ab K_both := by
    rw [Set.disjoint_left]
    rintro y ⟨z_ab, hz_ab, rfl⟩ (hRet | ⟨_, ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩, hEq⟩)
    · have hInter : (S1.t k).torusMap j z_ab ∈
          Φ_B '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
        rw [← (S1.t k).hbase_inter_torus j]
        exact ⟨hRet, ⟨z_ab, swP1Wire03B_torusBasis_mem_model hz_ab, rfl⟩⟩
      rcases hInter with ⟨_, ⟨p, hp, rfl⟩, hEqp⟩
      obtain ⟨_, _, _, hcol_eq⟩ := hCol0 p.1.1 p.2.1 (by rw [hp]; linarith) (by rw [hp]; linarith)
        ((mem_closedBall_zero_iff.mp p.2.2).trans_lt (by norm_num))
      set q := sub24Prot_collarQInv b_q0 ((S1.C k).u j) ((S1.δ k).1 j) p.1.1
      have hq_norm : ‖q‖ = 1 / 4 := by
        have hnq := sub24Prot_collarQInv_norm b_q0 hδj0 (by rw [hp]; linarith) (by rw [hp]; linarith)
        change ‖q‖ = _ at hnq
        rw [hnq, hp, div_self hδj0.ne']; norm_num
      have hq_mod : torusChordMap (euc2ProdToEuc4 (q, p.2.1)) ∈ modelPuncturedTorus4D :=
        torusChordMap_mem_modelPuncturedTorus4D
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_norm]; norm_num)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
      have hzEq : z_ab = torusChordMap (euc2ProdToEuc4 (q, p.2.1)) :=
        (S1.t k).htor_inj j (swP1Wire03B_torusBasis_mem_model hz_ab) hq_mod (hEqp.symm.trans hcol_eq)
      rw [hzEq] at hz_ab
      exact swP1Wire03B_torusChordMap_not_mem_basisAB (by linarith) (mem_closedBall_zero_iff.mp p.2.2) hz_ab
    · have hq_mod : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D :=
        torusChordMap_mem_modelPuncturedTorus4D
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq.1)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hq.2])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hv)
      have hzEq : z_ab = torusChordMap (euc2ProdToEuc4 (q, v)) :=
        (S1.t k).htor_inj j (swP1Wire03B_torusBasis_mem_model hz_ab) hq_mod hEq.symm
      rw [hzEq] at hz_ab
      exact swP1Wire03B_torusChordMap_not_mem_basisAB hq.2 (mem_closedBall_zero_iff.mp hv) hz_ab
  obtain ⟨r_ab, hrab0, hrab_sub⟩ :=
    hBab_cpt.exists_thickening_subset_open hKboth_cpt.isClosed.isOpen_compl hDisj_Bab.subset_compl_right
  let U_ab : Set M := Metric.thickening (r_ab / 2) B_ab
  let C_ab : Set M := Metric.cthickening (r_ab / 2) B_ab
  have hCab_disj : Disjoint K_both C_ab :=
    disjoint_compl_right.mono_right ((Metric.cthickening_subset_thickening' hrab0 (half_lt_self hrab0) B_ab).trans hrab_sub)
  let Z_ext' : Set M := Z_ext ∩ U_abᶜ
  have hZext'_cl : IsClosed Z_ext' := hZext_cl.inter Metric.isOpen_thickening.isClosed_compl
  have hZext'_retHalf : Disjoint (Φ_B '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))) Z_ext' :=
    hZext_retHalf.mono_right inter_subset_left
  have hZext'_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_ext' := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨hZ, hnotU⟩
    by_cases hab : z ∈ Set.range torusBasisAMap ∪ Set.range torusBasisBMap
    · exact hnotU (Metric.self_subset_thickening (half_pos hrab0) B_ab ⟨z, hab, rfl⟩)
    · exact Set.disjoint_left.mp hZext_torOpen ⟨z, ⟨hz, hab⟩, rfl⟩ hZ
  obtain ⟨b_q, η_s, r_tor, ε_cross, V_B_own, hηs0, hηs2048, hrtor0, hεc0, hεc8,
    hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj, huout_ok, hCross_VB, hCross_safe⟩ :=
    swP1Wire03_seamCross_and_extRoom (sep := sep) hCar hClear H k j hpar hZext'_cl hZext'_retHalf hZext'_tor
  let B_cross : Set (Euc 2) := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
  let K_bc : Set Euc4 := euc2ProdToEuc4 '' (B_cross ×ˢ ClosedD2)
  have hKbc_cpt : IsCompact K_bc :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨b_q1, hCol⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
  have hKbc_sub : K_bc ⊆ V_B_own ∩ Φ_B ⁻¹' C_abᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hVBm : euc2ProdToEuc4 (u, v) ∈ V_B_own := hCross_VB u hu v (by linarith)
    refine ⟨hVBm, fun hCab => ?_⟩
    have hvhi1 : (1 : ℝ) < ‖(1 + ε_cross) • torusBaseE0‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]; linarith
    have hvhi2 : ‖(1 + ε_cross) • torusBaseE0‖ ≤ 1 + ε_cross := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_torusBaseE0, mul_one]
    obtain ⟨_, _, hlo128, hhi128, hoth, _, _, _⟩ := hCross_safe u hu _ hvhi1 hvhi2
    have hΦ_both : Φ_B (euc2ProdToEuc4 (u, v)) ∈ K_both := by
      by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
      · left
        have hu1 : ‖u‖ ≤ 1 := by
          have htri := norm_add_le (u - (S1.C k).u j) ((S1.C k).u j); rw [sub_add_cancel] at htri
          have hhalf := (S1.C k).size_half (S1.δ k) j
          have hun0 : 0 ≤ ‖(S1.C k).u j‖ := norm_nonneg _
          linarith [htri, hhi128, hhalf, hδj0, hun0]
        let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩)
        refine ⟨handleToEuc4 p, ⟨p, fun m => ?_, rfl⟩, rfl⟩
        by_cases hmj : m = j
        · subst hmj; exact huj
        · exact (hoth m hmj).le
      · push Not at huj
        right
        obtain ⟨_, hq_hi, hiff, hcol_eq⟩ := hCol u v hlo128 hhi128 (by linarith)
        have hq_lo : 1 / 4 < ‖sub24Prot_collarQInv b_q1 ((S1.C k).u j) ((S1.δ k).1 j) u‖ := hiff.mp huj
        refine ⟨_, ⟨_, ⟨(sub24Prot_collarQInv b_q1 ((S1.C k).u j) ((S1.δ k).1 j) u, v),
          ⟨⟨hq_lo.le, by linarith [hq_hi]⟩, hv⟩, rfl⟩, rfl⟩, hcol_eq.symm⟩
    exact Set.disjoint_left.mp hCab_disj hΦ_both hCab
  have hOpen_bc : IsOpen (V_B_own ∩ Φ_B ⁻¹' C_abᶜ) :=
    hVB_cd.continuousOn.isOpen_inter_preimage hVB_open Metric.isClosed_cthickening.isOpen_compl
  obtain ⟨r_bc, hrbc0, hrbc_sub⟩ := hKbc_cpt.exists_thickening_subset_open hOpen_bc hKbc_sub
  let ε_cross' : ℝ := min ε_cross (r_bc / 2)
  have hεc'0 : 0 < ε_cross' := lt_min hεc0 (half_pos hrbc0)
  have hεc'le : ε_cross' ≤ ε_cross := min_le_left _ _
  refine ⟨b_q, η_s, r_tor, ε_cross', V_B_own, hηs0, hηs2048, hrtor0, hεc'0, hεc'le.trans_lt hεc8,
    hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj, huout_ok,
    fun u hu v hv => hCross_VB u hu v (hv.trans (by linarith)),
    fun u hu v hv1 hv2 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hCross_safe u hu v hv1 (hv2.trans (by linarith))
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun hbad => ?_⟩
  rcases hbad with hOld | hZ
  · exact h8 (Or.inl hOld)
  · have hnotCab : Φ_B (euc2ProdToEuc4 (u, v)) ∉ C_ab := by
      have hvpos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀1 : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hvd : ‖v - v₀‖ ≤ ε_cross' := by
        dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
      have hm : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_bc K_bc := by
        refine Metric.mem_thickening_iff.mpr
          ⟨euc2ProdToEuc4 (u, v₀), ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        have hsq := swP1Wire03_norm_sq_euc2Prod (0 : Euc 2) (v - v₀)
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        have hlt : ‖v - v₀‖ < r_bc := hvd.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrbc0))
        nlinarith only [hsq, hlt, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v - v₀)), norm_nonneg (v - v₀)]
      exact (hrbc_sub hm).2
    have hnotU : Φ_B (euc2ProdToEuc4 (u, v)) ∉ U_ab :=
      fun hU => hnotCab (Metric.thickening_subset_cthickening _ _ hU)
    exact h8 (Or.inr ⟨hZ, hnotU⟩)

end OpenTorSeamRoom

section GeneralAngleBridge

/-- **`W2 + W3` Generalized Exit-Rim → Target-Angle Euclidean Shell Bridge
(`swP1Wire03B_general_exitRim_to_targetAngle_euc4`)**:
Works for BOTH A-partner (`isB = false`) and B-partner (`isB = true`) with ANY exit angles
`(θ_exit, φ_exit)` satisfying `-π + 3/8 ≤ θ_exit ≤ 7/16`, `|φ_exit| < π - 1/4`, and
`1/2 ≤ |θ_exit| ∨ 1/2 ≤ |φ_exit|` (ZERO `|s₂_exit| ≤ 3/4` restriction!), keeps `K_ang` strictly inside
`(-(π - 1/8), π - 1/8)²` (strictly avoiding `torusBasisAMap ∪ torusBasisBMap` for `W1`!), and
exports the exact `W3` entrance-side dichotomy for `s_dir := if sgn then 1 else -1`. -/
theorem swP1Wire03B_general_exitRim_to_targetAngle_euc4
    (isB sgn : Bool) (θ_exit φ_exit : ℝ) (a_tgt : Euc 2)
    (hθ_lo : -Real.pi + 3 / 8 ≤ θ_exit) (hθ_hi : θ_exit ≤ 7 / 16)
    (hφ_lt : |φ_exit| < Real.pi - 1 / 4)
    (hout : (1 / 2 : ℝ) ≤ |θ_exit| ∨ (1 / 2 : ℝ) ≤ |φ_exit|)
    (ht0 : |a_tgt 0| ≤ 7 / 16) (ht1 : |a_tgt 1| < 3 / 4)
    (ht_out : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2) :
    let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit, φ_exit]
    let s_dir : ℝ := if sgn then 1 else -1
    ∃ (K_ang : Set (Euc 2)) (r_b q_max δ_max : ℝ),
      IsCompact K_ang ∧ 0 < r_b ∧ 0 < q_max ∧ 0 < δ_max ∧
      Metric.closedBall a_start (r_b / 2) ⊆ K_ang ∧
      (∀ a ∈ K_ang, |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
        (⟨rotAngle2D (a 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
          s31cParTorusBadThetaCl) ∧
      ∀ {R_v δ_r q₁ δ_qb R_hi : ℝ},
        1 < R_v - 2 * δ_r → R_v + δ_r < R_hi → R_hi < 3 / 2 →
        0 < δ_r → δ_r ≤ min (1 / 16) δ_max →
        0 < q₁ → q₁ ≤ q_max →
        0 < δ_qb → δ_qb ≤ δ_r / 8 →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            sub24Prot_torAngleChart (A.F (handleToEuc4 q.1)) =
              if isB then
                torusThickMap (rotAngle2D θ_exit torusBaseE0)
                  (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
                  ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
                  (rotAngle2D φ_exit torusBaseE0)
                  ((R_v + δ_qb * q.1.2.1 1) • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4 (a_tgt +
                (if isB then WithLp.toLp 2 ![-s_dir * δ_qb * q.1.2.1 1, q₁ * q.1.2.1 0]
                 else WithLp.toLp 2 ![q₁ * q.1.2.1 0, -s_dir * δ_qb * q.1.2.1 1]),
                R_hi • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            let a := (euc4ToEuc2Prod (A.F z)).1
            let v := (euc4ToEuc2Prod (A.F z)).2
            a ∈ K_ang ∧
            R_v - δ_qb ≤ ‖v‖ ∧ ‖v‖ ≤ R_hi ∧
            (R_v + δ_r / 4 < ‖v‖ ∨
              0 ≤ s_dir * ((if isB then a 0 else a 1) - (if isB then θ_exit else φ_exit))) ∧
            (1 < ‖(euc4ToEuc2Prod z).1‖ →
              R_v + δ_r / 4 < ‖v‖ ∨
                0 < s_dir * ((if isB then a 0 else a 1) - (if isB then θ_exit else φ_exit)))) := by
  intro a_start s_dir
  have hpi := Real.pi_gt_three
  have hsdir_sq : s_dir ^ 2 = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have hsdir_abs : |s_dir| = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  -- 1. 4-segment polygonal path `P_core` strictly inside `O_good` (`|a 0|, |a 1| < π - 1/8`):
  let x_mid : ℝ := if (1 / 2 : ℝ) ≤ |θ_exit| then θ_exit else -(5 / 8 : ℝ)
  let s_y : ℝ := if 0 ≤ a_tgt 1 then 1 else -1
  let p₀ : Euc 2 := a_start
  let p₁ : Euc 2 := WithLp.toLp 2 ![x_mid, φ_exit]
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
  have hstart_mem : a_start ∈ P_core := Or.inl (Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [p₀]⟩))
  let O_good : Set (Euc 2) :=
    {a : Euc 2 | |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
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
    · exact ⟨hθ_lo, hθ_hi, h⟩
    · refine ⟨by linarith, by norm_num, by norm_num⟩
  have hsy_abs : |s_y * (3 / 4 : ℝ)| = 3 / 4 := by dsimp only [s_y]; split_ifs <;> norm_num
  have hP_sub : P_core ⊆ O_good := by
    have hJ : ∀ a : Euc 2, -Real.pi + 3 / 8 ≤ a 0 → a 0 ≤ 7 / 16 → |a 1| < Real.pi - 1 / 8 →
        (1 / 2 : ℝ) ≤ |a 0| ∨ (1 / 2 : ℝ) ≤ |a 1| → a ∈ O_good := fun a ha0l ha0h ha1 hout' => by
      have ha0 : |a 0| < Real.pi - 1 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hna : (1 / 2 : ℝ) ≤ ‖a‖ := by
        rcases hout' with h | h
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0)
        · exact h.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 1)
      exact ⟨ha0, ha1, sub24Prot_04C_jordan_outside_puncture (by linarith) (by linarith) hna,
        swP1Wire02_goodTheta_of_mem_Icc ha0l ha0h⟩
    rintro a (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · have ha0 : ((1 - t) • p₀ + t • p₁) 0 = (1 - t) * θ_exit + t * x_mid := by simp [p₀, p₁, a_start]
      have ha1 : ((1 - t) • p₀ + t • p₁) 1 = φ_exit := by simp [p₀, p₁, a_start]; ring
      refine hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_lo, hxmid_b.1])
        (by rw [ha0]; nlinarith only [ht.1, ht.2, hθ_hi, hxmid_b.2.1]) (by rw [ha1]; linarith) ?_
      by_cases h0 : (1 / 2 : ℝ) ≤ |θ_exit|
      · left; have hx : x_mid = θ_exit := by dsimp only [x_mid]; simp only [h0, ↓reduceIte]
        rw [ha0, hx]; ring_nf; exact h0
      · right; rw [ha1]; exact hout.resolve_left h0
    · have ha0 : ((1 - t) • p₁ + t • p₂) 0 = x_mid := by simp [p₁, p₂]; ring
      have ha1 : ((1 - t) • p₁ + t • p₂) 1 = (1 - t) * φ_exit + t * (s_y * (3 / 4 : ℝ)) := by simp [p₁, p₂]
      have h1lt : |((1 - t) • p₁ + t • p₂) 1| < Real.pi - 1 / 8 := by
        rw [ha1]
        have hab1 := abs_lt.mp hφ_lt
        have hab2 := abs_le.mp (le_of_eq hsy_abs)
        exact abs_lt.mpr ⟨by nlinarith only [ht.1, ht.2, hab1.1, hab2.1, hpi],
          by nlinarith only [ht.1, ht.2, hab1.2, hab2.2, hpi]⟩
      exact hJ _ (by rw [ha0]; exact hxmid_b.1) (by rw [ha0]; exact hxmid_b.2.1) h1lt (Or.inl (by rw [ha0]; exact hxmid_b.2.2))
    · have ha0 : ((1 - t) • p₂ + t • p₃) 0 = (1 - t) * x_mid + t * a_tgt 0 := by simp [p₂, p₃]
      have ha1 : ((1 - t) • p₂ + t • p₃) 1 = s_y * (3 / 4 : ℝ) := by simp [p₂, p₃]; ring
      have ht0' := abs_le.mp ht0
      exact hJ _ (by rw [ha0]; nlinarith only [ht.1, ht.2, hxmid_b.1, ht0'.1, hpi])
        (by rw [ha0]; nlinarith only [ht.1, ht.2, hxmid_b.2.1, ht0'.2])
        (by rw [ha1, hsy_abs]; linarith) (Or.inr (by rw [ha1, hsy_abs]; norm_num))
    · have ha0 : ((1 - t) • p₃ + t • p₄) 0 = a_tgt 0 := by simp [p₃, p₄]; ring
      have ha1 : ((1 - t) • p₃ + t • p₄) 1 = (1 - t) * (s_y * (3 / 4 : ℝ)) + t * a_tgt 1 := by simp [p₃, p₄]
      have ht0' := abs_le.mp ht0
      have hgood : (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (((1 - t) • p₃ + t • p₄) 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
        have hsy_same : |a_tgt 1| ≤ |((1 - t) • p₃ + t • p₄) 1| ∧ |((1 - t) • p₃ + t • p₄) 1| ≤ 3 / 4 := by
          rw [ha1]; dsimp only [s_y]; split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (by nlinarith only [ht.1, ht.2, h0])]
            exact ⟨by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).2], by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).2]⟩
          · push Not at h0
            rw [abs_of_neg h0, abs_of_nonpos (by nlinarith only [ht.1, ht.2, h0])]
            exact ⟨by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).1], by nlinarith only [ht.1, ht.2, (abs_lt.mp ht1).1]⟩
        have hsin_le : ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 ≤
            ‖rotAngle2D (((1 - t) • p₃ + t • p₄) 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
          have hsq : ∀ x : ℝ, ‖rotAngle2D x torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos x := fun x => by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
            simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs]
            have hsc := Real.sin_sq_add_cos_sq x; nlinarith only [hsc]
          rw [hsq, hsq, ← Real.cos_abs (a_tgt 1), ← Real.cos_abs (((1 - t) • p₃ + t • p₄) 1)]
          have hcos := Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, ht1.le.trans (by linarith)⟩
            ⟨abs_nonneg _, hsy_same.2.trans (by linarith)⟩ hsy_same.1
          linarith
        linarith
      refine ⟨by rw [ha0]; linarith [ht0], ?_, by rw [ha0]; exact hgood,
        by rw [ha0]; exact swP1Wire02_goodTheta_of_mem_Icc (by linarith [ht0'.1]) ht0'.2⟩
      rw [ha1]
      have hab1 := abs_lt.mp ht1
      have hab2 := abs_le.mp (le_of_eq hsy_abs)
      exact abs_lt.mpr ⟨by nlinarith only [ht.1, ht.2, hab1.1, hab2.1, hpi],
        by nlinarith only [ht.1, ht.2, hab1.2, hab2.2, hpi]⟩
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hP_cpt.exists_thickening_subset_open hO_open hP_sub
  let K_ang : Set (Euc 2) := Metric.cthickening (r_b / 2) P_core
  have hKang_cpt : IsCompact K_ang := hP_cpt.cthickening
  have hKang_good : K_ang ⊆ O_good :=
    (Metric.cthickening_subset_thickening' hrb0 (half_lt_self hrb0) P_core).trans hrb_sub
  have hBall_sub : Metric.closedBall a_start (r_b / 2) ⊆ K_ang := fun a ha =>
    Metric.mem_cthickening_of_dist_le a a_start (r_b / 2) P_core hstart_mem (Metric.mem_closedBall.mp ha)
  let q_max : ℝ := min (r_b / 8) (1 / 16)
  let δ_max : ℝ := min (r_b / 16) (1 / 16)
  have hqm0 : 0 < q_max := lt_min (by positivity) (by norm_num)
  have hδm0 : 0 < δ_max := lt_min (by positivity) (by norm_num)
  refine ⟨K_ang, r_b, q_max, δ_max, hKang_cpt, hrb0, hqm0, hδm0, hBall_sub, fun a ha => hKang_good ha, ?_⟩
  intro R_v δ_r q₁ δ_qb R_hi hRv_lo hRv_hi _hRhi_lt hδr0 hδr_le hq₁0 hq₁_le hδqb0 hδqb_le
  let a_q : ℝ := δ_r / 2
  have haq0 : 0 < a_q := half_pos hδr0
  have hδr_max : δ_r ≤ δ_max := hδr_le.trans (min_le_right _ _)
  let s_qb : ℝ := if !sgn then 1 else -1
  have hsqb_eq : s_qb = -s_dir := by dsimp only [s_qb, s_dir]; cases sgn <;> norm_num
  let exitAng : ℝ := if isB then θ_exit else φ_exit
  let s₂₀ : ℝ := exitAng + s_dir * a_q
  obtain ⟨A_qb, hqb_F, hqb_in, hqb_out, hqb_bd⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := R_v) (a := a_q) (q₁ := q₁) (δ_r := δ_qb) s₂₀ (!sgn)
    (by linarith) haq0 (by have : δ_r ≤ 1 / 16 := hδr_le.trans (min_le_left _ _); dsimp only [a_q]; linarith)
    hq₁0 hδqb0 (by dsimp only [a_q]; linarith)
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
  let c_sh : Euc4 := euc2ProdToEuc4 (if isB then WithLp.toLp 2 ![0, φ_exit] else WithLp.toLp 2 ![θ_exit, 0], 0)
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
        (if isB then WithLp.toLp 2 ![w 1, φ_exit + w 0] else WithLp.toLp 2 ![θ_exit + w 0, w 1]) ∧
      (euc4ToEuc2Prod (T_ang w)).2 = euc4SndCLM w := fun w => by
    constructor
    · cases isB <;> (ext i; fin_cases i <;> simp [T_ang, c_sh, L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4,
        euc4ToEuc2Prod])
    · cases isB <;> (ext i; fin_cases i <;> simp [T_ang, c_sh, L_sw, euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4,
        euc4ToEuc2Prod, euc4SndCLM])
  let K_open_ang : Set (Euc 2) := Metric.thickening (r_b / 2) P_core
  have hTurn_bd : ∀ z ∈ cdx25B_annulus,
      let a := (euc4ToEuc2Prod (A_turn.F z)).1
      let v := (euc4ToEuc2Prod (A_turn.F z)).2
      a ∈ K_open_ang ∧ R_v - δ_qb ≤ ‖v‖ ∧ ‖v‖ ≤ R_v + a_q ∧
      0 ≤ s_dir * ((if isB then a 0 else a 1) - exitAng) ∧
      (z ∈ cdx25B_openAnnulus → ‖v‖ < R_v + a_q) ∧
      (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * ((if isB then a 0 else a 1) - exitAng)) := by
    intro z hz
    have hmem : A_turn_flat.F z ∈ A_qb.F '' cdx25B_annulus := by rw [← hTf_img]; exact ⟨z, hz, rfl⟩
    rcases hmem with ⟨z', hz', hEq'⟩
    obtain ⟨h0, h1, _, h3⟩ := hqb_bd z' hz'
    have htp := hT_parts (A_turn_flat.F z)
    have hqb_val : A_qb.F z' = swBBPushQuarterBendMap R_v a_q q₁ δ_qb s₂₀ (!sgn) z' := by rw [hqb_F]
    have hnorm_u1 : 1 ≤ ‖euc4FstCLM z'‖ := hz'.1
    have hnorm_u2 : ‖euc4FstCLM z'‖ ≤ 3 / 2 := hz'.2.1
    have hnorm_n1 : |euc4SndCLM z' 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z') 1).trans hz'.2.2
    have hθ_lo' : 0 ≤ Real.pi * (‖euc4FstCLM z'‖ - 1) := mul_nonneg Real.pi_pos.le (by linarith)
    have hθ_hi' : Real.pi * (‖euc4FstCLM z'‖ - 1) ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hnorm_u2]
    have hrbend_pos : 0 < a_q - δ_qb * euc4SndCLM z' 1 := by
      have := (abs_le.mp hnorm_n1).2; dsimp only [a_q]; nlinarith
    have hrbend_le : a_q - δ_qb * euc4SndCLM z' 1 ≤ a_q + δ_qb := by
      have := (abs_le.mp hnorm_n1).1; nlinarith
    have hr_ge : R_v - δ_qb ≤ ‖euc4SndCLM (A_qb.F z')‖ := by
      rw [hqb_val]; unfold swBBPushQuarterBendMap; dsimp only
      have huhat : ‖‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hrrad_pos : 0 < (R_v + a_q) - (a_q - δ_qb * euc4SndCLM z' 1) * Real.sin (Real.pi * (‖euc4FstCLM z'‖ - 1)) := by
        have := Real.sin_le_one (Real.pi * (‖euc4FstCLM z'‖ - 1)); nlinarith
      change R_v - δ_qb ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrrad_pos.le, huhat, mul_one]
      have := Real.sin_le_one (Real.pi * (‖euc4FstCLM z'‖ - 1)); nlinarith
    have hexit_eq : (if isB then (euc4ToEuc2Prod (A_turn.F z)).1 0 else (euc4ToEuc2Prod (A_turn.F z)).1 1) =
        A_qb.F z' 1 := by
      change (if isB then (euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).1 0
        else (euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).1 1) = _
      rw [htp.1, ← hEq']; cases isB <;> simp
    have hs2_eq : A_qb.F z' 1 - exitAng =
        s_dir * ((a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1))) := by
      rw [hqb_val]; unfold swBBPushQuarterBendMap; dsimp only
      change s₂₀ + s_qb * (a_q - (a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1))) - exitAng = _
      rw [hsqb_eq]; dsimp only [s₂₀]; ring
    have hsdir_prod : s_dir * ((if isB then (euc4ToEuc2Prod (A_turn.F z)).1 0
        else (euc4ToEuc2Prod (A_turn.F z)).1 1) - exitAng) =
        (a_q - δ_qb * euc4SndCLM z' 1) * Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1)) := by
      rw [hexit_eq, hs2_eq, ← mul_assoc, ← sq, hsdir_sq, one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Metric.mem_thickening_iff.mpr ⟨a_start, hstart_mem, ?_⟩
      have hF : A_turn.F z = T_ang (A_turn_flat.F z) := rfl
      rw [hF, dist_eq_norm, htp.1, ← hEq']
      have hs1_d : |A_qb.F z' 1 - exitAng| ≤ (9 / 4 : ℝ) * a_q := by
        have hsub : A_qb.F z' 1 - exitAng = (A_qb.F z' 1 - s₂₀) + s_dir * a_q := by dsimp only [s₂₀]; ring
        rw [hsub]; calc |(A_qb.F z' 1 - s₂₀) + s_dir * a_q| ≤ |A_qb.F z' 1 - s₂₀| + |s_dir * a_q| := abs_add_le _ _
          _ ≤ (5 / 4 : ℝ) * a_q + a_q := by rw [abs_mul, hsdir_abs, one_mul, abs_of_pos haq0]; linarith
          _ = (9 / 4 : ℝ) * a_q := by ring
      have hsq : ‖(if isB then WithLp.toLp 2 ![A_qb.F z' 1, φ_exit + A_qb.F z' 0]
          else WithLp.toLp 2 ![θ_exit + A_qb.F z' 0, A_qb.F z' 1]) - a_start‖ ^ 2 =
          (A_qb.F z' 0) ^ 2 + (A_qb.F z' 1 - exitAng) ^ 2 := by
        cases isB <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
           simp only [a_start, exitAng, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring)
      have hq_rb : q₁ ≤ r_b / 8 := hq₁_le.trans (min_le_left _ _)
      have ha_rb : (9 / 4 : ℝ) * a_q ≤ r_b / 4 := by
        have := hδr_max.trans (min_le_left _ _); dsimp only [a_q]; linarith
      have h0sq : (A_qb.F z' 0) ^ 2 ≤ (r_b / 8) ^ 2 := by
        rw [← sq_abs (A_qb.F z' 0)]; nlinarith only [h0, hq_rb, hrb0, abs_nonneg (A_qb.F z' 0)]
      have h1sq : (A_qb.F z' 1 - exitAng) ^ 2 ≤ (r_b / 4) ^ 2 := by
        rw [← sq_abs (A_qb.F z' 1 - exitAng)]; nlinarith only [hs1_d, ha_rb, hrb0, abs_nonneg (A_qb.F z' 1 - exitAng)]
      nlinarith only [hsq, h0sq, h1sq, hrb0,
        norm_nonneg ((if isB then WithLp.toLp 2 ![A_qb.F z' 1, φ_exit + A_qb.F z' 0]
          else WithLp.toLp 2 ![θ_exit + A_qb.F z' 0, A_qb.F z' 1]) - a_start)]
    · change R_v - δ_qb ≤ ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖
      rw [htp.2, ← hEq']; exact hr_ge
    · change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ ≤ R_v + a_q
      rw [htp.2, ← hEq']; exact h3
    · rw [hsdir_prod]
      exact mul_nonneg hrbend_pos.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_hi'⟩)
    · intro hzo
      have hmemO : A_turn_flat.F z ∈ A_qb.F '' {w ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod w).1‖} := by
        rw [← hTf_imgO]; exact ⟨z, hzo, rfl⟩
      rcases hmemO with ⟨w, ⟨hw, hw1⟩, hEqw⟩
      have hwz : w = z' := A_qb.hinj hw hz' (hEqw.trans hEq'.symm)
      subst hwz
      have hw1' : 1 < ‖euc4FstCLM w‖ := hw1
      have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [hw1'])) (by nlinarith only [Real.pi_pos, hnorm_u2])
      change ‖(euc4ToEuc2Prod (T_ang (A_turn_flat.F z))).2‖ < R_v + a_q
      rw [htp.2, ← hEq', hqb_val]; unfold swBBPushQuarterBendMap; dsimp only
      have huhat : ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hrrad_pos : 0 < (R_v + a_q) - (a_q - δ_qb * euc4SndCLM w 1) * Real.sin (Real.pi * (‖euc4FstCLM w‖ - 1)) := by
        have := Real.sin_le_one (Real.pi * (‖euc4FstCLM w‖ - 1)); nlinarith
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ < _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrrad_pos.le, huhat, mul_one]
      nlinarith
    · intro h1z
      have hz'_lt32 : ‖euc4FstCLM z'‖ < 3 / 2 := by
        by_contra hge
        push Not at hge
        have h32 : ‖euc4FstCLM z'‖ = 3 / 2 := le_antisymm hz'.2.1 hge
        let u_s : BoundaryS1 := ⟨(2 / 3 : ℝ) • euc4FstCLM z', mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32]; norm_num)⟩
        let q_w : attachingRegion := ⟨(⟨u_s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_s.2).le⟩,
          ⟨euc4SndCLM z', mem_closedBall_zero_iff.mpr hz'.2.2⟩), u_s.2⟩
        have hw_eq : z' = euc2ProdToEuc4 ((3 / 2 : ℝ) • q_w.1.1.1, q_w.1.2.1) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']; congr 1
          refine Prod.ext ?_ rfl
          change euc4FstCLM z' = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • euc4FstCLM z')
          rw [smul_smul]; norm_num
        have htf_eq : A_turn_flat.F (handleToEuc4 q_w.1) = A_turn_flat.F z := by
          rw [hTf_in q_w, ← hw_eq, hEq']
        have hq_ann : handleToEuc4 q_w.1 ∈ cdx25B_annulus := by
          simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q_w
        have hzeq := A_turn_flat.hinj hq_ann hz htf_eq
        have hn1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := by
          rw [← hzeq]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp q_w.2
        linarith
      have hcos_pos : 0 < Real.cos (Real.pi * (‖euc4FstCLM z'‖ - 1)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith only [Real.pi_pos, hz'_lt32]⟩
      rw [hsdir_prod]; exact mul_pos hrbend_pos hcos_pos
  -- 2. Join `A_turn` with 5 straight segments `a_mid → p₀ → p₁ → p₂ → p₃ → p₄`:
  let a_mid : Euc 2 := if isB then WithLp.toLp 2 ![s₂₀, φ_exit] else WithLp.toLp 2 ![θ_exit, s₂₀]
  let L_sl : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then
          if i = 0 then (-s_dir * δ_qb) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else
          if i = 0 then q₁ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else (-s_dir * δ_qb) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))
  have hLsl_apply : ∀ v : Euc 2, L_sl v =
      if isB then WithLp.toLp 2 ![-s_dir * δ_qb * v 1, q₁ * v 0]
      else WithLp.toLp 2 ![q₁ * v 0, -s_dir * δ_qb * v 1] := fun v => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_sl, mul_assoc])
  have hLsl_bij : Function.Bijective L_sl := by
    let L_inv : Euc 2 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          if isB then
            if i = 0 then q₁⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
            else (-s_dir * δ_qb⁻¹) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else
            if i = 0 then q₁⁻¹ • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
            else (-s_dir * δ_qb⁻¹) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))
    refine Function.bijective_iff_has_inverse.mpr ⟨L_inv, fun v => ?_, fun v => ?_⟩
    · cases isB <;> (ext i; fin_cases i)
      · change q₁⁻¹ * (q₁ * v 0) = v 0; field_simp [hq₁0.ne']
      · change (-s_dir * δ_qb⁻¹) * (-s_dir * δ_qb * v 1) = v 1
        rw [show (-s_dir * δ_qb⁻¹) * (-s_dir * δ_qb * v 1) = s_dir ^ 2 * (δ_qb⁻¹ * δ_qb) * v 1 by ring,
          hsdir_sq, inv_mul_cancel₀ hδqb0.ne', one_mul, one_mul]
      · change q₁⁻¹ * (q₁ * v 0) = v 0; field_simp [hq₁0.ne']
      · change (-s_dir * δ_qb⁻¹) * (-s_dir * δ_qb * v 1) = v 1
        rw [show (-s_dir * δ_qb⁻¹) * (-s_dir * δ_qb * v 1) = s_dir ^ 2 * (δ_qb⁻¹ * δ_qb) * v 1 by ring,
          hsdir_sq, inv_mul_cancel₀ hδqb0.ne', one_mul, one_mul]
    · cases isB <;> (ext i; fin_cases i)
      · change q₁ * (q₁⁻¹ * v 0) = v 0; field_simp [hq₁0.ne']
      · change (-s_dir * δ_qb) * (-s_dir * δ_qb⁻¹ * v 1) = v 1
        rw [show (-s_dir * δ_qb) * (-s_dir * δ_qb⁻¹ * v 1) = s_dir ^ 2 * (δ_qb * δ_qb⁻¹) * v 1 by ring,
          hsdir_sq, mul_inv_cancel₀ hδqb0.ne', one_mul, one_mul]
      · change (-s_dir * δ_qb) * (-s_dir * δ_qb⁻¹ * v 0) = v 0
        rw [show (-s_dir * δ_qb) * (-s_dir * δ_qb⁻¹ * v 0) = s_dir ^ 2 * (δ_qb * δ_qb⁻¹) * v 0 by ring,
          hsdir_sq, mul_inv_cancel₀ hδqb0.ne', one_mul, one_mul]
      · change q₁ * (q₁⁻¹ * v 1) = v 1; field_simp [hq₁0.ne']
  have hLsl_norm : ‖L_sl‖ < r_b / 4 := by
    have hbd : ‖L_sl‖ ≤ q₁ + δ_qb := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      have hv0 : |v 0| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0
      have hv1 : |v 1| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1
      have hsq : ‖L_sl v‖ ^ 2 = (q₁ * v 0) ^ 2 + (δ_qb * v 1) ^ 2 := by
        rw [hLsl_apply]; cases isB
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change |q₁ * v 0| ^ 2 + |-s_dir * δ_qb * v 1| ^ 2 = _
          rw [sq_abs, sq_abs]; nlinarith only [hsdir_sq]
        · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change |-s_dir * δ_qb * v 1| ^ 2 + |q₁ * v 0| ^ 2 = _
          rw [sq_abs, sq_abs]; nlinarith only [hsdir_sq]
      have h1 : (q₁ * v 0) ^ 2 ≤ (q₁ * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs (v 0)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv0 2) (sq_nonneg _)
      have h2 : (δ_qb * v 1) ^ 2 ≤ (δ_qb * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow, ← sq_abs (v 1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv1 2) (sq_nonneg _)
      have h3 : (q₁ * ‖v‖) ^ 2 + (δ_qb * ‖v‖) ^ 2 ≤ ((q₁ + δ_qb) * ‖v‖) ^ 2 := by
        nlinarith only [hq₁0, hδqb0, norm_nonneg v]
      have hle2 : ‖L_sl v‖ ^ 2 ≤ ((q₁ + δ_qb) * ‖v‖) ^ 2 := by linarith
      nlinarith only [hle2, norm_nonneg (L_sl v), mul_nonneg (by linarith : 0 ≤ q₁ + δ_qb) (norm_nonneg v)]
    have hq_b : q₁ ≤ r_b / 8 := hq₁_le.trans (min_le_left _ _)
    have hδ_b : δ_qb ≤ r_b / 128 := by
      have h1 : δ_r ≤ r_b / 16 := hδr_max.trans (min_le_left _ _)
      linarith [hδqb_le, h1]
    linarith [hbd, hq_b, hδ_b, hrb0]
  let R0 : ℝ := R_v + a_q
  let dR : ℝ := (R_hi - R0) / 5
  have hdR0 : 0 < dR := by dsimp only [dR, R0, a_q]; linarith
  have h5dR : R0 + 5 * dR = R_hi := by dsimp only [dR]; ring
  have hR0_pos : 0 < R0 := by dsimp only [R0, a_q]; linarith
  obtain ⟨A0, hA0_in, hA0_out, hA0_bd⟩ :=
    swP1Wire02_straightSlide_euc4 a_mid p₀ L_sl hLsl_bij (R₁ := R0) (R₂ := R0 + dR) hR0_pos (by linarith)
  obtain ⟨A1, hA1_in, hA1_out, hA1_bd⟩ :=
    swP1Wire02_straightSlide_euc4 p₀ p₁ L_sl hLsl_bij (R₁ := R0 + dR) (R₂ := R0 + 2 * dR) (by linarith) (by linarith)
  obtain ⟨A2, hA2_in, hA2_out, hA2_bd⟩ :=
    swP1Wire02_straightSlide_euc4 p₁ p₂ L_sl hLsl_bij (R₁ := R0 + 2 * dR) (R₂ := R0 + 3 * dR) (by linarith) (by linarith)
  obtain ⟨A3, hA3_in, hA3_out, hA3_bd⟩ :=
    swP1Wire02_straightSlide_euc4 p₂ p₃ L_sl hLsl_bij (R₁ := R0 + 3 * dR) (R₂ := R0 + 4 * dR) (by linarith) (by linarith)
  obtain ⟨A4, hA4_in, hA4_out, hA4_bd⟩ :=
    swP1Wire02_straightSlide_euc4 p₃ p₄ L_sl hLsl_bij (R₁ := R0 + 4 * dR) (R₂ := R_hi) (by linarith) (by linarith [h5dR, hdR0])
  have hSeg_in : ∀ {u v : Euc 2}, seg u v ⊆ P_core →
      ∀ (A : Cdx25B2RegularAnnulus Euc4),
        (∀ z ∈ cdx25B_annulus, ∃ t ∈ Icc (0 : ℝ) 1, ‖(euc4ToEuc2Prod (A.F z)).1 - ((1 - t) • u + t • v)‖ ≤ ‖L_sl‖) →
        ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A.F z)).1 ∈ K_open_ang := fun {u v} hsub _ hbd z hz => by
    obtain ⟨t, ht, hdist⟩ := hbd z hz
    refine Metric.mem_thickening_iff.mpr ⟨(1 - t) • u + t • v, hsub ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]; linarith
  have hA0_inK : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A0.F z)).1 ∈ K_open_ang := fun z hz => by
    obtain ⟨t, ht, hdist⟩ := (hA0_bd z hz).1
    refine Metric.mem_thickening_iff.mpr ⟨a_start, hstart_mem, ?_⟩
    rw [dist_eq_norm]
    have htri := norm_add_le ((euc4ToEuc2Prod (A0.F z)).1 - ((1 - t) • a_mid + t • p₀))
      (((1 - t) • a_mid + t • p₀) - a_start)
    rw [sub_add_sub_cancel] at htri
    have hma : ‖a_mid - a_start‖ = a_q := by
      have hsq : ‖a_mid - a_start‖ ^ 2 = a_q ^ 2 := by
        cases isB <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two];
           simp only [a_mid, a_start, s₂₀, exitAng, Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs];
           nlinarith only [hsdir_sq])
      nlinarith only [hsq, haq0, norm_nonneg (a_mid - a_start)]
    have hd2 : ‖((1 - t) • a_mid + t • p₀) - a_start‖ = (1 - t) * a_q := by
      rw [show ((1 - t) • a_mid + t • p₀) - a_start = (1 - t) • (a_mid - a_start) by dsimp only [p₀]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), hma]
    have haq_rb : a_q ≤ r_b / 32 := by have := hδr_max.trans (min_le_left _ _); dsimp only [a_q]; linarith
    nlinarith only [htri, hdist, hd2, haq_rb, hLsl_norm, ht.1, ht.2, haq0, hrb0]
  have hA1_inK := hSeg_in (fun _ h => Or.inl (Or.inl (Or.inl h))) A1 (fun z hz => (hA1_bd z hz).1)
  have hA2_inK := hSeg_in (fun _ h => Or.inl (Or.inl (Or.inr h))) A2 (fun z hz => (hA2_bd z hz).1)
  have hA3_inK := hSeg_in (fun _ h => Or.inl (Or.inr h)) A3 (fun z hz => (hA3_bd z hz).1)
  have hA4_inK := hSeg_in (fun _ h => Or.inr h) A4 (fun z hz => (hA4_bd z hz).1)
  have hq_mem : ∀ q : attachingRegion, handleToEuc4 q.1 ∈ cdx25B_annulus := fun q => by
    simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
  obtain ⟨A01, h01_in, h01_out, h01_sub, _, h01_bd⟩ := swP1Wire03_join_euc_vertical A0 A1 Metric.isOpen_thickening
    (fun q => by rw [hA0_out q, hA1_in q]) (fun z hz => (hA0_bd z hz).2) (fun z hz => (hA1_bd z hz).2)
    (fun q => hA1_inK _ (hq_mem q)) (by linarith) (by linarith)
  have h01_K : ∀ w ∈ A01.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ K_open_ang := fun w hw => by
    rcases h01_sub hw with (⟨z, hz, rfl⟩ | hV) | ⟨z, hz, rfl⟩
    · exact hA0_inK z hz
    · exact hV.1
    · exact hA1_inK z hz
  obtain ⟨A02, h02_in, h02_out, h02_sub, _, h02_bd⟩ := swP1Wire03_join_euc_vertical A01 A2 Metric.isOpen_thickening
    (fun q => by rw [h01_out q, hA1_out q, hA2_in q]) h01_bd (fun z hz => (hA2_bd z hz).2)
    (fun q => hA2_inK _ (hq_mem q)) (by linarith) (by linarith)
  have h02_K : ∀ w ∈ A02.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ K_open_ang := fun w hw => by
    rcases h02_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩
    · exact h01_K w h1
    · exact hV.1
    · exact hA2_inK z hz
  obtain ⟨A03, h03_in, h03_out, h03_sub, _, h03_bd⟩ := swP1Wire03_join_euc_vertical A02 A3 Metric.isOpen_thickening
    (fun q => by rw [h02_out q, hA2_out q, hA3_in q]) h02_bd (fun z hz => (hA3_bd z hz).2)
    (fun q => hA3_inK _ (hq_mem q)) (by linarith) (by linarith)
  have h03_K : ∀ w ∈ A03.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ K_open_ang := fun w hw => by
    rcases h03_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩
    · exact h02_K w h1
    · exact hV.1
    · exact hA3_inK z hz
  obtain ⟨A_slide, hSl_in, hSl_out, hSl_sub, _, hSl_bd⟩ := swP1Wire03_join_euc_vertical A03 A4 Metric.isOpen_thickening
    (fun q => by rw [h03_out q, hA3_out q, hA4_in q]) h03_bd (fun z hz => (hA4_bd z hz).2)
    (fun q => hA4_inK _ (hq_mem q)) (by linarith) (by linarith [h5dR, hdR0])
  have hSl_K : ∀ w ∈ A_slide.F '' cdx25B_annulus, (euc4ToEuc2Prod w).1 ∈ K_open_ang := fun w hw => by
    rcases hSl_sub hw with (h1 | hV) | ⟨z, hz, rfl⟩
    · exact h03_K w h1
    · exact hV.1
    · exact hA4_inK z hz
  -- 3. Join `A_turn` (`R_v - δ_qb → R0`) with `A_slide` (`R0 → R_hi`) inside open `V_join` (`R_v + 3*a_q/4 < ‖v‖`):
  let V_join : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ K_open_ang ∧
    R_v + (3 / 4 : ℝ) * a_q < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_hi}
  have hVj_open : IsOpen V_join :=
    (Metric.isOpen_thickening.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSeam_ts : ∀ q : attachingRegion,
      A_turn.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_slide.F (handleToEuc4 q.1) := fun q => by
    rw [hSl_in q, h03_in q, h02_in q, h01_in q, hA0_in q]
    change T_ang (A_turn_flat.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTf_out q, hqb_in q]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T_ang _)]
    congr 1; refine Prod.ext ?_ ?_
    · rw [(hT_parts _).1, hLsl_apply]
      cases isB
      · ext i; fin_cases i
        · simp [a_mid, euc2ProdToEuc4, mkEuc4]
        · cases sgn <;> simp [a_mid, s_dir, euc2ProdToEuc4, mkEuc4] <;> ring
      · ext i; fin_cases i
        · cases sgn <;> simp [a_mid, s_dir, euc2ProdToEuc4, mkEuc4] <;> ring
        · simp [a_mid, euc2ProdToEuc4, mkEuc4]
    · rw [(hT_parts _).2]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, R0]
  have hDisj_ts : Disjoint (A_turn.F '' cdx25B_openAnnulus) (A_slide.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hTurn_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2.2.1 hz₁
    have h2 := (hSl_bd z₂ hz₂).1
    rw [← hEq] at h1; dsimp only [R0] at h2; linarith
  have hRoom_ts : ∀ q : attachingRegion, A_slide.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    refine ⟨hSl_K _ ⟨_, hq_mem q, rfl⟩, ?_, ?_⟩
    · rw [hSl_in q, h03_in q, h02_in q, h01_in q, hA0_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg hR0_pos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [R0, a_q]; linarith
    · rw [hSl_in q, h03_in q, h02_in q, h01_in q, hA0_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg hR0_pos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [R0, a_q]; linarith
  obtain ⟨A_all, hAll_in, hAll_out, hAll_sub, hAll_open⟩ :=
    cdx25B2_join_annuli A_turn A_slide hVj_open hSeam_ts hDisj_ts hRoom_ts
  refine ⟨A_all, ?_, ?_, ?_⟩
  · intro q; rw [hAll_in q]
    change sub24Prot_torAngleChart (T_ang (A_turn_flat.F (handleToEuc4 q.1))) = _
    rw [hTf_in q, hqb_out q]
    have htp := hT_parts (euc2ProdToEuc4 (WithLp.toLp 2 ![q₁ * q.1.2.1 0, s₂₀ + s_qb * a_q],
      (R_v + δ_qb * q.1.2.1 1) • q.1.1.1))
    unfold sub24Prot_torAngleChart
    rw [htp.1, htp.2]
    have hsnd : ∀ x y : Euc 2, euc4SndCLM (euc2ProdToEuc4 (x, y)) = y := fun x y => by
      simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsnd]
    have hs2_ex : s₂₀ + s_qb * a_q = exitAng := by rw [hsqb_eq]; dsimp only [s₂₀]; ring
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, euc2ProdToEuc4, mkEuc4,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs2_ex]; dsimp only [exitAng]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← rotAngle2D_add, add_comm]
    · simp only [↓reduceIte, euc2ProdToEuc4, mkEuc4,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hs2_ex]; dsimp only [exitAng]; simp only [↓reduceIte]
      rw [← rotAngle2D_add, add_comm]
  · intro q; rw [hAll_out q, hSl_out q, hA4_out q, hLsl_apply]
  · intro z hz
    have hAll_bd : ∀ w ∈ A_all.F '' cdx25B_annulus,
        (euc4ToEuc2Prod w).1 ∈ K_ang ∧ R_v - δ_qb ≤ ‖(euc4ToEuc2Prod w).2‖ ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ R_hi ∧
        (R_v + δ_r / 4 < ‖(euc4ToEuc2Prod w).2‖ ∨
          0 ≤ s_dir * ((if isB then (euc4ToEuc2Prod w).1 0 else (euc4ToEuc2Prod w).1 1) - exitAng)) := by
      intro w hw
      rcases hAll_sub hw with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
      · have h := hTurn_bd z₁ hz₁
        exact ⟨Metric.thickening_subset_cthickening _ _ h.1, h.2.1,
          h.2.2.1.trans (by dsimp only [a_q]; linarith), Or.inr h.2.2.2.1⟩
      · have hv := hV.2.1; dsimp only [a_q] at hv
        exact ⟨Metric.thickening_subset_cthickening _ _ hV.1, by linarith,
          hV.2.2.le, Or.inl (by linarith)⟩
      · have h := hSl_bd z₂ hz₂
        exact ⟨Metric.thickening_subset_cthickening _ _ (hSl_K _ ⟨z₂, hz₂, rfl⟩),
          by dsimp only [R0, a_q] at h; linarith [h.1], h.2.1,
          Or.inl (by dsimp only [R0, a_q] at h; linarith [h.1])⟩
    have h0 := hAll_bd (A_all.F z) ⟨z, hz, rfl⟩
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, fun h1z => ?_⟩
    rcases hAll_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · have h1_lt : 1 < ‖(euc4ToEuc2Prod z₁).1‖ := lt_of_le_of_ne hz₁.1 fun h1 => by
        let q₁ : attachingRegion :=
          ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr h1.symm.le⟩,
            ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩),
           mem_sphere_zero_iff_norm.mpr h1.symm⟩
        have hqz : handleToEuc4 q₁.1 = z₁ := by
          simp [handleToEuc4, q₁, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hFeq : A_all.F z = A_all.F (handleToEuc4 q₁.1) := by
          rw [hAll_in q₁, hqz, hEq]
        have hzEq := A_all.hinj hz (hq_mem q₁) hFeq
        have hnorm := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hzEq
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₁, ← h1] at hnorm
        linarith
      have h := (hTurn_bd z₁ hz₁).2.2.2.2.2 h1_lt
      rw [hEq] at h; exact Or.inr h
    · have hv := hV.2.1; dsimp only [a_q] at hv; exact Or.inl (by linarith)
    · have h := hSl_bd z₂ hz₂
      rw [hEq] at h; exact Or.inl (by dsimp only [R0, a_q] at h; linarith [h.1])

end GeneralAngleBridge

#print axioms swP1Wire03B_rotAngle2D_inj_Ioo
#print axioms swP1Wire03B_torAngleChart_not_mem_basisAB
#print axioms swP1Wire03B_torusChordMap_not_mem_basisAB
#print axioms swP1Wire03B_seamCross_and_extRoom_openTor
#print axioms swP1Wire03B_general_exitRim_to_targetAngle_euc4

end Poincare4DModern.Core
