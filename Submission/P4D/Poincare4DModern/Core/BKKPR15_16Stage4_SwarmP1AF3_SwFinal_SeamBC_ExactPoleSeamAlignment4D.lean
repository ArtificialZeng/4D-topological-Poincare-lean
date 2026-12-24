/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupD_InOutExclusion4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_02_PureRealParameterChain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame B–C Exact Pole-Seam Alignment (`SwFinal_SeamBC`): Fields `#26 hSeam`, `#27 hRim_out`, & `#36 hIn_open_ownOut`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamBC_ExactPoleSeamAlignment4D`)

Compact (`≤ 28 KB`) exact pole-seam alignment resolving all 3 B–C merge mismatches between
Group B (`SwP1Wire_03/03B` + `SwFinal_GroupB`) and Group C (`SwP1MidJ_02D` / `SwPosGenus_04B` +
`SwFinal_GroupC`) with ZERO edits to peer files:
1. **Bool Reflection Algebra & Outgoing Flank Alignment (`swFinalSeamBC_precompOut_flankMatch`)**:
   Precomposes `A_out₀` with `tgRefl4D b_u true` (preserving closed & open annulus images verbatim)
   so `A_out` matches Group B's `tgRefl4D b_u b_n` pole rim `R_in • tgReflX2D b_u q.1.1.1` on BOTH
   `+` (`b_u = true`) and `-` (`b_u = false`) flanks and updates `#27 hRim_out` to
   `(b_q i := b_q₀ i == b_u i, b_w i := b_w₀ i)`.
2. **Global-Left-Inverse Euclidean Taper+Lift Cylinder (`swFinalSeamBC_taperLift_euc4`)** &
   **Manifold Pole-Collar Taper+Lift (`swFinalSeamBC_poleCollar_taperAndLift`)**:
   Breaks the `ρ_eff` vs `ρ_max` quantifier circularity between `SwP1Wire_03B` and `SwP1MidJ_02D`
   by tapering `(ρ_0, R_0) → (ρ_1, R_1)` (`0 < ρ_1`, `1 < R_0 < R_1`) inside an injective Whitney
   pole ball using ONLY the weak ceiling `R_0 * (S1.ρ l).1 < ‖v_raw‖ → W.extMap z ∉ A_in₀`
   (handling `‖v_raw‖ = R_0 * (S1.ρ l).1` automatically via `A_in₀.hinj`!), guaranteeing strict
   `< R_1 * (S1.ρ l).1` on `cdx25B_openAnnulus`!
3. **Pure-Real `SwP1MidJ_02D` Split-Ramp Radii (`swFinalSeamBC_splitRamp_radii_from_rhoUser`)** &
   **Master B–C Closer (`swFinalSeamBC_exact_hSeam_and_radialSplit`)**:
   Simultaneously closes verbatim `#26 hSeam`, `#27 hRim_out`, and `#36 hIn_open_ownOut` while
   preserving `#17 hRim_in` and strict-inner-open containment!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Reflection Algebra & Outgoing Flank Precomposition (`b_u : Bool`) -/

section ReflectionAndOutFlank

lemma swFinalSeamBC_tgReflX_comp (a b : Bool) (v : Euc 2) :
    tgReflX2D a (tgReflX2D b v) = tgReflX2D (a == b) v := by
  cases a <;> cases b <;> (ext i; fin_cases i <;> simp [tgReflX2D])

lemma swFinalSeamBC_tgReflY_comp (a b : Bool) (v : Euc 2) :
    tgReflY2D a (tgReflY2D b v) = tgReflY2D (a == b) v := by
  cases a <;> cases b <;> (ext i; fin_cases i <;> simp [tgReflY2D])

lemma swFinalSeamBC_tgReflY_tgReflX_comm (a b : Bool) (v : Euc 2) :
    tgReflY2D a (tgReflX2D b v) = tgReflX2D b (tgReflY2D a v) := by
  cases a <;> cases b <;> (ext i; fin_cases i <;> simp [tgReflX2D, tgReflY2D])

lemma swFinalSeamBC_tgReflY_true (v : Euc 2) : tgReflY2D true v = v := by
  ext i; fin_cases i <;> simp [tgReflY2D]

/-- Exact simplification of Group B's `tgRefl4D b_u b_n` pole normal frame:
`tgReflY2D flipW (tgReflX2D b_pole (tgReflY2D b_n ξ)) = tgReflY2D (flipW == b_n) (tgReflX2D b_pole ξ)`. -/
lemma swFinalSeamBC_poleFrame_collapse (flipW b_pole b_n : Bool) (v : Euc 2) :
    tgReflY2D flipW (tgReflX2D b_pole (tgReflY2D b_n v)) =
      tgReflY2D (flipW == b_n) (tgReflX2D b_pole v) := by
  rw [← swFinalSeamBC_tgReflY_tgReflX_comm b_n b_pole v, swFinalSeamBC_tgReflY_comp]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swSeamBC_tgRefl4D_prod (b_u b_n : Bool) (z : Euc4) :
    euc4ToEuc2Prod (tgRefl4D b_u b_n z) =
      (tgReflX2D b_u (euc4ToEuc2Prod z).1, tgReflY2D b_n (euc4ToEuc2Prod z).2) := by
  have hz : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
    rw [Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  conv_lhs => rw [hz]
  rw [tgRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **Outgoing Flank Alignment (`swFinalSeamBC_precompOut_flankMatch`)**:
Precomposes ANY outgoing annulus `A_out₀` (from `SwP1MidJ_02D` OR `SwPosGenus_04B`) by
`tgRefl4D b_u true`, matching Group B's `b_u` flank reflection `R_in • tgReflX2D b_u q.1.1.1` at
`s = 1`, shifting `#27 hRim_out` to `(b_q₀ == b_u, b_w₀)`, and keeping closed & open annulus images
100% EQUAL to `A_out₀`. -/
theorem swFinalSeamBC_precompOut_flankMatch
    (A_out₀ : Cdx25B2RegularAnnulus M) (Φ_pole H_don : Euc4 → M)
    (z_p : Euc 2) (flipW_eff b_pole b_u b_q₀ b_w₀ : Bool) (ρ_w R_in : ℝ)
    (hIn₀ : ∀ q : attachingRegion,
      A_out₀.F (handleToEuc4 q.1) =
        Φ_pole (euc2ProdToEuc4
          (z_p + ρ_w • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)))
    (hOut₀ : ∀ q : attachingRegion,
      A_out₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q₀ q.1.1.1, tgReflX2D b_w₀ q.1.2.1))) :
    ∃ A_out : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_out.F (handleToEuc4 q.1) =
          Φ_pole (euc2ProdToEuc4
            (z_p + ρ_w • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1),
              R_in • tgReflX2D b_u q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_out.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          H_don (euc2ProdToEuc4
            ((1 / 4 : ℝ) • tgReflX2D (b_q₀ == b_u) q.1.1.1, tgReflX2D b_w₀ q.1.2.1))) ∧
      A_out.F '' cdx25B_annulus = A_out₀.F '' cdx25B_annulus ∧
      A_out.F '' cdx25B_openAnnulus = A_out₀.F '' cdx25B_openAnnulus := by
  let J : Euc4 →L[ℝ] Euc4 := tgRefl4D b_u true
  have hmemA : ∀ z : Euc4, J z ∈ cdx25B_annulus ↔ z ∈ cdx25B_annulus := fun z => by
    simp only [J, cdx25B_annulus, mem_ofPred_eq, swSeamBC_tgRefl4D_prod, tgReflX2D_norm, tgReflY2D_norm]
  have hmemO : ∀ z : Euc4, J z ∈ cdx25B_openAnnulus ↔ z ∈ cdx25B_openAnnulus := fun z => by
    simp only [J, cdx25B_openAnnulus, mem_ofPred_eq, swSeamBC_tgRefl4D_prod, tgReflX2D_norm, tgReflY2D_norm]
  have hReg := cdx25B2_precomp_regular (M := M) (U := Set.univ) (V := A_out₀.U) (F := A_out₀.F) (J := J)
    isOpen_univ A_out₀.hU A_out₀.hcd A_out₀.hbij J.contDiff.contDiffOn (fun _ _ => by
      rw [ContinuousLinearMap.fderiv]
      exact Function.Involutive.bijective (tgRefl4D_invol b_u true))
  let A_out : Cdx25B2RegularAnnulus M := {
    U := Set.univ ∩ J ⁻¹' A_out₀.U
    F := A_out₀.F ∘ J
    hU := hReg.1
    hSub := fun z hz => ⟨Set.mem_univ z, A_out₀.hSub ((hmemA z).mpr hz)⟩
    hcd := hReg.2.1
    hbij := hReg.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      (Function.Involutive.bijective (tgRefl4D_invol b_u true)).1
        (A_out₀.hinj ((hmemA z₁).mpr hz₁) ((hmemA z₂).mpr hz₂) hEq) }
  let qRefl (q : attachingRegion) : attachingRegion :=
    ⟨(⟨tgReflX2D b_u q.1.1.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩,
      q.1.2), mem_sphere_zero_iff_norm.mpr (by
        change ‖tgReflX2D b_u q.1.1.1‖ = 1; rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
  refine ⟨A_out, fun q => ?_, fun q => ?_, ?_, ?_⟩
  · change A_out₀.F (tgRefl4D b_u true (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    rw [tgRefl4D_apply, swFinalSeamBC_tgReflY_true]
    exact hIn₀ (qRefl q)
  · change A_out₀.F (tgRefl4D b_u true (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [tgRefl4D_apply, map_smul, swFinalSeamBC_tgReflY_true]
    have h := hOut₀ (qRefl q)
    change A_out₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • tgReflX2D b_u q.1.1.1, q.1.2.1)) =
      H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q₀ (tgReflX2D b_u q.1.1.1), tgReflX2D b_w₀ q.1.2.1)) at h
    rw [h, swFinalSeamBC_tgReflX_comp]
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨J z, (hmemA z).mpr hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨J w, (hmemA w).mpr hw, by change A_out₀.F (tgRefl4D b_u true (tgRefl4D b_u true w)) = _; rw [tgRefl4D_invol]⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨J z, (hmemO z).mpr hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨J w, (hmemO w).mpr hw, by change A_out₀.F (tgRefl4D b_u true (tgRefl4D b_u true w)) = _; rw [tgRefl4D_invol]⟩

end ReflectionAndOutFlank

/-! ## Section 2: Global-Left-Inverse Euclidean Taper+Lift Cylinder (`(ρ₀, R₀) → (ρ₁, R₁)`) -/

section EucTaperLift

/-- **Explicit Global-Left-Inverse Radial-Taper + Lift Cylinder in `Euc4` (`swFinalSeamBC_taperLift_euc4`)**:
Connects `(z_p + ρ₀ • L ξ, R₀ • tgReflX2D b_u θ)` at `s = 1` to
`(z_p + ρ₁ • L ξ, R₁ • tgReflX2D b_u θ)` at `s = 3/2` for ANY `0 < ρ₀, 0 < ρ₁` and `0 < R₀ < R₁`,
with exact linear `‖snd‖ = R₀ + 2(‖fst‖ - 1)(R₁ - R₀)` (so `‖snd‖ = R₀ ↔ ‖fst‖ = 1` and
`z ∈ cdx25B_openAnnulus → ‖snd‖ < R₁`). -/
theorem swFinalSeamBC_taperLift_euc4
    (z_p : Euc 2) (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L) (b_u : Bool)
    {ρ₀ ρ₁ R₀ R₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (z_p + ρ₀ • L q.1.2.1, R₀ • tgReflX2D b_u q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (z_p + ρ₁ • L q.1.2.1, R₁ • tgReflX2D b_u q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        ‖(euc4ToEuc2Prod (A.F z)).1 - z_p‖ ≤ max ρ₀ ρ₁ * ‖L‖ ∧
        R₀ ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R₁ ∧
        (‖(euc4ToEuc2Prod (A.F z)).2‖ = R₀ → ‖(euc4ToEuc2Prod z).1‖ = 1) ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R₁)) := by
  let eL : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let mρ : ℝ := min ρ₀ ρ₁
  have hmρ0 : 0 < mρ := lt_min hρ₀ hρ₁
  let δ_u : ℝ := min (1 / 4 : ℝ) (min (R₀ / (4 * (R₁ - R₀))) (mρ / (4 * (|ρ₁ - ρ₀| + 1))))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  have hδuR : δ_u ≤ R₀ / (4 * (R₁ - R₀)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδuρ : δ_u ≤ mρ / (4 * (|ρ₁ - ρ₀| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSub : cdx25B_annulus ⊆ U := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R₀ + (R₁ - R₀) * (2 * (s - 1))
  let ρFn : ℝ → ℝ := fun s => ρ₀ + (ρ₁ - ρ₀) * (2 * (s - 1))
  let sInv : ℝ → ℝ := fun t => 1 + (t - R₀) / (2 * (R₁ - R₀))
  have hrFn_pos : ∀ {s : ℝ}, 1 - δ_u < s → 0 < rFn s := fun {s} hs => by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R₁ - R₀))).mp hδuR
    dsimp only [rFn]; nlinarith
  have hρFn_pos : ∀ {s : ℝ}, 1 - δ_u < s → s < 3 / 2 + δ_u → 0 < ρFn s := fun {s} hs1 hs2 => by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|ρ₁ - ρ₀| + 1))).mp hδuρ
    have hle0 : mρ ≤ ρ₀ := min_le_left _ _
    have hle1 : mρ ≤ ρ₁ := min_le_right _ _
    dsimp only [ρFn]
    rcases le_total ρ₀ ρ₁ with h | h
    · have hab : |ρ₁ - ρ₀| = ρ₁ - ρ₀ := abs_of_nonneg (by linarith)
      rw [hab] at hmul; nlinarith
    · have hab : |ρ₁ - ρ₀| = ρ₀ - ρ₁ := (abs_of_nonpos (by linarith)).trans (by ring)
      rw [hab] at hmul; nlinarith
  have hsInv_rFn : ∀ s : ℝ, sInv (rFn s) = s := fun s => by
    dsimp only [sInv, rFn]; field_simp [(by linarith : (0 : ℝ) < R₁ - R₀).ne']; ring
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (z_p + ρFn ‖u‖ • L v, (rFn ‖u‖ * ‖u‖⁻¹) • tgReflX2D b_u u)
  let G : Euc4 → Euc4 := fun w =>
    let x := (euc4ToEuc2Prod w).1
    let y := (euc4ToEuc2Prod w).2
    let s := sInv ‖y‖
    euc2ProdToEuc4 ((s * ‖y‖⁻¹) • tgReflX2D b_u y, (ρFn s)⁻¹ • eL.symm (x - z_p))
  have hF_norm_snd : ∀ z ∈ U, ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := hrFn_pos hz.1
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (mul_nonneg hr0.le (inv_nonneg.mpr hu0.le)),
      tgReflX2D_norm, mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
  have hGF : ∀ z ∈ U, G (F z) = z := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := hrFn_pos hz.1
    have hρ0' : 0 < ρFn ‖(euc4ToEuc2Prod z).1‖ := hρFn_pos hz.1 hz.2.1
    have hy : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := hF_norm_snd z hz
    dsimp only [G]; rw [hy, hsInv_rFn]
    have hF1 : (euc4ToEuc2Prod (F z)).1 = z_p + ρFn ‖(euc4ToEuc2Prod z).1‖ • L (euc4ToEuc2Prod z).2 := by
      simp [F, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hF2 : (euc4ToEuc2Prod (F z)).2 =
        (rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • tgReflX2D b_u (euc4ToEuc2Prod z).1 := by
      simp [F, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hF1, hF2, add_sub_cancel_left, map_smul, map_smul, tgReflX2D_invol, smul_smul, smul_smul]
    have hc1 : ‖(euc4ToEuc2Prod z).1‖ * (rFn ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
        (rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
      field_simp [hu0.ne', hr0.ne']
    have hc2 : (ρFn ‖(euc4ToEuc2Prod z).1‖)⁻¹ * ρFn ‖(euc4ToEuc2Prod z).1‖ = 1 := inv_mul_cancel₀ hρ0'.ne'
    have hinvL : eL.symm (L (euc4ToEuc2Prod z).2) = (euc4ToEuc2Prod z).2 := eL.symm_apply_apply _
    rw [hc1, one_smul, hinvL, hc2, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm (𝕜 := ℝ) hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
    have hr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => rFn ‖(euc4ToEuc2Prod w).1‖) z :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul (hnorm.sub contDiffAt_const)))
    have hρ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ρFn ‖(euc4ToEuc2Prod w).1‖) z :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul (hnorm.sub contDiffAt_const)))
    have hinv : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖⁻¹) z :=
      hnorm.inv (by linarith [hz.1])
    have hc1 : ContDiffAt ℝ ∞ (fun w : Euc4 => z_p + ρFn ‖(euc4ToEuc2Prod w).1‖ • L (euc4ToEuc2Prod w).2) z :=
      contDiffAt_const.add (hρ_cd.smul (L.comp euc4SndCLM).contDiff.contDiffAt)
    have hc2 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        (rFn ‖(euc4ToEuc2Prod w).1‖ * ‖(euc4ToEuc2Prod w).1‖⁻¹) • tgReflX2D b_u (euc4ToEuc2Prod w).1) z :=
      (hr_cd.mul hinv).smul ((tgReflX2D b_u).comp euc4FstCLM).contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hc1.prodMk hc2)).contDiffWithinAt
  have hG_at : ∀ z ∈ U, ContDiffAt ℝ ∞ G (F z) := fun z hz => by
    have hy_norm : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := hF_norm_snd z hz
    have hr0 : 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := hrFn_pos hz.1
    have hρ0' : 0 < ρFn ‖(euc4ToEuc2Prod z).1‖ := hρFn_pos hz.1 hz.2.1
    have hy_ne : (euc4ToEuc2Prod (F z)).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hy_norm]; exact hr0.ne')
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).2‖) (F z) :=
      (contDiffAt_norm (𝕜 := ℝ) hy_ne).comp (F z) euc4SndCLM.contDiff.contDiffAt
    have hs_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => sInv ‖(euc4ToEuc2Prod w).2‖) (F z) :=
      contDiffAt_const.add ((hnorm.sub contDiffAt_const).div_const (2 * (R₁ - R₀)))
    have hρ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ρFn (sInv ‖(euc4ToEuc2Prod w).2‖)) (F z) :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul (hs_cd.sub contDiffAt_const)))
    have hρ_ne : ρFn (sInv ‖(euc4ToEuc2Prod (F z)).2‖) ≠ 0 := by rw [hy_norm, hsInv_rFn]; exact hρ0'.ne'
    have hinvY : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).2‖⁻¹) (F z) :=
      hnorm.inv (by rw [hy_norm]; exact hr0.ne')
    have hc1 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        (sInv ‖(euc4ToEuc2Prod w).2‖ * ‖(euc4ToEuc2Prod w).2‖⁻¹) • tgReflX2D b_u (euc4ToEuc2Prod w).2) (F z) :=
      (hs_cd.mul hinvY).smul ((tgReflX2D b_u).comp euc4SndCLM).contDiff.contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        (ρFn (sInv ‖(euc4ToEuc2Prod w).2‖))⁻¹ • eL.symm ((euc4ToEuc2Prod w).1 - z_p)) (F z) :=
      (hρ_cd.inv hρ_ne).smul (eL.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (F z)
        (euc4FstCLM.contDiff.contDiffAt.sub contDiffAt_const))
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z) (hc1.prodMk hc2)
  have hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    rw [chartAt_self_eq]; change Function.Bijective (fderiv ℝ F z)
    have hF_diff : DifferentiableAt ℝ F z := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hG_diff : DifferentiableAt ℝ G (F z) := (hG_at z hz).differentiableAt (by simp)
    have hev : G ∘ F =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hU_open.mem_nhds hz) hGF
    have hcomp : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hG_diff hF_diff, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F z) := Function.LeftInverse.injective (g := fderiv ℝ G (F z)) fun v => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcomp; simpa using this
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨⟨U, F, hU_open, hSub, contMDiffOn_iff_contDiffOn.mpr hF_cd, hbij,
    fun z₁ hz₁ z₂ hz₂ hEq => by rw [← hGF z₁ (hSub hz₁), ← hGF z₂ (hSub hz₂), hEq]⟩,
    fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change euc2ProdToEuc4 _ = _
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1, rFn, ρFn]
    norm_num
  · have hq32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    change euc2ProdToEuc4 _ = _
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hq32, rFn, ρFn, map_smul, smul_smul]
    refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
    · exact congrArg (z_p + ·) (congrArg (· • L q.1.2.1) (by ring))
    · exact congrArg (· • tgReflX2D b_u q.1.1.1) (by ring)
  · have hn := hF_norm_snd z (hSub hz)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - z_p‖ ≤ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hρFn_pos (hSub hz).1 (hSub hz).2.1).le]
      have hρle : ρFn ‖(euc4ToEuc2Prod z).1‖ ≤ max ρ₀ ρ₁ := by
        have h1 : ρ₀ ≤ max ρ₀ ρ₁ := le_max_left _ _
        have h2 : ρ₁ ≤ max ρ₀ ρ₁ := le_max_right _ _
        dsimp only [ρFn]; nlinarith [hz.1, hz.2.1]
      have hLv : ‖L (euc4ToEuc2Prod z).2‖ ≤ ‖L‖ :=
        (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) hz.2.2)
      exact mul_le_mul hρle hLv (norm_nonneg _) (le_trans hρ₀.le (le_max_left _ _))
    · rw [hn]; dsimp only [rFn]; nlinarith [hz.1]
    · rw [hn]; dsimp only [rFn]; nlinarith [hz.2.1]
    · intro hEq; rw [hn] at hEq; dsimp only [rFn] at hEq; nlinarith
    · intro hzo; rw [hn]; dsimp only [rFn]; nlinarith [hzo.2.1]

end EucTaperLift

/-! ## Section 3: Manifold Pole-Collar Taper+Lift (`A_in₀.hinj` Automatic Seam Disjointness!) -/

section ManifoldTaperLift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

omit [SecondCountableTopology M] in
private lemma swSeamBC_isOpen_image_of_bij {f : Euc4 → M} {V U : Set Euc4}
    (hU : IsOpen U) (hUV : U ⊆ V)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f V)
    (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := (hcd.continuousOn.mono hUV).isOpen_inter_preimage hU e.open_source
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono (inter_subset_left.trans hUV)) fun _ h => h.2)
  have hbx := hbij x (hUV hxU)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds ⟨hxU, mem_chart_source Euc4 (f x)⟩)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open)
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    have hinv : loc.symm (e (f x)) = x := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source
    change loc.symm (e (f x)) ∈ W₀; rw [hinv]; exact ⟨hxU, mem_chart_source Euc4 (f x)⟩
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy => ?_
  exact ⟨loc.symm (e y), hy.2.2.1, e.injOn hy.2.2.2 hy.1 (loc.right_inv hy.2.1)⟩

private lemma swSeamBC_norm_sub_z0 (u₀ : Euc 2) (z : Euc4) :
    ‖z - euc2ProdToEuc4 (u₀, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have hsub : z - euc2ProdToEuc4 (u₀, 0) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
    calc z - euc2ProdToEuc4 (u₀, 0)
        = euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (u₀, 0) := by
            rw [show euc2ProdToEuc4CLM (euc4ToEuc2Prod z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]; rfl
      _ = euc2ProdToEuc4CLM (euc4ToEuc2Prod z - (u₀, 0)) := (map_sub _ _ _).symm
      _ = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
            simp only [Prod.sub_def, sub_zero]; rfl
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)‖ ^ 2 =
      ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)),
    norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (euc4ToEuc2Prod z).2]

/-- **Manifold Pole-Collar Taper+Lift (`swFinalSeamBC_poleCollar_taperAndLift`)**:
Appends `swFinalSeamBC_taperLift_euc4` inside a regular injective Whitney pole ball
`Metric.ball (z_p.1, 0) r_room` to ANY incoming annulus `A_in₀` (already precomposed with
`tgRefl4D b_u b_n`), tapering `(ρ_0, R_0) → (ρ_1, R_1)` using ONLY the weak ceiling
`R_0 * (S1.ρ l).1 < ‖snd z‖ → W.extMap z ∉ A_in₀` (`‖snd z‖ = R_0 * (S1.ρ l).1` is discharged
automatically via `A_in₀.hinj`!). -/
theorem swFinalSeamBC_poleCollar_taperAndLift
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) (flipW_eff b_pole b_u : Bool) {ρ_0 ρ_1 R_0 R_1 r_room : ℝ}
    (hρ0 : 0 < ρ_0) (hρ1 : 0 < ρ_1) (hR0_1 : 1 < R_0) (hR_lt : R_0 < R_1)
    (hball_a : ‖(z_p : Euc 2)‖ + ρ_0 ≤ S1.B.a l)
    (hfit : max ρ_0 ρ_1 + R_1 * (S1.ρ l).1 < r_room)
    (hroom_bij : ∀ z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘
        (Qv.Q.S.whitney l).extMap) z))
    (hroom_inj : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room))
    {U_safe : Set M} (hUsafe_open : IsOpen U_safe)
    (hUsafe_cyl : (Qv.Q.S.whitney l).extMap ''
      {z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room |
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1} ⊆ U_safe)
    (A_in₀ : Cdx25B2RegularAnnulus M)
    (hIn₀_out : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          (z_p.1 + ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1), R_0 • tgReflX2D b_u q.1.1.1)))
    (hIn₀_ceiling : ∀ z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room,
      R_0 * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        (Qv.Q.S.whitney l).extMap z ∉ A_in₀.F '' cdx25B_annulus) :
    let W := Qv.Q.S.whitney l
    let z₀ : Euc4 := euc2ProdToEuc4 (z_p.1, 0)
    ∃ A_in : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_in.F (handleToEuc4 q.1) = A_in₀.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          W.extMap (euc2ProdToEuc4
            (z_p.1 + ρ_1 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1),
              (R_1 * (S1.ρ l).1) • tgReflX2D b_u q.1.1.1))) ∧
      A_in.F '' cdx25B_annulus ⊆ A_in₀.F '' cdx25B_annulus ∪
        (U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
          (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1}) ∧
      A_in.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A_in₀.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪
          (U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
            (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1}) ∧
      (∀ y ∈ A_in.F '' cdx25B_openAnnulus,
        y ∈ A_in₀.F '' cdx25B_annulus ∨
        ∃ z ∈ Metric.ball z₀ r_room, ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1 ∧ y = W.extMap z) := by
  intro W z₀
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  let L_pol : Euc 2 →L[ℝ] Euc 2 := (tgReflY2D flipW_eff).comp (tgReflX2D b_pole)
  have hLpol_bij : Function.Bijective L_pol :=
    Function.bijective_iff_has_inverse.mpr ⟨(tgReflX2D b_pole).comp (tgReflY2D flipW_eff),
      fun v => by change tgReflX2D b_pole (tgReflY2D flipW_eff (tgReflY2D flipW_eff (tgReflX2D b_pole v))) = v
                  rw [tgReflY2D_invol, tgReflX2D_invol],
      fun v => by change tgReflY2D flipW_eff (tgReflX2D b_pole (tgReflX2D b_pole (tgReflY2D flipW_eff v))) = v
                  rw [tgReflX2D_invol, tgReflY2D_invol]⟩
  have hLpol_norm : ‖L_pol‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp only [L_pol, ContinuousLinearMap.comp_apply, tgReflY2D_norm, tgReflX2D_norm, one_mul, le_refl]
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_bd⟩ :=
    swFinalSeamBC_taperLift_euc4 z_p.1 L_pol hLpol_bij b_u hρ0 hρ1
      (by nlinarith : (0 : ℝ) < R_0 * (S1.ρ l).1) (by nlinarith : R_0 * (S1.ρ l).1 < R_1 * (S1.ρ l).1)
  have hAe_ball : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ Metric.ball z₀ r_room := fun z hz => by
    obtain ⟨h1, _, h3, _, _⟩ := hAe_bd z hz
    have hmax0 : 0 ≤ max ρ_0 ρ_1 := hρ0.le.trans (le_max_left _ _)
    have h1' : ‖(euc4ToEuc2Prod (A_euc.F z)).1 - z_p.1‖ ≤ max ρ_0 ρ_1 :=
      h1.trans (mul_le_of_le_one_right hmax0 hLpol_norm)
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [swSeamBC_norm_sub_z0 z_p.1 (A_euc.F z)]
  let A_lift : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc Metric.isOpen_ball W.contMDiff_extMap.contMDiffOn
      hroom_bij hroom_inj (image_subset_iff.mpr hAe_ball)
  have hu_le : ∀ q : attachingRegion,
      ‖z_p.1 + ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1)‖ ≤ S1.B.a l := fun q => by
    have htri := norm_add_le z_p.1 (ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1))
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflY2D_norm, tgReflX2D_norm] at htri
    have hq1 : ρ_0 * ‖q.1.2.1‖ ≤ ρ_0 := mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  have hSeam : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_lift.F (handleToEuc4 q.1) := fun q => by
    rw [hIn₀_out q, sub24_08E_baseF_eq_whitneyExt_linear S1 l (hu_le q)]
    change W.extMap _ = W.extMap (A_euc.F (handleToEuc4 q.1))
    rw [hAe_in q, smul_smul, mul_comm (S1.ρ l).1 R_0]; rfl
  -- Automatic disjointness of `A_in₀ '' openAnnulus` and `A_lift '' annulus` from `hIn₀_ceiling` + `A_in₀.hinj`!
  have hDisj : Disjoint (A_in₀.F '' cdx25B_openAnnulus) (A_lift.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁_ann : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    rcases eq_or_lt_of_le (hAe_bd z₂ hz₂).2.1 with hEqR | hGtR
    · have hz₂_1 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := (hAe_bd z₂ hz₂).2.2.2.1 hEqR.symm
      obtain ⟨q, hqz₂⟩ := cdx25B2_at_radius 1 zero_lt_one hz₂_1 hz₂.2.2
      have hq_handle : z₂ = handleToEuc4 q.1 := by simpa [handleToEuc4, one_smul] using hqz₂
      have hEq_rim : A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_in₀.F z₁ := by
        rw [hSeam q, ← hq_handle]; exact hEq
      have hq32_ann : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
        cdx25B2_param_mem (by norm_num) le_rfl q
      have hz₁_eq := A_in₀.hinj hq32_ann hz₁_ann hEq_rim
      have hnorm := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hz₁_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hnorm
      linarith [hz₁.2.1]
    · exact hIn₀_ceiling (A_euc.F z₂) (hAe_ball z₂ hz₂) hGtR ⟨z₁, hz₁_ann, hEq.symm⟩
  have hLift_sub_cyl : A_lift.F '' cdx25B_annulus ⊆
      W.extMap '' {z ∈ Metric.ball z₀ r_room |
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A_euc.F z, ⟨hAe_ball z hz, (hAe_bd z hz).2.1, (hAe_bd z hz).2.2.1⟩, rfl⟩
  let U_mid : Set Euc4 := Metric.ball z₀ r_room ∩
    {z : Euc4 | (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1}
  have hUmid_open : IsOpen U_mid :=
    Metric.isOpen_ball.inter ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let V_mid : Set M := U_safe ∩ W.extMap '' U_mid
  have hVmid_open : IsOpen V_mid :=
    hUsafe_open.inter (swSeamBC_isOpen_image_of_bij hUmid_open inter_subset_left
      W.contMDiff_extMap.contMDiffOn hroom_bij)
  have hRoom : ∀ q : attachingRegion, A_lift.F (handleToEuc4 q.1) ∈ V_mid := fun q => by
    have hqm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨hUsafe_cyl (hLift_sub_cyl ⟨_, hqm, rfl⟩), A_euc.F (handleToEuc4 q.1),
      ⟨hAe_ball _ hqm, ?_, ?_⟩, rfl⟩
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
  obtain ⟨A_in, hIn_eq, hOut_eq, hSub, hOpen, hStrict⟩ :=
    sub24_08D_join_two_regular_annuli A_in₀ A_lift hVmid_open hSeam hDisj hRoom
  have hBox_sub : V_mid ∪ A_lift.F '' cdx25B_annulus ⊆
      U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
        (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1} := by
    rintro y (⟨hU, z, hz, rfl⟩ | hyL)
    · exact ⟨hU, z, ⟨hz.1, hz.2.1, hz.2.2.le⟩, rfl⟩
    · rcases hLift_sub_cyl hyL with ⟨z, hz, rfl⟩
      exact ⟨hUsafe_cyl ⟨z, hz, rfl⟩, z, ⟨hz.1, by nlinarith [hz.2.1], hz.2.2⟩, rfl⟩
  refine ⟨A_in, hIn_eq, fun q => ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [hOut_eq q]; change W.extMap (A_euc.F _) = _; rw [hAe_out q]; rfl
  · exact hSub.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr (hBox_sub (Or.inl hV))
      · exact Or.inr (hBox_sub (Or.inr hL))
  · exact hStrict.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr (hBox_sub (Or.inl hV))
      · exact Or.inr (hBox_sub (Or.inr hL))
  · rcases hOpen hy with (h1 | ⟨_, z, hz, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨z, hz.1, hz.2.2, rfl⟩
    · exact Or.inr ⟨A_euc.F w, hAe_ball w ⟨hw.1, hw.2.1.le, hw.2.2⟩,
        (hAe_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.2.2 hw, rfl⟩

end ManifoldTaperLift

/-! ## Section 4: Pure-Real `SwP1MidJ_02D` Split-Ramp Radii & Master B–C Seam Closer (`#26, #27, #36`) -/

section MasterSeamBC

/-- **Pure-Real `SwP1MidJ_02D` Split-Ramp Radii Verifier (`swFinalSeamBC_splitRamp_radii_from_rhoUser`)**:
For any `1 < R_0 < 9/8` and Stage-1 `0 < ρ_S1 ≤ ρ_user` satisfying `SwP1MidJ_02D.swP1MidJ_02D_pureQv_params_for_04A`,
explicitly produces `R_hi := (R_0 + 9/8) / 2`, `R_in := R_hi * ρ_S1`, `R_sync := (5/4) * ρ_S1`,
`R_mid := (3/2) * ρ_S1` satisfying EVERY `SwP1MidJ_02D` & `SwFinal_GroupC` radial bound! -/
theorem swFinalSeamBC_splitRamp_radii_from_rhoUser
    {R_0 ρ_S1 ρ_user R_col c_z L_φ L_αv δ_far : ℝ}
    (hR0_1 : 1 < R_0) (hR0_98 : R_0 < 9 / 8)
    (hρ0 : 0 < ρ_S1) (hρ_le : ρ_S1 ≤ ρ_user)
    (hLφ : 0 < L_φ) (hLαv : 0 < L_αv)
    (hRc : (3 / 2 : ℝ) * ρ_user < R_col)
    (hcz : (3 / 2 : ℝ) * ρ_user * L_αv < c_z / 4)
    (hδf : (1 + L_φ) * ((3 / 2 : ℝ) * ρ_user) < δ_far / 4) :
    let R_hi : ℝ := (R_0 + 9 / 8) / 2
    let R_in : ℝ := R_hi * ρ_S1
    let R_sync : ℝ := (5 / 4 : ℝ) * ρ_S1
    let R_mid : ℝ := (3 / 2 : ℝ) * ρ_S1
    R_0 < R_hi ∧ R_hi < 9 / 8 ∧
    0 < R_in ∧ R_in < R_sync ∧ R_sync < R_mid ∧ R_mid < R_col ∧
    L_αv * R_mid < c_z / 4 ∧ (1 + L_φ) * R_mid < δ_far / 4 := by
  intro R_hi R_in R_sync R_mid
  refine ⟨by dsimp only [R_hi]; linarith, by dsimp only [R_hi]; linarith,
    by dsimp only [R_in, R_hi]; positivity,
    by dsimp only [R_in, R_sync, R_hi]; nlinarith,
    by dsimp only [R_sync, R_mid]; nlinarith,
    by dsimp only [R_mid]; linarith,
    by dsimp only [R_mid]; nlinarith,
    by dsimp only [R_mid]; nlinarith⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **Master B–C Exact Pole-Seam Alignment (`swFinalSeamBC_exact_hSeam_and_radialSplit`)**:
Simultaneously across ALL `i : Bool × S2BPuncIdx Sel`:
- tapers & lifts Group B's incoming `A_in₀ i` from `(ρ_0 i, R_0 i)` to `(ρ_w i, R_hi i)` inside
  regular injective Whitney pole balls `Metric.ball (z_p i, 0) (r_room i)`,
- flank-aligns Group C's outgoing `A_out₀ i` via `tgRefl4D (b_u i) true`,
- discharges verbatim **Ledger Field `#26` (`hSeam`)**, **Ledger Field `#27` (`hRim_out`)** with
  explicit shared `(b_q i := b_q₀ i == b_u i, b_w i := b_w₀ i)`, and **Ledger Field `#36`
  (`hIn_open_ownOut`)** (via `SwFinal_GroupD.swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower`),
  while preserving `#17` inner rims, strict-inner-open containment, and exact `A_out` image sets! -/
theorem swFinalSeamBC_exact_hSeam_and_radialSplit
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (flipW_eff b_pole b_u b_q₀ b_w₀ : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 ρ_w R_0 R_hi r_room : Bool × S2BPuncIdx Sel → ℝ)
    (hρ0 : ∀ i, 0 < ρ_0 i) (hρw : ∀ i, 0 < ρ_w i)
    (hR0_1 : ∀ i, 1 < R_0 i) (hR_lt : ∀ i, R_0 i < R_hi i)
    (hball_a : ∀ i, ‖(z_p i : Euc 2)‖ + ρ_0 i ≤ S1.B.a (cdxAstra25_partnerBase Sel i.2))
    (hfit : ∀ i, max (ρ_0 i) (ρ_w i) + R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1 < r_room i)
    (hroom_bij : ∀ i, ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap z) ∘
        (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap) z))
    (hroom_inj : ∀ i, Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      (Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i)))
    (U_safe : Bool × S2BPuncIdx Sel → Set M) (hUsafe_open : ∀ i, IsOpen (U_safe i))
    (hUsafe_cyl : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      (Qv.Q.S.whitney l).extMap ''
        {z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
          R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1} ⊆
        U_safe i)
    (A_in₀ A_out₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hIn₀_out : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          ((z_p i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            R_0 i • tgReflX2D (b_u i) q.1.1.1)))
    (hIn₀_ceiling : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        R_0 i * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ (A_in₀ i).F '' cdx25B_annulus)
    (hOut₀_in : ∀ i (q : attachingRegion),
      let l := cdxAstra25_partnerBase Sel i.2
      (A_out₀ i).F (handleToEuc4 q.1) =
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4
          ((z_p i).1 + ρ_w i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ l).1) • q.1.1.1)))
    (hOut₀_out : ∀ i (q : attachingRegion),
      (A_out₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ i) q.1.1.1, tgReflX2D (b_w₀ i) q.1.2.1)))
    (hIn₀_disj_out₀ : ∀ i, Disjoint ((A_in₀ i).F '' cdx25B_annulus) ((A_out₀ i).F '' cdx25B_annulus))
    (hOut₀_noBelow : ∀ i,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i),
        ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
          (Qv.Q.S.whitney l).extMap z ∉ (A_out₀ i).F '' cdx25B_annulus) :
    let b_q : Bool × S2BPuncIdx Sel → Bool := fun i => (b_q₀ i == b_u i)
    let b_w : Bool × S2BPuncIdx Sel → Bool := b_w₀
    ∃ A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      (∀ i (q : attachingRegion), (A_in i).F (handleToEuc4 q.1) = (A_in₀ i).F (handleToEuc4 q.1)) ∧
      (∀ i (q : attachingRegion),
        (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)) ∧
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (A_out (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
            (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
              tgReflX2D (b_w (slot x j)) q.1.2.1))) ∧
      (∀ i, Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)) ∧
      (∀ i,
        let l := cdxAstra25_partnerBase Sel i.2
        (A_in i).F '' cdx25B_annulus ⊆ (A_in₀ i).F '' cdx25B_annulus ∪
          (U_safe i ∩ (Qv.Q.S.whitney l).extMap '' {z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
            (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1})) ∧
      (∀ i,
        let l := cdxAstra25_partnerBase Sel i.2
        (A_in i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
          (A_in₀ i).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪
            (U_safe i ∩ (Qv.Q.S.whitney l).extMap '' {z ∈ Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i) |
              (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi i * (S1.ρ l).1})) ∧
      (∀ i, (A_out i).F '' cdx25B_annulus = (A_out₀ i).F '' cdx25B_annulus) ∧
      (∀ i, (A_out i).F '' cdx25B_openAnnulus = (A_out₀ i).F '' cdx25B_openAnnulus) := by
  classical
  intro b_q b_w
  choose A_in hIn_in hIn_out hIn_ann hIn_strict hIn_open using fun i =>
    swFinalSeamBC_poleCollar_taperAndLift S1 (cdxAstra25_partnerBase Sel i.2) (z_p i)
      (flipW_eff i) (b_pole i) (b_u i) (hρ0 i) (hρw i) (hR0_1 i) (hR_lt i)
      (hball_a i) (hfit i) (hroom_bij i) (hroom_inj i) (hUsafe_open i) (hUsafe_cyl i)
      (A_in₀ i) (hIn₀_out i) (hIn₀_ceiling i)
  choose A_out hOut_in hOut_out hOut_ann hOut_open using fun i =>
    swFinalSeamBC_precompOut_flankMatch (A_out₀ i)
      (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
      (z_p i).1 (flipW_eff i) (b_pole i) (b_u i) (b_q₀ i) (b_w₀ i)
      (ρ_w i) (R_hi i * (S1.ρ (cdxAstra25_partnerBase Sel i.2)).1)
      (hOut₀_in i) (hOut₀_out i)
  refine ⟨A_in, A_out, hIn_in, fun i q => (hIn_out i q).trans (hOut_in i q).symm,
    fun x j q => hOut_out (slot x j) q, ?_, hIn_ann, hIn_strict, hOut_ann, hOut_open⟩
  refine swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower
    (fun i => Metric.ball (euc2ProdToEuc4 ((z_p i).1, 0)) (r_room i)) R_hi
    (fun i z hz hlt => by rw [hOut_ann i]; exact hOut₀_noBelow i z hz hlt)
    (fun i y hy => ?_)
  rcases hIn_open i y hy with hy₀ | ⟨z, hz, hlt, hyz⟩
  · exact Or.inr (by rw [hOut_ann i]; exact Set.disjoint_left.mp (hIn₀_disj_out₀ i) hy₀)
  · exact Or.inl ⟨z, hz, hlt, hyz⟩

end MasterSeamBC

#print axioms Poincare4DModern.Core.swFinalSeamBC_tgReflX_comp
#print axioms Poincare4DModern.Core.swFinalSeamBC_tgReflY_comp
#print axioms Poincare4DModern.Core.swFinalSeamBC_tgReflY_tgReflX_comm
#print axioms Poincare4DModern.Core.swFinalSeamBC_poleFrame_collapse
#print axioms Poincare4DModern.Core.swFinalSeamBC_precompOut_flankMatch
#print axioms Poincare4DModern.Core.swFinalSeamBC_taperLift_euc4
#print axioms Poincare4DModern.Core.swFinalSeamBC_poleCollar_taperAndLift
#print axioms Poincare4DModern.Core.swFinalSeamBC_splitRamp_radii_from_rhoUser
#print axioms Poincare4DModern.Core.swFinalSeamBC_exact_hSeam_and_radialSplit

end Poincare4DModern.Core
