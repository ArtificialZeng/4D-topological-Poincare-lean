/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_02_SimultaneousTwoFlankShellBridges4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Helpers & Stage-1 Seam-Crossing Exterior Room (`SwP1Wire_03A1`)
Compact fast-compiling foundations for `SwP1Wire_03A` / `SwP1Wire_03`:
1. `swP1Wire03_precomp_scale_refl`: normal-disk scaling + `tgReflX2D` precomposition of any
   `Cdx25B2RegularAnnulus M`.
2. `swP1Wire03_torusThick_snd_eq`: normal-coordinate recovery on `torusThickMap` for `‖v‖ < 2`.
3. `swP1Wire03AngleToChord`, `_eq`, `_chordToAngle`: exact smooth inverse of `sub24Prot_chordToAngle`.
4. `swP1Wire03_pureRadial_euc4`, `swP1Wire03_join_euc_vertical`: radial buffer & vertical Euclidean join.
5. `swP1Wire03_strict_exterior_room`: compact strict-retained-subset exterior room clearing any closed
   set `Z` disjoint from `Φ_B '' (A ×ˢ ClosedD2)` (not requiring disjointness from the outer collar!).
6. `swP1Wire03_seamCross_and_extRoom`: Stage-1 puncture-seam crossing exterior room straddling
   `∂B((S1.C k).u j, (S1.δ k).1 j)` inside `‖u‖ < 1 / 2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private r2b_stage1_Aret_helpers from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

/-! ## Section 1: Elementary Annulus Precomposition, `torusThickMap` Recovery, & Angle-to-Chord -/

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Euclidean norm-squared split on `euc2ProdToEuc4`. -/
theorem swP1Wire03_norm_sq_euc2Prod (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [v0_euc4_norm_sq_split]
  have h1 : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have h2 : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, h2]

/-- Precompose any `Cdx25B2RegularAnnulus M` with normal-disk scaling `0 < lam ≤ 1` and reflection
`tgReflX2D b_x`, staying strictly inside the original annulus image. -/
theorem swP1Wire03_precomp_scale_refl
    (A : Cdx25B2RegularAnnulus M) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (b_x : Bool) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A'.F (handleToEuc4 q.1) = A.F (euc2ProdToEuc4 (q.1.1.1, lam • tgReflX2D b_x q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, lam • tgReflX2D b_x q.1.2.1))) ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus := by
  let L : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (lam • (tgReflX2D b_x).comp euc4SndCLM))
  let Linv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (lam⁻¹ • (tgReflX2D b_x).comp euc4SndCLM))
  have hL_parts : ∀ z : Euc4,
      euc4ToEuc2Prod (L z) = ((euc4ToEuc2Prod z).1, lam • tgReflX2D b_x (euc4ToEuc2Prod z).2) := fun z =>
    euc4ToEuc2Prod_euc2ProdToEuc4 _
  have hL_left : ∀ z : Euc4, Linv (L z) = z := fun z => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Linv (L z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
    congr 1
    change euc4ToEuc2Prod (Linv (L z)) = euc4ToEuc2Prod z
    rw [show euc4ToEuc2Prod (Linv (L z)) = ((euc4ToEuc2Prod (L z)).1,
      lam⁻¹ • tgReflX2D b_x (euc4ToEuc2Prod (L z)).2) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
    rw [hL_parts, map_smul, tgReflX2D_invol, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul]
  have hL_right : ∀ z : Euc4, L (Linv z) = z := fun z => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (L (Linv z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
    congr 1
    change euc4ToEuc2Prod (L (Linv z)) = euc4ToEuc2Prod z
    rw [hL_parts, show euc4ToEuc2Prod (Linv z) = ((euc4ToEuc2Prod z).1,
      lam⁻¹ • tgReflX2D b_x (euc4ToEuc2Prod z).2) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
    rw [map_smul, tgReflX2D_invol, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
  have hL_bij : Function.Bijective L := Function.bijective_iff_has_inverse.mpr ⟨Linv, hL_left, hL_right⟩
  have hMapsAnn : ∀ z ∈ cdx25B_annulus, L z ∈ cdx25B_annulus := fun z hz => by
    refine ⟨by rw [hL_parts]; exact hz.1, by rw [hL_parts]; exact hz.2.1, ?_⟩
    rw [hL_parts, norm_smul, Real.norm_of_nonneg hlam0.le, tgReflX2D_norm]
    exact (mul_le_mul_of_nonneg_left hz.2.2 hlam0.le).trans (by linarith)
  have hMapsOpen : ∀ z ∈ cdx25B_openAnnulus, L z ∈ cdx25B_openAnnulus := fun z hz => by
    refine ⟨by rw [hL_parts]; exact hz.1, by rw [hL_parts]; exact hz.2.1, ?_⟩
    rw [hL_parts, norm_smul, Real.norm_of_nonneg hlam0.le, tgReflX2D_norm]
    exact (mul_le_mul_of_nonneg_left hz.2.2 hlam0.le).trans (by linarith)
  let A' : Cdx25B2RegularAnnulus M := {
    U := L ⁻¹' A.U
    F := A.F ∘ L
    hU := A.hU.preimage L.continuous
    hSub := fun z hz => A.hSub (hMapsAnn z hz)
    hcd := A.hcd.comp L.contDiff.contDiffOn.contMDiffOn (fun _ hz => hz)
    hbij := fun z hz => by
      have h1 := A.hbij (L z) hz
      have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (A.F (L z)) ∘ A.F) (L z) := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (A.F (L z))) (A.F (L z)) :=
          contMDiffAt_extChartAt (x := A.F (L z))
        have hcomp := hch.comp (L z) (A.hcd.contMDiffAt (A.hU.mem_nhds hz))
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
      have hfd : fderiv ℝ ((chartAt Euc4 (A.F (L z)) ∘ A.F) ∘ L) z =
          (fderiv ℝ (chartAt Euc4 (A.F (L z)) ∘ A.F) (L z)).comp L := by
        rw [fderiv_comp z hdiff1 L.differentiableAt, L.fderiv]
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (A.F (L z)) ∘ A.F) ∘ L) z)
      rw [hfd]; exact h1.comp hL_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := A.hinj (hMapsAnn z₁ hz₁) (hMapsAnn z₂ hz₂) hEq
      have h2 := congrArg Linv h1
      rwa [hL_left, hL_left] at h2
  }
  refine ⟨A', ?_, ?_, ?_, ?_⟩
  · intro q; change A.F (L (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = _
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (L _), hL_parts, euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro q; change A.F (L (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (L _), hL_parts, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨L z, hMapsAnn z hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨L z, hMapsOpen z hz, rfl⟩

/-- Normal-coordinate recovery on `torusThickMap` for all `‖v₁‖, ‖v₂‖ < 2` (covers `‖v‖ ≤ 9/8`). -/
theorem swP1Wire03_torusThick_snd_eq {θ₁ φ₁ θ₂ φ₂ v₁ v₂ : Euc 2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    (hv₁ : ‖v₁‖ < 2) (hv₂ : ‖v₂‖ < 2)
    (hEq : torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂) : v₁ = v₂ := by
  have h1 := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hEq
  have h2 := congrArg (fun x => ‖(euc4ToEuc2Prod x).2‖) hEq
  unfold torusThickMap at h1 h2
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  have hc : ∀ (v : Euc 2) (i : Fin 2), ‖v‖ < 2 → 0 < 1 + (1 / 4 : ℝ) * v i := fun v i hv => by
    have hi : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv
    linarith [(abs_lt.mp hi).1]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hc v₁ 0 hv₁).le, Real.norm_of_nonneg (hc v₂ 0 hv₂).le,
    hθ₁, hθ₂, mul_one, mul_one] at h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hc v₁ 1 hv₁).le, Real.norm_of_nonneg (hc v₂ 1 hv₂).le,
    hφ₁, hφ₂, mul_one, mul_one] at h2
  ext i; fin_cases i
  · change v₁ 0 = v₂ 0; linarith
  · change v₁ 1 = v₂ 1; linarith

/-- Smooth inverse of `sub24Prot_chordToAngle`: `(a₀, a₁) ↦ (2 sin(a₀ / 2), 2 sin(a₁ / 2))`. -/
def swP1Wire03AngleToChord (a : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![2 * Real.sin (a 0 / 2), 2 * Real.sin (a 1 / 2)]

theorem swP1Wire03_angleToChord_eq {a v : Euc 2}
    (ha0 : |a 0| < Real.pi / 2) (ha1 : |a 1| < Real.pi / 2) :
    torusChordMap (euc2ProdToEuc4 (swP1Wire03AngleToChord a, v)) =
      sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) := by
  have h1 : ∀ t : ℝ, |t| < Real.pi / 2 → chordS1 (2 * Real.sin (t / 2)) = rotAngle2D t torusBaseE0 := fun t ht => by
    have hcpos : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ht).1, Real.pi_pos],
        by linarith [(abs_lt.mp ht).2, Real.pi_pos]⟩
    have hsqrt : Real.sqrt (1 - (2 * Real.sin (t / 2)) ^ 2 / 4) = Real.cos (t / 2) := by
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 1 - (2 * Real.sin (t / 2)) ^ 2 / 4 = Real.cos (t / 2) ^ 2 by linarith,
        Real.sqrt_sq hcpos.le]
    ext i; fin_cases i
    · change (chordS1 (2 * Real.sin (t / 2))) 0 = (rotAngle2D t torusBaseE0) 0
      rw [rotAngle2D_torusBaseE0]; simp only [chordS1, Matrix.cons_val_zero]
      have h2 := Real.cos_two_mul' (t / 2); have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2; linarith
    · change (chordS1 (2 * Real.sin (t / 2))) 1 = (rotAngle2D t torusBaseE0) 1
      rw [rotAngle2D_torusBaseE0]; simp only [chordS1, Matrix.cons_val_one, hsqrt]
      have h2 := Real.sin_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h2
      rw [h2]
  unfold torusChordMap sub24Prot_torAngleChart swP1Wire03AngleToChord
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1 (a 0) ha0, h1 (a 1) ha1]

theorem swP1Wire03_angleToChord_chordToAngle {q : Euc 2} (hq0 : |q 0| ≤ 2) (hq1 : |q 1| ≤ 2) :
    swP1Wire03AngleToChord (sub24Prot_chordToAngle q) = q := by
  ext i; fin_cases i
  · change 2 * Real.sin (2 * Real.arcsin (q 0 / 2) / 2) = q 0
    rw [show 2 * Real.arcsin (q 0 / 2) / 2 = Real.arcsin (q 0 / 2) by ring,
      Real.sin_arcsin (by linarith [(abs_le.mp hq0).1]) (by linarith [(abs_le.mp hq0).2])]; ring
  · change 2 * Real.sin (2 * Real.arcsin (q 1 / 2) / 2) = q 1
    rw [show 2 * Real.arcsin (q 1 / 2) / 2 = Real.arcsin (q 1 / 2) by ring,
      Real.sin_arcsin (by linarith [(abs_le.mp hq1).1]) (by linarith [(abs_le.mp hq1).2])]; ring

theorem swP1Wire03_pureRadial_euc4 (a₀ : Euc 2) (L : Euc 2 →L[ℝ] Euc 2)
    (hL : Function.Bijective L) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a₀ + L q.1.2.1, R₁ • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = euc2ProdToEuc4 (a₀ + L q.1.2.1, R₂ • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        (euc4ToEuc2Prod (A.F z)).1 = a₀ + L (euc4ToEuc2Prod z).2 ∧
        ‖(euc4ToEuc2Prod (A.F z)).1 - a₀‖ ≤ ‖L‖ ∧
        R₁ ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R₂ ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → R₁ < ‖(euc4ToEuc2Prod (A.F z)).2‖) ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R₂)) := by
  let eL : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  let δ_u : ℝ := min (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  let U : Set Euc4 := {z | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
    ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSub : cdx25B_annulus ⊆ U := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R₁ + (R₂ - R₁) * (2 * (s - 1))
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    euc2ProdToEuc4 (a₀ + L (euc4ToEuc2Prod z).2, (rFn ‖u‖ * ‖u‖⁻¹) • u)
  let sInv : ℝ → ℝ := fun ρ => 1 + (ρ - R₁) / (2 * (R₂ - R₁))
  let G : Euc4 → Euc4 := fun w =>
    let v := (euc4ToEuc2Prod w).2
    euc2ProdToEuc4 ((sInv ‖v‖ * ‖v‖⁻¹) • v, eL.symm ((euc4ToEuc2Prod w).1 - a₀))
  have hr_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have h1 : δ_u ≤ R₁ / (4 * (R₂ - R₁)) := min_le_right _ _
    have h2 : δ_u * (4 * (R₂ - R₁)) ≤ R₁ := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R₂ - R₁))).mp h1
    dsimp only [rFn]; nlinarith [hz.1]
  have hLeft : ∀ z ∈ U, G (F z) = z := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, min_le_left (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))]
    have hrp := hr_pos z hz
    have hvn : ‖(rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
        rFn ‖(euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    have hsinv : sInv (rFn ‖(euc4ToEuc2Prod z).1‖) = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [sInv, rFn]; have hne : (2 : ℝ) * (R₂ - R₁) ≠ 0 := by linarith
      field_simp [hne]; ring
    dsimp only [G, F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hvn, hsinv, add_sub_cancel_left]
    rw [show eL.symm (L (euc4ToEuc2Prod z).2) = (euc4ToEuc2Prod z).2 from eL.symm_apply_apply _,
      smul_smul, show ‖(euc4ToEuc2Prod z).1‖ * (rFn ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
        (rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 by field_simp [hu0.ne', hrp.ne'],
      one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1, min_le_left (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))])
    have hun : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z := (contDiffAt_norm (𝕜 := ℝ) hu0).comp z euc4FstCLM.contDiff.contDiffAt
    have hr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => rFn ‖euc4FstCLM w‖) z :=
      ((contDiff_const (n := ∞)).add ((contDiff_const (n := ∞)).mul ((contDiff_const (n := ∞)).mul
        ((contDiff_id (n := ∞)).sub (contDiff_const (n := ∞)))))).contDiffAt.comp z hun
    have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => a₀ + L (euc4SndCLM w)) z :=
      contDiffAt_const.add (L.contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => (rFn ‖euc4FstCLM w‖ * ‖euc4FstCLM w‖⁻¹) • euc4FstCLM w) z :=
      (hr_cd.mul (hun.inv (norm_ne_zero_iff.mpr hu0))).smul euc4FstCLM.contDiff.contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, min_le_left (1 / 4 : ℝ) (R₁ / (4 * (R₂ - R₁)))]
    have hrp := hr_pos z hz
    have hFz2 : (euc4ToEuc2Prod (F z)).2 ≠ 0 := norm_ne_zero_iff.mp (by
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]; exact hrp.ne')
    have hG_at : DifferentiableAt ℝ G (F z) := by
      have hvn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) (F z) :=
        (contDiffAt_norm (𝕜 := ℝ) hFz2).comp (F z) euc4SndCLM.contDiff.contDiffAt
      have hs_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => sInv ‖euc4SndCLM w‖) (F z) :=
        ((contDiff_const (n := ∞)).add (((contDiff_id (n := ∞)).sub (contDiff_const (n := ∞))).div_const _)).contDiffAt.comp (F z) hvn
      have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (sInv ‖euc4SndCLM w‖ * ‖euc4SndCLM w‖⁻¹) • euc4SndCLM w) (F z) :=
        (hs_cd.mul (hvn.inv (norm_ne_zero_iff.mpr hFz2))).smul euc4SndCLM.contDiff.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => eL.symm (euc4FstCLM w - a₀)) (F z) :=
        eL.symm.toContinuousLinearMap.contDiff.contDiffAt.comp (F z) (euc4FstCLM.contDiff.contDiffAt.sub contDiffAt_const)
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z) (h1.prodMk h2)).differentiableAt (by simp)
    have hF_at : DifferentiableAt ℝ F z := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hev : G ∘ F =ᶠ[𝓝 z] id := Filter.eventually_of_mem (hU_open.mem_nhds hz) hLeft
    have hcomp : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hG_at hF_at, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A : Cdx25B2RegularAnnulus Euc4 := {
    U := U, F := F, hU := hU_open, hSub := hSub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz,
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by rw [← hLeft z₁ (hSub hz₁), ← hLeft z₂ (hSub hz₂), hEq]
  }
  refine ⟨A, ?_, ?_, fun z hz => ?_⟩
  · intro q; have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; norm_num
  · intro q; have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [h32, smul_smul,
      show (R₁ + (R₂ - R₁) * (2 * (3 / 2 - 1))) * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R₂ by ring]
  · have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hrp := hr_pos z (hSub hz)
    have hvn : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    refine ⟨by change (euc4ToEuc2Prod (F z)).1 = _; dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4], ?_,
      by rw [hvn]; dsimp only [rFn]; nlinarith only [hz.1, hR₁₂],
      by rw [hvn]; dsimp only [rFn]; nlinarith only [hz.2.1, hR₁₂],
      fun hgt => by rw [hvn]; dsimp only [rFn]; nlinarith only [hgt, hR₁₂],
      fun hzo => by rw [hvn]; dsimp only [rFn]; nlinarith only [hzo.2.1, hR₁₂]⟩
    change ‖(euc4ToEuc2Prod (F z)).1 - a₀‖ ≤ ‖L‖
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg L) hz.2.2)

theorem swP1Wire03_join_euc_vertical
    (A B : Cdx25B2RegularAnnulus Euc4) {R_lo R_mid R_hi : ℝ} {W : Set (Euc 2)}
    (hW_open : IsOpen W)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = B.F (handleToEuc4 q.1))
    (hA_bd : ∀ z ∈ cdx25B_annulus, R_lo ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
      ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_mid ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_mid))
    (hB_bd : ∀ z ∈ cdx25B_annulus, R_mid ≤ ‖(euc4ToEuc2Prod (B.F z)).2‖ ∧
      ‖(euc4ToEuc2Prod (B.F z)).2‖ ≤ R_hi ∧
      (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (B.F z)).2‖ < R_hi))
    (hSeam_W : ∀ q : attachingRegion, (euc4ToEuc2Prod (B.F (handleToEuc4 q.1))).1 ∈ W)
    (hRlo : R_lo < R_mid) (hRhi : R_mid < R_hi) :
    ∃ C : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        B.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      (C.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∪
        {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ W ∧ R_lo < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_hi} ∪
        B.F '' cdx25B_annulus) ∧
      (C.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_annulus ∪
        {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ W ∧ R_lo < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_hi} ∪
        B.F '' cdx25B_openAnnulus) ∧
      (∀ z ∈ cdx25B_annulus, R_lo ≤ ‖(euc4ToEuc2Prod (C.F z)).2‖ ∧
        ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ R_hi ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (C.F z)).2‖ < R_hi)) := by
  let V : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ W ∧ R_lo < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_hi}
  have hV_open : IsOpen V :=
    (hW_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hDisj : Disjoint (A.F '' cdx25B_openAnnulus) (B.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hA_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2 hz₁
    have h2 := (hB_bd z₂ hz₂).1; rw [← hEq] at h1; linarith
  have hRoom : ∀ q : attachingRegion, B.F (handleToEuc4 q.1) ∈ V := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hm32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    have hB := hB_bd _ hm; have hA := hA_bd _ hm32; rw [hSeam q] at hA
    exact ⟨hSeam_W q, hRlo.trans_le hB.1, hA.2.1.trans_lt hRhi⟩
  obtain ⟨C, hIn, hOut, hSub, hSubO⟩ := cdx25B2_join_annuli A B hV_open hSeam hDisj hRoom
  refine ⟨C, hIn, hOut, hSub, hSubO, fun z hz => ?_⟩
  refine ⟨?_, ?_, fun hzo => ?_⟩
  · rcases hSub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hA_bd z₁ hz₁).1
    · exact hV.2.1.le
    · rw [← hEq]; exact hRlo.le.trans (hB_bd z₂ hz₂).1
  · rcases hSub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hA_bd z₁ hz₁).2.1.trans hRhi.le
    · exact hV.2.2.le
    · rw [← hEq]; exact (hB_bd z₂ hz₂).2.1
  · rcases hSubO ⟨z, hzo, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hA_bd z₁ hz₁).2.1.trans_lt hRhi
    · exact hV.2.2
    · rw [← hEq]; exact (hB_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩).2.2 hz₂

end Helpers

/-! ## Section 2: Strict-Subset Exterior Room & Stage-1 Seam-Crossing Room -/

section SeamCrossRoom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- **Strict-Retained-Subset Exterior Room (`swP1Wire03_strict_exterior_room`)**:
Given any compact strict retained subset `A ⊆ {u | ‖u‖ < 1 ∧ ∀ j, δ_j < ‖u - u_j‖}` and any closed
obstacle `Z` disjoint from the local shadow `Φ_B '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))` (NOT requiring
disjointness from the outer collar!), constructs an injective open neighborhood `V` of the retained base
and `0 < ε ≤ b` so `A × (1, 1 + ε]` lies in `V` and avoids `Z ∪ ⋃ l, S1.T l`. -/
theorem swP1Wire03_strict_exterior_room
    (k : Qv.Q.S.κ) {A : Set (Euc 2)} (hA : IsCompact A)
    (hStrict : ∀ u ∈ A, ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖)
    {Z : Set M} (hZ : IsClosed Z)
    (hClearA : Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 '' (A ×ˢ ClosedD2))) Z)
    {b : ℝ} (hb : 0 < b) :
    let F := (S1.B.base k).F (S1.ρ k)
    ∃ (ε : ℝ) (V : Set Euc4), 0 < ε ∧ ε ≤ b ∧ IsOpen V ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V ∧
      (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F V ∧
      ∀ u ∈ A, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε →
        euc2ProdToEuc4 (u, v) ∈ V ∧
        F (euc2ProdToEuc4 (u, v)) ∉ Z ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
  intro F
  let K_ret : Set Euc4 := handleToEuc4 ''
    {p : StandardHandle | ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖(p.1 : Euc 2) - (S1.C k).u j‖}
  let D : Set Euc4 := euc2ProdToEuc4 '' (A ×ˢ ClosedD2)
  obtain ⟨hAc, hEq, hRet⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  have hDc : IsCompact D := (hA.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_cpt : IsCompact K_ret := by
    dsimp only [K_ret]; rw [← hEq]
    exact (hAc.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hDR : D ⊆ K_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(⟨u, mem_closedBall_zero_iff.mpr (hStrict u hu).1.le⟩, ⟨v, hv⟩),
      fun j => ((hStrict u hu).2 j).le, rfl⟩
  obtain ⟨hUF, hcd, hbij, hsub, hinj, _⟩ := (S1.B.base k).chartOK (S1.ρ k)
  obtain ⟨R, hR, hRU, hRI⟩ := r2b_injOn_open_nhds_of_compact hUF hKret_cpt hsub hcd hbij hinj
  let V : Set Euc4 := Metric.thickening R K_ret
  let T : Set M := (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
    ⋃ j : Fin (S1.C k).g, (S1.t k).torusMap j '' modelPuncturedTorus4D
  have hT_cl : IsClosed T :=
    (((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed).union
    (isClosed_iUnion_of_finite fun j =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t k).htor_cd j).continuousOn.mono ((S1.t k).htor_dom j))).isClosed)
  have hDZ : Disjoint (F '' D) (Z ∪ T) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hm
    have hret : F w ∈ S1.B.swarmRetainedBase S1.ρ k := by
      change (S1.B.base k).F (S1.ρ k) w ∈ S1.B.swarmRetainedBase S1.ρ k
      rw [← hRet]
      exact ⟨w, by have h := hDR hw; dsimp only [K_ret] at h; rwa [← hEq] at h, rfl⟩
    rcases hm with hz | hfor | htor
    · exact Set.disjoint_left.mp hClearA ⟨w, hw, rfl⟩ hz
    · rcases mem_iUnion.mp hfor with ⟨⟨l, hlk⟩, hl⟩
      have hS1k : F w ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inl hret
      exact Set.disjoint_left.mp (S1.stage1_pw hlk.symm) hS1k hl
    · rcases mem_iUnion.mp htor with ⟨j, hj⟩
      rcases hw with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hseam : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
          {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j}) := by
        rw [← (S1.t k).hbase_inter_torus j]; exact ⟨hret, hj⟩
      rcases hseam with ⟨_, ⟨p', hp', rfl⟩, hEqp⟩
      have hp_ret : handleToEuc4 p' ∈ K_ret := ⟨p', fun i => by
        by_cases hij : i = j
        · subst hij; exact hp'.ge
        · have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) p'.1.1 ((S1.C k).u j)
          rw [norm_sub_rev ((S1.C k).u i) p'.1.1, hp'] at htri; linarith [(S1.C k).size_gap (S1.δ k) hij], rfl⟩
      have hzeq := hinj hp_ret (hDR ⟨(u, v), ⟨hu, hv⟩, rfl⟩) hEqp
      have hfst : p'.1.1 = u := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hzeq
      have hgt := (hStrict u hu).2 j; rw [← hfst, hp'] at hgt; linarith
  have hVcd := hcd.mono hRU
  have hRoom : IsOpen (V ∩ F ⁻¹' (Z ∪ T)ᶜ) :=
    hVcd.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening (hZ.union hT_cl).isOpen_compl
  obtain ⟨ρ, hρ, hρsub⟩ := hDc.exists_thickening_subset_open hRoom fun p hp =>
    ⟨Metric.self_subset_thickening hR K_ret (hDR hp), fun h => Set.disjoint_left.mp hDZ ⟨p, hp, rfl⟩ h⟩
  let ε : ℝ := min (ρ / 2) b
  refine ⟨ε, V, lt_min (half_pos hρ) hb, min_le_right _ _, Metric.isOpen_thickening,
    hVcd, fun z hz => hbij _ (hRU hz), hRI, fun u hu v hv1 hvle => ?_⟩
  have hvpos : 0 < ‖v‖ := by linarith
  let v₀ : Euc 2 := ‖v‖⁻¹ • v
  have hv₀1 : ‖v₀‖ = 1 := by
    dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hvd : ‖v - v₀‖ ≤ ε := by
    dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
      sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
  have hm : euc2ProdToEuc4 (u, v) ∈ Metric.thickening ρ D := by
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
      ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4],
      show ‖euc2ProdToEuc4 (0, v - v₀)‖ = ‖v - v₀‖ by
        have hs := swP1Wire03_norm_sq_euc2Prod 0 (v - v₀)
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hs
        nlinarith only [hs, norm_nonneg (v - v₀), norm_nonneg (euc2ProdToEuc4 (0, v - v₀))]]
    exact hvd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ))
  obtain ⟨hVm, hnotZT⟩ := hρsub hm
  refine ⟨hVm, ?_⟩
  rintro (hZm | hS1m)
  · exact hnotZT (Or.inl hZm)
  · rcases mem_iUnion.mp hS1m with ⟨l, hl⟩
    by_cases hlk : l = k
    · subst l; rw [S1.stage1_thickening_eq] at hl
      rcases hl with hbase | htor
      · change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ k at hbase
        rw [← hRet] at hbase; rcases hbase with ⟨z', hz', hEqz⟩
        have hz'K : z' ∈ K_ret := by dsimp only [K_ret]; rwa [← hEq]
        have hzeq := hRI (Metric.self_subset_thickening hR K_ret hz'K) hVm hEqz
        rcases hz' with ⟨⟨u', v'⟩, ⟨_, hv'⟩, rfl⟩
        have hsnd : v' = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hzeq
        rw [hsnd] at hv'; linarith [mem_closedBall_zero_iff.mp hv']
      · exact hnotZT (Or.inr (Or.inr htor))
    · exact hnotZT (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))

/-- **Stage-1 Puncture-Seam Crossing Exterior Room (`swP1Wire03_seamCross_and_extRoom`)**:
Constructs fixed torus-side `u_in` and retained-side `u_out` straddling `∂B((S1.C k).u j, (S1.δ k).1 j)`
strictly inside `{‖u‖ < 1 / 2}`, with open injective `V_B_own` for `(S1.B.base k).F (S1.ρ k)`, open
injective `r_tor`-thickening of `modelPuncturedTorus4D` for `(S1.t k).torusMap j`, and exterior clearance
for `B_cross × (1, 1 + ε_cross]` against all Stage-1 thickenings, `stage3WhitneyObstacle`, `v0AllCapBdy Qv`,
`v6StepDKbB Qv`, `M_A1/M_B1` cores, and any closed `Z_ext` disjoint from `K_retHalf` and `(S1.t k).torusMap j`. -/
theorem swP1Wire03_seamCross_and_extRoom
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retHalf : Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))) Z_ext)
    (hZext_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_ext) :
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
  obtain ⟨b_q, hCollar⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hpar
  have hδ0 : ∀ i : Fin (S1.C k).g, 0 < (S1.δ k).1 i := (S1.C k).size_pos (S1.δ k)
  have hδj0 : 0 < (S1.δ k).1 j := hδ0 j
  have hOK := (S1.B.base k).chartOK (S1.ρ k)
  obtain ⟨hAret_cpt, hRet_eq, hRet_img⟩ := r2b_stage1_Aret_helpers Qv hLift S1 k
  let K_ret : Set Euc4 := handleToEuc4 ''
    {p : StandardHandle | ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(p.1 : Euc 2) - (S1.C k).u m‖}
  have hKret_cpt : IsCompact K_ret := by
    dsimp only [K_ret]; rw [← hRet_eq]
    exact (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r₀_raw, hr₀raw0, hr₀raw_sub, hr₀raw_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hOK.2.2.2.1 hOK.2.1 hOK.2.2.1 hOK.2.2.2.2.1
  have hO_N : IsOpen (Metric.thickening r₀_raw K_ret ∩ Φ_B ⁻¹' interior (S1.B.N k)) :=
    (hOK.2.1.mono hr₀raw_sub).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening isOpen_interior
  obtain ⟨r_N, hrN0, hrN_sub⟩ := hKret_cpt.exists_thickening_subset_open hO_N fun z hz =>
    ⟨Metric.self_subset_thickening hr₀raw0 K_ret hz,
      S1.B.base_sub k (S1.ρ k) ⟨z, hz, rfl⟩⟩
  let r₀ : ℝ := min r_N r₀_raw
  have hr₀0 : 0 < r₀ := lt_min hrN0 hr₀raw0
  let V_B_own : Set Euc4 := Metric.thickening r₀ K_ret
  have hVB_sub : V_B_own ⊆ (S1.B.base k).UF (S1.ρ k) := (Metric.thickening_mono (min_le_right _ _) _).trans hr₀raw_sub
  have hVB_inj : Set.InjOn Φ_B V_B_own := hr₀raw_inj.mono (Metric.thickening_mono (min_le_right _ _) _)
  have hVB_N : ∀ w ∈ V_B_own, Φ_B w ∈ interior (S1.B.N k) :=
    fun w hw => (hrN_sub (Metric.thickening_mono (min_le_left _ _) _ hw)).2
  -- Injective thickening of `modelPuncturedTorus4D` for `(S1.t k).torusMap j`:
  obtain ⟨r_tor, hrtor0, _, hrtor_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) SwarmV5.swarm_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  -- Pull `thickening r_tor modelPuncturedTorus4D` back through `torusChordMap` around `{‖q‖ = 1/4, ‖v‖ ≤ 1}`:
  let K_sq : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) (1 / 4) ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKsq_cpt : IsCompact K_sq :=
    ((isCompact_sphere (0 : Euc 2) (1 / 4)).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let U_ch : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2}
  have hUch_open : IsOpen U_ch := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hOpen_chord : IsOpen (U_ch ∩ torusChordMap ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D) :=
    contDiffOn_torusChordMap.continuousOn.isOpen_inter_preimage hUch_open Metric.isOpen_thickening
  have hKsq_sub : K_sq ⊆ U_ch ∩ torusChordMap ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    have hqn : ‖q‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    have hvn : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    refine ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).1‖ < 2; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
      show torusChordMap (euc2ProdToEuc4 (q, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D from
        Metric.self_subset_thickening hrtor0 modelPuncturedTorus4D
          (torusChordMap_mem_modelPuncturedTorus4D
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hqn.ge)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
            (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvn))⟩
  obtain ⟨r_q, hrq0, hrq_sub⟩ := hKsq_cpt.exists_thickening_subset_open hOpen_chord hKsq_sub
  -- Choose `η_s > 0` small enough for `u_out`, `V_B_own`, and `r_q`:
  have hGap_ex : ∃ g_m : ℝ, 0 < g_m ∧ ∀ i : Fin (S1.C k).g, i ≠ j →
      (S1.δ k).1 i + (S1.δ k).1 j + g_m ≤ ‖(S1.C k).u i - (S1.C k).u j‖ := by
    by_cases hne : ({i : Fin (S1.C k).g | i ≠ j}).Nonempty
    · let S_ne : Finset (Fin (S1.C k).g) := Finset.univ.filter (· ≠ j)
      have hSne : S_ne.Nonempty := by rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let g_m := S_ne.inf' hSne fun i => ‖(S1.C k).u i - (S1.C k).u j‖ - ((S1.δ k).1 i + (S1.δ k).1 j)
      refine ⟨g_m, ?_, fun i hi => ?_⟩
      · rw [Finset.lt_inf'_iff]; intro i hi
        have hij : i ≠ j := by simpa [S_ne] using hi
        linarith [(S1.C k).size_gap (S1.δ k) hij]
      · have hle : g_m ≤ ‖(S1.C k).u i - (S1.C k).u j‖ - ((S1.δ k).1 i + (S1.δ k).1 j) :=
          Finset.inf'_le (s := S_ne)
            (f := fun m => ‖(S1.C k).u m - (S1.C k).u j‖ - ((S1.δ k).1 m + (S1.δ k).1 j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        linarith
    · refine ⟨1, zero_lt_one, fun i hi => False.elim (hne ⟨i, hi⟩)⟩
  obtain ⟨g_m, hgm0, hgm_le⟩ := hGap_ex
  have hhalf_j : ‖(S1.C k).u j‖ + (S1.δ k).1 j < 1 / 2 := (S1.C k).size_half (S1.δ k) j
  let η_s : ℝ := min (1 / 2048 : ℝ) (min (min (r₀ / (32 * (S1.δ k).1 j)) (r_q / 4))
    (min (g_m / (8 * (S1.δ k).1 j)) ((1 / 2 - (‖(S1.C k).u j‖ + (S1.δ k).1 j)) / (4 * (S1.δ k).1 j))))
  have hηs0 : 0 < η_s := lt_min (by norm_num) (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (div_pos (by linarith) (by positivity))))
  have hηs_2048 : η_s ≤ 1 / 2048 := min_le_left _ _
  have hηs_r0 : 2 * η_s * (S1.δ k).1 j ≤ r₀ / 16 := by
    have h1 : η_s ≤ r₀ / (32 * (S1.δ k).1 j) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : η_s * (32 * (S1.δ k).1 j) ≤ r₀ := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * (S1.δ k).1 j)).mp h1
    linarith
  have hηs_rq : η_s ≤ r_q / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηs_gm : 2 * η_s * (S1.δ k).1 j ≤ g_m / 4 := by
    have h1 : η_s ≤ g_m / (8 * (S1.δ k).1 j) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η_s * (8 * (S1.δ k).1 j) ≤ g_m := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (S1.δ k).1 j)).mp h1
    linarith
  have hηs_half : 2 * η_s * (S1.δ k).1 j < 1 / 2 - (‖(S1.C k).u j‖ + (S1.δ k).1 j) := by
    have h1 : η_s ≤ (1 / 2 - (‖(S1.C k).u j‖ + (S1.δ k).1 j)) / (4 * (S1.δ k).1 j) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : η_s * (4 * (S1.δ k).1 j) ≤ 1 / 2 - (‖(S1.C k).u j‖ + (S1.δ k).1 j) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (S1.δ k).1 j)).mp h1
    linarith
  have huseam_ret : u_seam ∈ {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} := by
    have hdist : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one]
    refine ⟨by
      have htri := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • torusBaseE0)
      rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one] at htri; linarith, fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj; exact hdist.ge
    · have hgap := (S1.C k).size_gap (S1.δ k) hmj
      have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u m) u_seam ((S1.C k).u j)
      rw [norm_sub_rev ((S1.C k).u m) u_seam, hdist] at htri; linarith
  have huout_ok :
      let u_out := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
      ‖u_out‖ < 1 / 2 ∧ ∀ i : Fin (S1.C k).g, (S1.δ k).1 i < ‖u_out - (S1.C k).u i‖ := by
    dsimp only
    have hdj : ‖((S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0) - (S1.C k).u j‖ = (1 + η_s) * (S1.δ k).1 j := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one]
    refine ⟨?_, fun i => ?_⟩
    · have htri := norm_add_le ((S1.C k).u j) (((1 + η_s) * (S1.δ k).1 j) • torusBaseE0)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one] at htri; nlinarith
    · by_cases hij : i = j
      · subst hij; rw [hdj]; nlinarith
      · have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i)
          ((S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0) ((S1.C k).u j)
        rw [norm_sub_rev ((S1.C k).u i) ((S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0), hdj] at htri
        have hgap := hgm_le i hij; nlinarith
  -- Closed obstacle set disjoint from `Φ_B '' (B_cross × ClosedD2)`:
  let Z_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (S1.T m.1).stage.toThickened.thickening
  let Z_othTor : Set M := ⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D
  let Z_M1 : Set M := ⋃ m : Qv.Q.S.κ,
    Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core
  let Z_closed : Set M := Z_for ∪ Z_othTor ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ v0AllCapBdy Qv ∪ Z_M1 ∪ Z_ext
  have hZfor_cl : IsClosed Z_for :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hZoth_cl : IsClosed Z_othTor := isClosed_iUnion_of_finite fun i =>
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t k).htor_cd i.1).continuousOn.mono ((S1.t k).htor_dom i.1))).isClosed
  have hZM1_cl : IsClosed Z_M1 := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    dsimp only [Z_M1]; rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZcl : IsClosed Z_closed :=
    ((((hZfor_cl.union hZoth_cl).union Qv.Q.S.isClosed_obstacleW).union
      (v0AllCapBdy_isClosed Qv)).union hZM1_cl).union hZext_cl
  let B_cross : Set (Euc 2) := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
  have hBc_props : ∀ u ∈ B_cross, ‖u‖ < 1 / 2 ∧
      (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧
      ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j ∧
      ∀ i : Fin (S1.C k).g, i ≠ j → (S1.δ k).1 i < ‖u - (S1.C k).u i‖ := fun u hu => by
    have hd : ‖u - u_seam‖ ≤ 2 * η_s * (S1.δ k).1 j := by simpa [B_cross, Metric.mem_closedBall, dist_eq_norm] using hu
    have hus : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one]
    have ht1 := norm_sub_le_norm_sub_add_norm_sub u u_seam ((S1.C k).u j)
    have ht2 := norm_sub_le_norm_sub_add_norm_sub u_seam u ((S1.C k).u j)
    rw [norm_sub_rev u_seam u] at ht2; rw [hus] at ht1 ht2
    refine ⟨?_, by nlinarith, by nlinarith, fun i hij => ?_⟩
    · have ht0 := norm_add_le (u - u_seam) u_seam; rw [sub_add_cancel] at ht0
      have ht3 := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • torusBaseE0)
      rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one] at ht3; linarith
    · have hti := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) u ((S1.C k).u j)
      rw [norm_sub_rev ((S1.C k).u i) u] at hti
      have hgap := hgm_le i hij; nlinarith
  have hBc_VB : ∀ u ∈ B_cross, ∀ v : Euc 2, ‖v‖ ≤ 1 + min (r₀ / 4) (1 / 16) →
      euc2ProdToEuc4 (u, v) ∈ V_B_own := fun u hu v hv => by
    have hd : ‖u - u_seam‖ ≤ 2 * η_s * (S1.δ k).1 j := by simpa [B_cross, Metric.mem_closedBall, dist_eq_norm] using hu
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_le : ‖v₀‖ ≤ 1 := by
      dsimp only [v₀]; split_ifs with h
      · exact h
      · push Not at h
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
    have hvd : ‖v - v₀‖ ≤ min (r₀ / 4) (1 / 16) := by
      dsimp only [v₀]; split_ifs with h
      · rw [sub_self, norm_zero]; exact le_min (by positivity) (by norm_num)
      · push Not at h
        rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_seam, v₀),
      by dsimp only [K_ret]; rw [← hRet_eq]; exact ⟨(u_seam, v₀), ⟨huseam_ret, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v₀)‖ ^ 2 = ‖u - u_seam‖ ^ 2 + ‖v - v₀‖ ^ 2 := by
      rw [show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v₀) = euc2ProdToEuc4 (u - u_seam, v - v₀) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4], swP1Wire03_norm_sq_euc2Prod]
    have hvd' : ‖v - v₀‖ ≤ r₀ / 4 := hvd.trans (min_le_left _ _)
    nlinarith only [hsq, hd, hηs_r0, hvd', hr₀0, norm_nonneg (u - u_seam), norm_nonneg (v - v₀),
      norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v₀))]
  have hRet_capBdy : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (v0AllCapBdy Qv) :=
    (hClear.1.1.2.2.2.2.1 k).mono_right ((cdx24P2_allCapBdy_sub_outCaps oc).trans hCar)
  have hNeck_capBdy : Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (v0AllCapBdy Qv) :=
    (cdx24P2_strictNeck_disj_extra S1 hClear.1.2.2.1 k j hpar).mono_right
      ((cdx24P2_allCapBdy_sub_outCaps oc).trans hCar)
  have hBc_clear : ∀ u ∈ B_cross, ∀ v : Euc 2, ‖v‖ ≤ 1 → Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_closed := by
    intro u hu v hv hmem
    obtain ⟨huHalf, hlo128, hhi128, hoth⟩ := hBc_props u hu
    have hu1 : ‖u‖ ≤ 1 := huHalf.le.trans (by norm_num)
    have hS1_common : ∀ x ∈ (S1.T k).stage.toThickened.thickening,
        x ∉ Z_for ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_M1 := fun x hx hbad => by
      rcases hbad with (hf | hW) | hM1
      · rcases mem_iUnion.mp hf with ⟨⟨m, hmk⟩, hm⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hmk.symm) hx hm
      · exact Set.disjoint_left.mp (S1.T k).stage.toThickened.disjoint_K hx hW
      · rcases mem_iUnion.mp hM1 with ⟨m, hm⟩
        rw [S1.stage1_thickening_eq] at hx
        rcases hx with hbase | htor
        · exact Set.disjoint_left.mp (sep.hM1_clear_retBase m k) hbase hm
        · rcases mem_iUnion.mp htor with ⟨i, hi⟩
          exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m k i) hi (hm.imp_right Or.inr)
    by_cases huj : (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖
    · have hu_all : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖ := fun m => by
        by_cases hmj : m = j
        · subst hmj; exact huj
        · exact (hoth m hmj).le
      have hret : Φ_B (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ k := by
        change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∈ S1.B.swarmRetainedBase S1.ρ k
        rw [← hRet_img]
        exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨hu1, hu_all⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
      have hS1 : Φ_B (euc2ProdToEuc4 (u, v)) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inl hret
      rcases hmem with (((((hf | ho) | hW) | hBdy) | hM1) | hZ)
      · exact hS1_common _ hS1 (Or.inl (Or.inl hf))
      · rcases mem_iUnion.mp ho with ⟨⟨i, hij⟩, hi⟩
        have hseam : Φ_B (euc2ProdToEuc4 (u, v)) ∈ Φ_B '' (handleToEuc4 ''
            {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C k).u i‖ = (S1.δ k).1 i}) := by
          rw [← (S1.t k).hbase_inter_torus i]; exact ⟨hret, hi⟩
        rcases hseam with ⟨_, ⟨p', hp', rfl⟩, hEq⟩
        have hz_ret : euc2ProdToEuc4 (u, v) ∈ K_ret := by
          dsimp only [K_ret]; rw [← hRet_eq]
          exact ⟨(u, v), ⟨⟨hu1, hu_all⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
        have hp_ret : handleToEuc4 p' ∈ K_ret := ⟨p', fun m => by
          by_cases hmi : m = i
          · subst hmi; exact hp'.ge
          · have htri := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u m) p'.1.1 ((S1.C k).u i)
            rw [norm_sub_rev ((S1.C k).u m) p'.1.1, hp'] at htri; linarith [(S1.C k).size_gap (S1.δ k) hmi], rfl⟩
        have hzeq := hVB_inj (Metric.self_subset_thickening hr₀0 K_ret hp_ret)
          (Metric.self_subset_thickening hr₀0 K_ret hz_ret) hEq
        have hfst : p'.1.1 = u := by
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hzeq
        have := hoth i hij; rw [← hfst, hp'] at this; linarith
      · exact hS1_common _ hS1 (Or.inl (Or.inr hW))
      · exact Set.disjoint_left.mp hRet_capBdy hret hBdy
      · exact hS1_common _ hS1 (Or.inr hM1)
      · exact Set.disjoint_left.mp hZext_retHalf
          ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huHalf, hu_all⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩ hZ
    · push Not at huj
      obtain ⟨hq_lo, hq_hi, hiff, hcol_eq⟩ := hCollar u v hlo128 hhi128 (by linarith)
      set q := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u
      have hq_gt : 1 / 4 < ‖q‖ := hiff.mp huj
      have hq_mod : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D :=
        torusChordMap_mem_modelPuncturedTorus4D
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_gt.le)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv)
      have htor : Φ_B (euc2ProdToEuc4 (u, v)) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
        ⟨_, hq_mod, hcol_eq.symm⟩
      have hS1 : Φ_B (euc2ProdToEuc4 (u, v)) ∈ (S1.T k).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, htor⟩)
      rcases hmem with (((((hf | ho) | hW) | hBdy) | hM1) | hZ)
      · exact hS1_common _ hS1 (Or.inl (Or.inl hf))
      · rcases mem_iUnion.mp ho with ⟨⟨i, hij⟩, hi⟩
        exact Set.disjoint_left.mp ((S1.t k).htor_pw hij.symm) htor hi
      · exact hS1_common _ hS1 (Or.inl (Or.inr hW))
      · have hcd_q := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        have hq_neck : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ cdx24Neck516Domain :=
          ⟨hq_mod, hcd_q.1, by rw [hcd_q.2, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩
        exact Set.disjoint_left.mp hNeck_capBdy ⟨_, hq_neck, hcol_eq.symm⟩ hBdy
      · exact hS1_common _ hS1 (Or.inr hM1)
      · exact Set.disjoint_left.mp hZext_tor htor hZ
  -- Thicken `B_cross × ClosedD2` inside `V_B_own ∩ Φ_B ⁻¹' Z_closedᶜ`:
  let K_c : Set Euc4 := euc2ProdToEuc4 '' (B_cross ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKc_cpt : IsCompact K_c :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hOpen_c : IsOpen (V_B_own ∩ Φ_B ⁻¹' Z_closedᶜ) :=
    (hOK.2.1.mono hVB_sub).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hZcl.isOpen_compl
  obtain ⟨r_Z, hrZ0, hrZ_sub⟩ := hKc_cpt.exists_thickening_subset_open hOpen_c (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨hBc_VB u hu v ((mem_closedBall_zero_iff.mp hv).trans (by linarith [lt_min (show (0 : ℝ) < r₀ / 4 by positivity) (by norm_num : (0 : ℝ) < 1 / 16)])),
      hBc_clear u hu v (mem_closedBall_zero_iff.mp hv)⟩)
  let ε_cross : ℝ := min (min (r_Z / 2) (r_q / 4)) (min (r₀ / 4) (1 / 16))
  have hεc0 : 0 < ε_cross := lt_min (lt_min (half_pos hrZ0) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hεc8 : ε_cross < 1 / 8 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨b_q, η_s, r_tor, ε_cross, V_B_own, hηs0, hηs_2048, hrtor0, hεc0, hεc8,
    Metric.isOpen_thickening, hOK.2.1.mono hVB_sub, fun w hw => hOK.2.2.1 w (hVB_sub hw),
    hVB_inj, hrtor_inj, huout_ok, fun u hu v hv => hBc_VB u hu v (by dsimp only [ε_cross] at hv; linarith [min_le_right (min (r_Z / 2) (r_q / 4)) (min (r₀ / 4) (1 / 16))]), ?_⟩
  intro u hu v hv1 hv2
  obtain ⟨_, hlo128, hhi128, hoth⟩ := hBc_props u hu
  have hVBm : euc2ProdToEuc4 (u, v) ∈ V_B_own := hBc_VB u hu v (by dsimp only [ε_cross] at hv2; linarith [min_le_right (min (r_Z / 2) (r_q / 4)) (min (r₀ / 4) (1 / 16))])
  have hvpos : 0 < ‖v‖ := by linarith
  let v₀ : Euc 2 := ‖v‖⁻¹ • v
  have hv₀1 : ‖v₀‖ = 1 := by
    dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hvd : ‖v - v₀‖ ≤ ε_cross := by
    dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
      sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
  have hnotZ : Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_closed := by
    have hm : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_Z K_c := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
        ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4],
        show ‖euc2ProdToEuc4 (0, v - v₀)‖ = ‖v - v₀‖ by
          have hs := swP1Wire03_norm_sq_euc2Prod 0 (v - v₀)
          rw [norm_zero, zero_pow two_ne_zero, zero_add] at hs
          nlinarith only [hs, norm_nonneg (v - v₀), norm_nonneg (euc2ProdToEuc4 (0, v - v₀))]]
      exact hvd.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrZ0))
    exact (hrZ_sub hm).2
  obtain ⟨hq_lo, hq_hi, _, hcol_eq⟩ := hCollar u v hlo128 hhi128 (by linarith)
  set q := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_dist14 : |‖q‖ - 1 / 4| ≤ η_s / 4 := by
    have hd : ‖u - u_seam‖ ≤ 2 * η_s * (S1.δ k).1 j := by simpa [B_cross, Metric.mem_closedBall, dist_eq_norm] using hu
    have hus : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one]
    have ht1 := norm_sub_le_norm_sub_add_norm_sub u u_seam ((S1.C k).u j)
    have ht2 := norm_sub_le_norm_sub_add_norm_sub u_seam u ((S1.C k).u j)
    rw [norm_sub_rev u_seam u] at ht2; rw [hus] at ht1 ht2
    have hnq : ‖sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u‖ =
        (3 - ‖u - (S1.C k).u j‖ / (S1.δ k).1 j) / 8 :=
      sub24Prot_collarQInv_norm b_q hδj0 (by nlinarith) (by nlinarith)
    have hdiv1 : 1 - 2 * η_s ≤ ‖u - (S1.C k).u j‖ / (S1.δ k).1 j := (le_div_iff₀ hδj0).mpr (by nlinarith)
    have hdiv2 : ‖u - (S1.C k).u j‖ / (S1.δ k).1 j ≤ 1 + 2 * η_s := (div_le_iff₀ hδj0).mpr (by nlinarith)
    rw [show ‖q‖ = (3 - ‖u - (S1.C k).u j‖ / (S1.δ k).1 j) / 8 from hnq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hchord_in : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := by
    let q₀ : Euc 2 := ((1 / 4 : ℝ) * ‖q‖⁻¹) • q
    have hq₀n : ‖q₀‖ = 1 / 4 := by
      dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
    have hqd : ‖q - q₀‖ ≤ η_s / 4 := by
      dsimp only [q₀]; rw [show q - ((1 / 4 : ℝ) * ‖q‖⁻¹) • q = (1 - (1 / 4 : ℝ) * ‖q‖⁻¹) • q by module,
        norm_smul, Real.norm_eq_abs,
        show |1 - (1 / 4 : ℝ) * ‖q‖⁻¹| * ‖q‖ = |‖q‖ - 1 / 4| by
          have h1 := (abs_mul (1 - (1 / 4 : ℝ) * ‖q‖⁻¹) ‖q‖).symm
          rw [abs_of_pos hq_pos] at h1
          rw [h1, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]]
      exact hq_dist14
    have hm : euc2ProdToEuc4 (q, v) ∈ Metric.thickening r_q K_sq := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q₀, v₀),
        ⟨(q₀, v₀), ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hq₀n, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (q₀, v₀)‖ ^ 2 = ‖q - q₀‖ ^ 2 + ‖v - v₀‖ ^ 2 := by
        rw [show euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (q₀, v₀) = euc2ProdToEuc4 (q - q₀, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4], swP1Wire03_norm_sq_euc2Prod]
      have hvd' : ‖v - v₀‖ ≤ r_q / 4 := hvd.trans ((min_le_left _ _).trans (min_le_right _ _))
      nlinarith only [hsq, hqd, hηs_rq, hvd', hrq0, norm_nonneg (q - q₀), norm_nonneg (v - v₀),
        norm_nonneg (euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (q₀, v₀))]
    exact (hrq_sub hm).2
  have hNotRet : Φ_B (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k := by
    change (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k
    rw [← hRet_img]; rintro ⟨z', hz', hEq⟩
    have hz'K : z' ∈ K_ret := by dsimp only [K_ret]; rwa [← hRet_eq]
    have hzeq := hVB_inj (Metric.self_subset_thickening hr₀0 K_ret hz'K) hVBm hEq
    rcases hz' with ⟨⟨u', v'⟩, ⟨_, hv'⟩, rfl⟩
    have hsnd : v' = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).2) hzeq
    rw [hsnd] at hv'; linarith [mem_closedBall_zero_iff.mp hv']
  have hNotTor : Φ_B (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    rintro ⟨w', hw', hEq⟩
    have hweq := hrtor_inj (Metric.self_subset_thickening hrtor0 modelPuncturedTorus4D hw') hchord_in (hEq.trans hcol_eq)
    rcases hw' with ⟨⟨⟨θ', φ'⟩, v'⟩, _, rfl⟩
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_hi.le).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_hi.le).trans (by norm_num)
    have hveq := swP1Wire03_torusThick_snd_eq (v₁ := v'.1) (v₂ := v)
      (mem_sphere_zero_iff_norm.mp θ'.2)
      (mem_sphere_zero_iff_norm.mp φ'.2) (norm_chordS1 hq0) (norm_chordS1 hq1)
      ((mem_closedBall_zero_iff.mp v'.2).trans_lt (by norm_num)) (by linarith)
      (by simpa [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hweq)
    rw [← hveq] at hv1; linarith [mem_closedBall_zero_iff.mp v'.2]
  refine ⟨hVBm, hVB_N _ hVBm, hlo128, hhi128, hoth, hcol_eq, hchord_in, ?_⟩
  rintro (((((hS1 | hW) | hBdy) | hKbB) | hM1) | hZ)
  · rcases mem_iUnion.mp hS1 with ⟨m, hm⟩
    by_cases hmk : m = k
    · subst hmk; rw [S1.stage1_thickening_eq] at hm
      rcases hm with hbase | htor
      · exact hNotRet hbase
      · rcases mem_iUnion.mp htor with ⟨i, hi⟩
        by_cases hij : i = j
        · subst hij; exact hNotTor hi
        · exact hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩))))))
    · exact hnotZ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hmk⟩, hm⟩))))))
  · exact hnotZ (Or.inl (Or.inl (Or.inl (Or.inr hW))))
  · exact hnotZ (Or.inl (Or.inl (Or.inr hBdy)))
  · exact hnotZ (Or.inl (Or.inl (Or.inr ((s24c_v0AllCapBdy_eq_union Qv).ge (Or.inr hKbB)))))
  · exact hnotZ (Or.inl (Or.inr hM1))
  · exact hnotZ (Or.inr hZ)

end SeamCrossRoom

#print axioms swP1Wire03_precomp_scale_refl
#print axioms swP1Wire03_torusThick_snd_eq
#print axioms swP1Wire03_angleToChord_eq
#print axioms swP1Wire03_angleToChord_chordToAngle
#print axioms swP1Wire03_pureRadial_euc4
#print axioms swP1Wire03_join_euc_vertical
#print axioms swP1Wire03_strict_exterior_room
#print axioms swP1Wire03_seamCross_and_extRoom

end Poincare4DModern.Core
