/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1a_BumpAndProfiles1D

/-!
# Path Alpha `V3B` Explicit 2-Shear Stretch & Inner 2-Wall Push Regularity (`SwFPatch_01B1b`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1b_StretchAndPush4D`)

Compact (`<25 KB`) 4D core primitives for `SwFPatch_01B1c_TwoWallFingerMap4D`:
1. **`swFPatchStretch4D`** & **`swFPatchStretch4D_diffeo`**: global `C^∞` 2-shear diffeomorphism
   (`T₂ ∘ T₁`, explicit inverse, zero ODEs) stretching `[-r₀, r₀] × [-1/4, 1/4]` linearly onto
   `[-3/2, 3/2] × [-2 s₀, 2 s₀]` while staying strictly inside `{r < 1 - δ}`.
2. **`swFPatchPushQ`** & **`swFPatchPushQ_contDiff`**: explicit `(h, g, ν)` 2-wall U-turn push.
3. **`swFPatchS1_on_Q2`**, **`swFPatchPushQ_eq_S1_bdy`**, and **`swFPatchPushQ_bijective_fderiv`**:
   exact collar matching and full 4D Jacobian bijectivity on `K_Q × ClosedD2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section StretchAndPush4D

/-- Axis-aligned pre-wall affine saucer `S_0(ξ, v)`. -/
def swFPatchS0 (δ a_w a_n σ₀ ε_v : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![1 - 4 * δ + ε_v * z 3, a_w * z 0, σ₀ * ε_v * z 2, a_n * z 1]

lemma swFPatchS0_contDiff (δ a_w a_n σ₀ ε_v : ℝ) : ContDiff ℝ ∞ (swFPatchS0 δ a_w a_n σ₀ ε_v) := by
  unfold swFPatchS0
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (hc 3))
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 2)
  · exact contDiff_const.mul (hc 1)

lemma swFPatchS0_bijective_fderiv {δ a_w a_n σ₀ ε_v : ℝ}
    (haw0 : a_w ≠ 0) (han0 : a_n ≠ 0) (hσ0 : σ₀ ≠ 0) (hε0 : ε_v ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swFPatchS0 δ a_w a_n σ₀ ε_v) z) := by
  let S0_inv : Euc4 → Euc4 := fun w =>
    WithLp.toLp 2 ![w 1 / a_w, w 3 / a_n, w 2 / (σ₀ * ε_v), (w 0 - (1 - 4 * δ)) / ε_v]
  have hinv_cd : ContDiff ℝ ∞ S0_inv := by
    have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hc 1).div_const a_w
    · exact (hc 3).div_const a_n
    · exact (hc 2).div_const (σ₀ * ε_v)
    · exact ((hc 0).sub contDiff_const).div_const ε_v
  have hleft : S0_inv ∘ swFPatchS0 δ a_w a_n σ₀ ε_v = id := by
    funext w; ext i; fin_cases i <;>
      simp [S0_inv, swFPatchS0, mul_div_cancel_left₀ _ haw0, mul_div_cancel_left₀ _ han0,
        mul_div_cancel_left₀ _ (mul_ne_zero hσ0 hε0), mul_div_cancel_left₀ _ hε0]
  have hcomp : (fderiv ℝ S0_inv (swFPatchS0 δ a_w a_n σ₀ ε_v z)).comp
      (fderiv ℝ (swFPatchS0 δ a_w a_n σ₀ ε_v) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swFPatchS0_contDiff δ a_w a_n σ₀ ε_v).differentiable (by simp) z), hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFPatchS0 δ a_w a_n σ₀ ε_v) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Global `C^∞` 4D 2-shear stretch `T₂ ∘ T₁`. -/
def swFPatchStretch4D (s₀ δ a_w a_n : ℝ) (z : Euc4) : Euc4 :=
  let r₁ := 1 - 2 * δ
  let r₀ := δ / (16 * s₀)
  let βw := swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (z 1)
  let βn := swFPatchBump1D (a_n / 4) (5 * a_n / 16) (z 3)
  let r' := z 0 + 2 * δ * βw * βn
  let ηr := swFPatchBump1D (δ / 2) δ (r' - r₁)
  let cw := 1 + (3 / (2 * a_w * r₀) - 1) * ηr
  let cn := 1 + (8 * s₀ / a_n - 1) * ηr
  WithLp.toLp 2 ![r', cw * z 1, z 2, cn * z 3]

/-- Explicit global inverse of `swFPatchStretch4D` (`det > 0`, zero ODEs!). -/
def swFPatchStretch4DInv (s₀ δ a_w a_n : ℝ) (w : Euc4) : Euc4 :=
  let r₁ := 1 - 2 * δ
  let r₀ := δ / (16 * s₀)
  let ηr := swFPatchBump1D (δ / 2) δ (w 0 - r₁)
  let cw := 1 + (3 / (2 * a_w * r₀) - 1) * ηr
  let cn := 1 + (8 * s₀ / a_n - 1) * ηr
  let z1 := w 1 / cw
  let z3 := w 3 / cn
  let βw := swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) z1
  let βn := swFPatchBump1D (a_n / 4) (5 * a_n / 16) z3
  WithLp.toLp 2 ![w 0 - 2 * δ * βw * βn, z1, w 2, z3]

lemma swFPatchStretch4D_diffeo {s₀ δ a_w a_n : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀) :
    ContDiff ℝ ∞ (swFPatchStretch4D s₀ δ a_w a_n) ∧
    (∀ z, Function.Bijective (fderiv ℝ (swFPatchStretch4D s₀ δ a_w a_n) z)) := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by
    dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hlamw : 1 < 3 / (2 * a_w * r₀) := by rw [one_lt_div (by positivity)]; nlinarith
  have hlamn : 1 < 8 * s₀ / a_n := by rw [one_lt_div han0]; linarith
  have hcw_pos (x : ℝ) : 0 < 1 + (3 / (2 * a_w * r₀) - 1) * swFPatchBump1D (δ / 2) δ x := by
    have hb := (swFPatchBump1D_bounds (δ / 2) δ x).1; nlinarith
  have hcn_pos (x : ℝ) : 0 < 1 + (8 * s₀ / a_n - 1) * swFPatchBump1D (δ / 2) δ x := by
    have hb := (swFPatchBump1D_bounds (δ / 2) δ x).1; nlinarith
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcd : ContDiff ℝ ∞ (swFPatchStretch4D s₀ δ a_w a_n) := by
    unfold swFPatchStretch4D
    have hβw := (swFPatchBump1D_contDiff (a_w * r₀) (5 * a_w * r₀ / 4)).comp (hc 1)
    have hβn := (swFPatchBump1D_contDiff (a_n / 4) (5 * a_n / 16)).comp (hc 3)
    have hr' := (hc 0).add ((contDiff_const (c := 2 * δ).mul hβw).mul hβn)
    have hη := (swFPatchBump1D_contDiff (δ / 2) δ).comp (hr'.sub (contDiff_const (c := 1 - 2 * δ)))
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hr'
    · exact (contDiff_const.add (contDiff_const.mul hη)).mul (hc 1)
    · exact hc 2
    · exact (contDiff_const.add (contDiff_const.mul hη)).mul (hc 3)
  have hinv_cd : ContDiff ℝ ∞ (swFPatchStretch4DInv s₀ δ a_w a_n) := by
    unfold swFPatchStretch4DInv
    have hη := (swFPatchBump1D_contDiff (δ / 2) δ).comp ((hc 0).sub (contDiff_const (c := 1 - 2 * δ)))
    have hcw_cd := contDiff_const (c := 1).add (contDiff_const (c := 3 / (2 * a_w * r₀) - 1).mul hη)
    have hcn_cd := contDiff_const (c := 1).add (contDiff_const (c := 8 * s₀ / a_n - 1).mul hη)
    have hz1 := (hc 1).div hcw_cd fun w => (hcw_pos _).ne'
    have hz3 := (hc 3).div hcn_cd fun w => (hcn_pos _).ne'
    have hβw := (swFPatchBump1D_contDiff (a_w * r₀) (5 * a_w * r₀ / 4)).comp hz1
    have hβn := (swFPatchBump1D_contDiff (a_n / 4) (5 * a_n / 16)).comp hz3
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hc 0).sub ((contDiff_const.mul hβw).mul hβn)
    · exact hz1
    · exact hc 2
    · exact hz3
  have hleft : swFPatchStretch4DInv s₀ δ a_w a_n ∘ swFPatchStretch4D s₀ δ a_w a_n = id := by
    funext z; ext i
    have hcw_ne := (hcw_pos (z 0 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (z 1) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (z 3) - (1 - 2 * δ))).ne'
    have hcn_ne := (hcn_pos (z 0 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (z 1) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (z 3) - (1 - 2 * δ))).ne'
    fin_cases i <;>
      simp [swFPatchStretch4D, swFPatchStretch4DInv, r₀, mul_div_cancel_left₀ _ hcw_ne,
        mul_div_cancel_left₀ _ hcn_ne]
  refine ⟨hcd, fun z => ?_⟩
  have hcomp : (fderiv ℝ (swFPatchStretch4DInv s₀ δ a_w a_n) (swFPatchStretch4D s₀ δ a_w a_n z)).comp
      (fderiv ℝ (swFPatchStretch4D s₀ δ a_w a_n) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _) (hcd.differentiable (by simp) z),
      hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFPatchStretch4D s₀ δ a_w a_n) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Inner 2-wall U-turn push `S_push(ξ, v)` on `Q = (-r₀, r₀) × (-1/4, 1/4)`. -/
def swFPatchPushQ (s₀ δ σ₀ ε_v : ℝ) (z : Euc4) : Euc4 :=
  let r₁ := 1 - 2 * δ
  let r₀ := δ / (16 * s₀)
  let s := swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (z 0)
  let νr := (1 - s) + s * (deriv (swFPatchG s₀ δ) (z 1) / (8 * s₀))
  let νn := -(s * (deriv (swFPatchH s₀ δ) (z 1) / (8 * s₀)))
  WithLp.toLp 2
    ![r₁ + s * swFPatchH s₀ δ (z 1) + ε_v * νr * z 3,
      (3 / (2 * r₀)) * z 0,
      σ₀ * ε_v * z 2,
      (1 - s) * (8 * s₀ * z 1) + s * swFPatchG s₀ δ (z 1) + ε_v * νn * z 3]

lemma swFPatchPushQ_contDiff (s₀ δ σ₀ ε_v : ℝ) : ContDiff ℝ ∞ (swFPatchPushQ s₀ δ σ₀ ε_v) := by
  unfold swFPatchPushQ
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs := (swFPatchBump1D_contDiff (3 * (δ / (16 * s₀)) / 4) (7 * (δ / (16 * s₀)) / 8)).comp (hc 0)
  have hH := (swFPatchH_contDiff s₀ δ).comp (hc 1)
  have hG := (swFPatchG_contDiff s₀ δ).comp (hc 1)
  have hdH := (swFPatch_contDiff_deriv (swFPatchH_contDiff s₀ δ)).comp (hc 1)
  have hdG := (swFPatch_contDiff_deriv (swFPatchG_contDiff s₀ δ)).comp (hc 1)
  have hνr := (contDiff_const (c := 1).sub hs).add (hs.mul (hdG.div_const (8 * s₀)))
  have hνn := (hs.mul (hdH.div_const (8 * s₀))).neg
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.add (hs.mul hH)).add ((contDiff_const.mul hνr).mul (hc 3))
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 2)
  · exact (((contDiff_const.sub hs).mul (contDiff_const.mul (hc 1))).add (hs.mul hG)).add
      ((contDiff_const.mul hνn).mul (hc 3))

/-- Exact linear formula for `Stretch ∘ S0` on `|z 0| ≤ r₀, |z 1| ≤ 1/4, |z 3| ≤ 2`. -/
lemma swFPatchS1_on_Q2 {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (haw0 : 0 < a_w) (han0 : 0 < a_n)
    (hε0 : 0 < ε_v) (hε_δ4 : ε_v ≤ δ / 4)
    {z : Euc4} (hz0 : |z 0| ≤ δ / (16 * s₀)) (hz1 : |z 1| ≤ 1 / 4) (hz3 : |z 3| ≤ 2) :
    swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z) =
      WithLp.toLp 2 ![1 - 2 * δ + ε_v * z 3, (3 / (2 * (δ / (16 * s₀)))) * z 0,
        σ₀ * ε_v * z 2, 8 * s₀ * z 1] := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hbw : swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * z 0) = 1 :=
    swFPatchBump1D_one (by positivity) (by nlinarith)
      (by rw [abs_mul, abs_of_pos haw0]; exact mul_le_mul_of_nonneg_left hz0 haw0.le)
  have hbn : swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * z 1) = 1 :=
    swFPatchBump1D_one (by positivity) (by nlinarith)
      (by rw [abs_mul, abs_of_pos han0]; nlinarith)
  have hη : swFPatchBump1D (δ / 2) δ (1 - 4 * δ + ε_v * z 3 + 2 * δ * 1 * 1 - (1 - 2 * δ)) = 1 :=
    swFPatchBump1D_one (by linarith) (by linarith) (by
      have hEq : 1 - 4 * δ + ε_v * z 3 + 2 * δ * 1 * 1 - (1 - 2 * δ) = ε_v * z 3 := by ring
      rw [hEq, abs_mul, abs_of_pos hε0]; nlinarith)
  ext i; fin_cases i
  · change (1 - 4 * δ + ε_v * z 3) + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * z 0) *
      swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * z 1) = 1 - 2 * δ + ε_v * z 3
    rw [hbw, hbn]; ring
  · change (1 + (3 / (2 * a_w * r₀) - 1) * swFPatchBump1D (δ / 2) δ
        (1 - 4 * δ + ε_v * z 3 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * z 0) *
          swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * z 1) - (1 - 2 * δ))) * (a_w * z 0) =
      (3 / (2 * r₀)) * z 0
    rw [hbw, hbn, hη]; field_simp [haw0.ne', hr₀_pos.ne']; ring
  · rfl
  · change (1 + (8 * s₀ / a_n - 1) * swFPatchBump1D (δ / 2) δ
        (1 - 4 * δ + ε_v * z 3 + 2 * δ * swFPatchBump1D (a_w * r₀) (5 * a_w * r₀ / 4) (a_w * z 0) *
          swFPatchBump1D (a_n / 4) (5 * a_n / 16) (a_n * z 1) - (1 - 2 * δ))) * (a_n * z 1) =
      8 * s₀ * z 1
    rw [hbw, hbn, hη]; field_simp [han0.ne']; ring

/-- Exact agreement `S_push = Stretch ∘ S0` on the boundary collar of `Q` for all `|z 3| ≤ 2`. -/
lemma swFPatchPushQ_eq_S1_bdy {s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hδs : δ < s₀ / 64)
    (haw0 : 0 < a_w) (han0 : 0 < a_n) (hε0 : 0 < ε_v) (hε_δ4 : ε_v ≤ δ / 4)
    {z : Euc4} (hz0 : |z 0| ≤ δ / (16 * s₀)) (hz1 : |z 1| ≤ 1 / 4) (hz3 : |z 3| ≤ 2)
    (hbdy : 7 * (δ / (16 * s₀)) / 8 ≤ |z 0| ∨ 7 / 32 ≤ |z 1|) :
    swFPatchPushQ s₀ δ σ₀ ε_v z = swFPatchStretch4D s₀ δ a_w a_n (swFPatchS0 δ a_w a_n σ₀ ε_v z) := by
  set r₀ := δ / (16 * s₀)
  set Δ := δ / (8 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hΔ_small : 2 * Δ < 1 / 256 := by
    dsimp only [Δ]; rw [show 2 * (δ / (8 * s₀)) = δ / (4 * s₀) by ring, div_lt_iff₀ (by linarith)]
    linarith
  have hH := swFPatchH_properties hs hδ hδs
  have hG := swFPatchG_properties hs hδ hδs
  rw [swFPatchS1_on_Q2 hs hδ haw0 han0 hε0 hε_δ4 hz0 hz1 hz3]
  rcases hbdy with hx | hy
  · have hμ0 : swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (z 0) = 0 :=
      swFPatchBump1D_zero (by linarith) (by linarith) hx
    ext i; fin_cases i <;> simp [swFPatchPushQ, r₀, hμ0]
  · have hH0 : swFPatchH s₀ δ (z 1) = 0 := hH.2.2.1 (z 1) (by linarith)
    have hdH0 : deriv (swFPatchH s₀ δ) (z 1) = 0 := by
      have hev : swFPatchH s₀ δ =ᶠ[𝓝 (z 1)] fun _ => 0 :=
        Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : 1 / 8 + 3 * Δ / 2 < |z 1|))
          fun t ht => hH.2.2.1 t ht.le
      rw [hev.deriv_eq, deriv_const]
    have hG0 : swFPatchG s₀ δ (z 1) = 8 * s₀ * z 1 :=
      hG.2.2.1 (z 1)
        (by have := abs_sub_abs_le_abs_sub (z 1) (1 / 8); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at this; linarith)
        (by have := abs_sub_abs_le_abs_sub (z 1) (-(1 / 8))
            rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at this; linarith)
    have hdG0 : deriv (swFPatchG s₀ δ) (z 1) = 8 * s₀ := by
      have hev : swFPatchG s₀ δ =ᶠ[𝓝 (z 1)] fun t => 8 * s₀ * t := by
        have hopen : IsOpen {t : ℝ | 1 / 8 + 2 * Δ < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (by linarith : 1 / 8 + 2 * Δ < |z 1|)] with t ht
        refine hG.2.2.1 t ?_ ?_
        · have := abs_sub_abs_le_abs_sub t (1 / 8); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at this; linarith
        · have := abs_sub_abs_le_abs_sub t (-(1 / 8))
          rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at this; linarith
      rw [hev.deriv_eq]
      have hd := (hasDerivAt_id (z 1)).const_mul (8 * s₀)
      rw [mul_one] at hd; exact hd.deriv
    ext i; fin_cases i
    · simp [swFPatchPushQ, hH0, hdG0, div_self (by linarith : 8 * s₀ ≠ 0)]
    · rfl
    · rfl
    · simp [swFPatchPushQ, hG0, hdH0]; ring

/-- 4D Jacobian bijectivity of `swFPatchPushQ` whenever the explicit 2×2 `(ξ₁, v₁)` determinant
is nonzero. -/
lemma swFPatchPushQ_bijective_fderiv {s₀ δ σ₀ ε_v : ℝ}
    (hs : 0 < s₀) (hδ : 0 < δ) (hσ : σ₀ ≠ 0) (hε0 : 0 < ε_v) (z : Euc4)
    (hdet :
      let r₀ := δ / (16 * s₀)
      let s := swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (z 0)
      let νr := (1 - s) + s * (deriv (swFPatchG s₀ δ) (z 1) / (8 * s₀))
      let νn := -(s * (deriv (swFPatchH s₀ δ) (z 1) / (8 * s₀)))
      let dνr := s * (deriv (deriv (swFPatchG s₀ δ)) (z 1) / (8 * s₀))
      let dνn := -(s * (deriv (deriv (swFPatchH s₀ δ)) (z 1) / (8 * s₀)))
      let a11 := s * deriv (swFPatchH s₀ δ) (z 1) + ε_v * dνr * z 3
      let a13 := ε_v * νr
      let a31 := (1 - s) * (8 * s₀) + s * deriv (swFPatchG s₀ δ) (z 1) + ε_v * dνn * z 3
      let a33 := ε_v * νn
      a11 * a33 - a13 * a31 ≠ 0) :
    Function.Bijective (fderiv ℝ (swFPatchPushQ s₀ δ σ₀ ε_v) z) := by
  set r₀ := δ / (16 * s₀)
  have hr₀_pos : 0 < r₀ := div_pos hδ (by linarith)
  have hH_cd := swFPatchH_contDiff s₀ δ
  have hG_cd := swFPatchG_contDiff s₀ δ
  have hdH_cd : ContDiff ℝ ∞ (deriv (swFPatchH s₀ δ)) := swFPatch_contDiff_deriv hH_cd
  have hdG_cd : ContDiff ℝ ∞ (deriv (swFPatchG s₀ δ)) := swFPatch_contDiff_deriv hG_cd
  let S_push := swFPatchPushQ s₀ δ σ₀ ε_v
  have hline (k : Fin 4) (val : Euc4)
      (hd : HasDerivAt (fun t : ℝ => S_push (z + t • EuclideanSpace.single k 1)) val 0) :
      fderiv ℝ S_push z (EuclideanSpace.single k 1) = val := by
    have hg : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add z
    have hfd : HasFDerivAt S_push (fderiv ℝ S_push z) (z + (0 : ℝ) • EuclideanSpace.single k 1) := by
      simpa using ((swFPatchPushQ_contDiff s₀ δ σ₀ ε_v).differentiable (by simp) z).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hg).unique
      (show HasDerivAt (S_push ∘ fun t : ℝ => z + t • EuclideanSpace.single k 1) val 0 from hd)
  set s := swFPatchBump1D (3 * r₀ / 4) (7 * r₀ / 8) (z 0)
  set νr := (1 - s) + s * (deriv (swFPatchG s₀ δ) (z 1) / (8 * s₀))
  set νn := -(s * (deriv (swFPatchH s₀ δ) (z 1) / (8 * s₀)))
  set dνr := s * (deriv (deriv (swFPatchG s₀ δ)) (z 1) / (8 * s₀))
  set dνn := -(s * (deriv (deriv (swFPatchH s₀ δ)) (z 1) / (8 * s₀)))
  set a11 := s * deriv (swFPatchH s₀ δ) (z 1) + ε_v * dνr * z 3
  set a13 := ε_v * νr
  set a31 := (1 - s) * (8 * s₀) + s * deriv (swFPatchG s₀ δ) (z 1) + ε_v * dνn * z 3
  set a33 := ε_v * νn
  have hv1 : fderiv ℝ S_push z (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![a11, 0, 0, a31] := by
    apply hline 1
    have hEq : (fun t : ℝ => S_push (z + t • EuclideanSpace.single 1 1)) =
        fun t => (EuclideanSpace.equiv (Fin 4) ℝ).symm
          ![1 - 2 * δ + s * swFPatchH s₀ δ (z 1 + t) +
              ε_v * ((1 - s) + s * (deriv (swFPatchG s₀ δ) (z 1 + t) / (8 * s₀))) * z 3,
            (3 / (2 * r₀)) * z 0, σ₀ * ε_v * z 2,
            (1 - s) * (8 * s₀ * (z 1 + t)) + s * swFPatchG s₀ δ (z 1 + t) +
              ε_v * (-(s * (deriv (swFPatchH s₀ δ) (z 1 + t) / (8 * s₀)))) * z 3] := by
      funext t; ext i; fin_cases i <;> simp [S_push, swFPatchPushQ, r₀, s]
    rw [hEq]
    have hid : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 1)
    have hHt : HasDerivAt (fun t : ℝ => swFPatchH s₀ δ (z 1 + t)) (deriv (swFPatchH s₀ δ) (z 1)) 0 := by
      have h := ((hH_cd.differentiable (by simp) (z 1)).hasDerivAt).comp_of_eq 0 hid (by simp)
      rwa [mul_one] at h
    have hGt : HasDerivAt (fun t : ℝ => swFPatchG s₀ δ (z 1 + t)) (deriv (swFPatchG s₀ δ) (z 1)) 0 := by
      have h := ((hG_cd.differentiable (by simp) (z 1)).hasDerivAt).comp_of_eq 0 hid (by simp)
      rwa [mul_one] at h
    have hdHt : HasDerivAt (fun t : ℝ => deriv (swFPatchH s₀ δ) (z 1 + t))
        (deriv (deriv (swFPatchH s₀ δ)) (z 1)) 0 := by
      have h := ((hdH_cd.differentiable (by simp) (z 1)).hasDerivAt).comp_of_eq 0 hid (by simp)
      rwa [mul_one] at h
    have hdGt : HasDerivAt (fun t : ℝ => deriv (swFPatchG s₀ δ) (z 1 + t))
        (deriv (deriv (swFPatchG s₀ δ)) (z 1)) 0 := by
      have h := ((hdG_cd.differentiable (by simp) (z 1)).hasDerivAt).comp_of_eq 0 hid (by simp)
      rwa [mul_one] at h
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have h1 := ((hasDerivAt_const (0 : ℝ) (1 - 2 * δ)).add (hHt.const_mul s)).add
        ((((hasDerivAt_const (0 : ℝ) (1 - s)).add ((hdGt.div_const (8 * s₀)).const_mul s)).const_mul ε_v).mul_const (z 3))
      rw [show 0 + s * deriv (swFPatchH s₀ δ) (z 1) +
          ε_v * (0 + s * (deriv (deriv (swFPatchG s₀ δ)) (z 1) / (8 * s₀))) * z 3 = a11 by
        dsimp only [a11, dνr]; ring] at h1
      exact h1
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · have h1 := ((((hid.const_mul (8 * s₀)).const_mul (1 - s)).add (hGt.const_mul s)).add
        (((((hdHt.div_const (8 * s₀)).const_mul s).neg).const_mul ε_v).mul_const (z 3)))
      rw [show (1 - s) * (8 * s₀ * 1) + s * deriv (swFPatchG s₀ δ) (z 1) +
          ε_v * -(s * (deriv (deriv (swFPatchH s₀ δ)) (z 1) / (8 * s₀))) * z 3 = a31 by
        dsimp only [a31, dνn]; ring] at h1
      exact h1
  have hv2 : fderiv ℝ S_push z (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 0, σ₀ * ε_v, 0] := by
    apply hline 2
    have hEq : (fun t : ℝ => S_push (z + t • EuclideanSpace.single 2 1)) =
        fun t => (EuclideanSpace.equiv (Fin 4) ℝ).symm
          ![1 - 2 * δ + s * swFPatchH s₀ δ (z 1) + ε_v * νr * z 3,
            (3 / (2 * r₀)) * z 0, σ₀ * ε_v * (z 2 + t),
            (1 - s) * (8 * s₀ * z 1) + s * swFPatchG s₀ δ (z 1) + ε_v * νn * z 3] := by
      funext t; ext i; fin_cases i <;> simp [S_push, swFPatchPushQ, r₀, s, νr, νn]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · have h := ((hasDerivAt_id (0 : ℝ)).const_add (z 2)).const_mul (σ₀ * ε_v)
      rw [mul_one] at h; exact h
    · exact hasDerivAt_const 0 _
  have hv3 : fderiv ℝ S_push z (EuclideanSpace.single 3 1) = WithLp.toLp 2 ![a13, 0, 0, a33] := by
    apply hline 3
    have hEq : (fun t : ℝ => S_push (z + t • EuclideanSpace.single 3 1)) =
        fun t => (EuclideanSpace.equiv (Fin 4) ℝ).symm
          ![1 - 2 * δ + s * swFPatchH s₀ δ (z 1) + ε_v * νr * (z 3 + t),
            (3 / (2 * r₀)) * z 0, σ₀ * ε_v * z 2,
            (1 - s) * (8 * s₀ * z 1) + s * swFPatchG s₀ δ (z 1) + ε_v * νn * (z 3 + t)] := by
      funext t; ext i; fin_cases i <;> simp [S_push, swFPatchPushQ, r₀, s, νr, νn]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have h := (hasDerivAt_const (0 : ℝ) (1 - 2 * δ + s * swFPatchH s₀ δ (z 1))).add
        (((hasDerivAt_id (0 : ℝ)).const_add (z 3)).const_mul (ε_v * νr))
      rw [zero_add, mul_one] at h; exact h
    · exact hasDerivAt_const 0 _
    · exact hasDerivAt_const 0 _
    · have h := (hasDerivAt_const (0 : ℝ) ((1 - s) * (8 * s₀ * z 1) + s * swFPatchG s₀ δ (z 1))).add
        (((hasDerivAt_id (0 : ℝ)).const_add (z 3)).const_mul (ε_v * νn))
      rw [zero_add, mul_one] at h; exact h
  have hcoord1 : (fderiv ℝ S_push z) (EuclideanSpace.single 0 1) 1 = 3 / (2 * r₀) := by
    have hproj : (fun x : Euc4 => S_push x 1) = fun x => (3 / (2 * r₀)) * x 0 := by funext x; rfl
    have hfd1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z
      ((swFPatchPushQ_contDiff s₀ δ σ₀ ε_v).differentiable (by simp) z).hasFDerivAt)
    have hfd2 : HasFDerivAt (fun x : Euc4 => (3 / (2 * r₀)) * x 0)
        ((3 / (2 * r₀)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_mul (3 / (2 * r₀))
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) ∘ S_push) = fun x => (3 / (2 * r₀)) * x 0 from hproj] at hfd1
    have hEq := hfd1.unique hfd2
    have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hEq
    simpa using this
  have hinj : Function.Injective (fderiv ℝ S_push z) := by
    rw [injective_iff_map_eq_zero]; intro h hh
    have hd : h = h 0 • EuclideanSpace.single 0 1 + h 1 • EuclideanSpace.single 1 1 +
        h 2 • EuclideanSpace.single 2 1 + h 3 • EuclideanSpace.single 3 1 := by
      ext i; fin_cases i <;> simp
    rw [hd, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hv1, hv2, hv3] at hh
    have h1_c := congrArg (fun v : Euc4 => v 1) hh
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.zero_apply, mul_zero, add_zero, hcoord1] at h1_c
    have hh0 : h 0 = 0 := (mul_eq_zero.mp h1_c).resolve_right (by positivity : (3 / (2 * r₀) : ℝ) ≠ 0)
    rw [hh0, zero_smul, zero_add] at hh
    have h0_c := congrArg (fun v : Euc4 => v 0) hh
    have h2_c := congrArg (fun v : Euc4 => v 2) hh
    have h3_c := congrArg (fun v : Euc4 => v 3) hh
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply, mul_zero, add_zero, zero_add] at h0_c h2_c h3_c
    have hh2 : h 2 = 0 := (mul_eq_zero.mp h2_c).resolve_right (mul_ne_zero hσ hε0.ne')
    have hh1_mul : h 1 * (a11 * a33 - a13 * a31) = 0 := by linear_combination a33 * h0_c - a13 * h3_c
    have hh3_mul : h 3 * (a11 * a33 - a13 * a31) = 0 := by linear_combination -a31 * h0_c + a11 * h3_c
    have hh1 : h 1 = 0 := (mul_eq_zero.mp hh1_mul).resolve_right hdet
    have hh3 : h 3 = 0 := (mul_eq_zero.mp hh3_mul).resolve_right hdet
    ext i; fin_cases i; exact hh0; exact hh1; exact hh2; exact hh3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end StretchAndPush4D

#print axioms swFPatchS0_bijective_fderiv
#print axioms swFPatchStretch4D_diffeo
#print axioms swFPatchPushQ_contDiff
#print axioms swFPatchPushQ_eq_S1_bdy
#print axioms swFPatchPushQ_bijective_fderiv

end Poincare4DModern.Core
