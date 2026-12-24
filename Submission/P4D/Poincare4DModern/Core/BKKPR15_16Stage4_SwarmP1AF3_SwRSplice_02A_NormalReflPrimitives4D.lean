/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01_ExitRimsTo02F1Tubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Normal-Fiber Reflection Primitives (`SwRSplice_02A`)
Compact (`<22 KB`) arbitrary normal-fiber reflection (`b_w : Bool`) primitives on `Euc 2`, `Euc4`,
`torusThickOpenDom`, and `SmoothCap4D`:
- `swRSpliceReflY2D b_w`: `(v₀, v₁) ↦ (v₀, ±v₁)` preserving BOTH `torusBasisAMap` and
  `torusBasisBMap` verbatim (`rotAngle2D t (±e₀) ↦ rotAngle2D (±t) (±e₀)`), with
  `rotAngle2D (if b_w then 0 else π) ∘ swRSpliceReflY2D b_w = tgReflX2D b_w`.
- `swRSpliceNormalRefl b_w`: smooth involution on `torusThickOpenDom` preserving
  `modelPuncturedTorus4D`, `torusBasisAMap`, `torusBasisBMap`, and intertwining `torusChordMap`.
- `swRSpliceReflCap`: reframes `SmoothCap4D` preserving `core`, `discCoreMap4D`, `Set.range framing`,
  open framing image, `doublePoints`, and `CdxUltra25TopCapGood` verbatim.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- `y`-axis normal-fiber reflection: `true ↦ id`, `false ↦ (v₀, v₁) ↦ (v₀, -v₁)`.
Preserves both `torusBasisAMap` and `torusBasisBMap` and equals `rotAngle2D π ∘ tgReflX2D false`. -/
def swRSpliceReflY2D (b_w : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  if b_w then ContinuousLinearMap.id ℝ (Euc 2) else -(tgReflX2D false)

lemma swRSpliceReflY2D_apply (b_w : Bool) (v : Euc 2) :
    (swRSpliceReflY2D b_w v) 0 = v 0 ∧
    (swRSpliceReflY2D b_w v) 1 = if b_w then v 1 else -v 1 := by
  cases b_w <;> simp [swRSpliceReflY2D, tgReflX2D]

lemma swRSpliceReflY2D_invol (b_w : Bool) (v : Euc 2) :
    swRSpliceReflY2D b_w (swRSpliceReflY2D b_w v) = v := by
  ext i; fin_cases i <;> cases b_w <;> simp [swRSpliceReflY2D, tgReflX2D]

lemma swRSpliceReflY2D_norm (b_w : Bool) (v : Euc 2) :
    ‖swRSpliceReflY2D b_w v‖ = ‖v‖ := by
  cases b_w
  · simp [swRSpliceReflY2D, tgReflX2D_norm]
  · simp [swRSpliceReflY2D]

lemma swRSpliceReflY2D_rotAngle2D_base (b_w : Bool) (t : ℝ) :
    swRSpliceReflY2D b_w (rotAngle2D t torusBaseE0) =
      rotAngle2D (if b_w then t else -t) torusBaseE0 := by
  cases b_w <;> (ext i; fin_cases i <;> simp [swRSpliceReflY2D, tgReflX2D, rotAngle2D, torusBaseE0])

lemma swRSpliceReflY2D_rotAngle2D_anti (b_w : Bool) (t : ℝ) :
    swRSpliceReflY2D b_w (rotAngle2D t torusAntiE0) =
      rotAngle2D (if b_w then t else -t) torusAntiE0 := by
  cases b_w <;> (ext i; fin_cases i <;> simp [swRSpliceReflY2D, tgReflX2D, rotAngle2D, torusAntiE0])

lemma swRSplice_rotAngle2D_pi_reflY (b_w : Bool) (v : Euc 2) :
    rotAngle2D (if b_w then 0 else Real.pi) (swRSpliceReflY2D b_w v) = tgReflX2D b_w v := by
  cases b_w <;> (ext i; fin_cases i <;> simp [swRSpliceReflY2D, tgReflX2D, rotAngle2D])

lemma swRSplice_rotAngle2D_neg_cancel (t : ℝ) (v : Euc 2) :
    rotAngle2D (-t) (rotAngle2D t v) = v := by
  have hsc := Real.sin_sq_add_cos_sq t
  ext i; fin_cases i <;> simp only [rotAngle2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_neg, Real.sin_neg]
  · calc Real.cos t * (Real.cos t * v 0 - Real.sin t * v 1) - -Real.sin t * (Real.sin t * v 0 + Real.cos t * v 1)
        = (Real.sin t ^ 2 + Real.cos t ^ 2) * v 0 := by ring
      _ = v 0 := by rw [hsc, one_mul]
  · calc -Real.sin t * (Real.cos t * v 0 - Real.sin t * v 1) + Real.cos t * (Real.sin t * v 0 + Real.cos t * v 1)
        = (Real.sin t ^ 2 + Real.cos t ^ 2) * v 1 := by ring
      _ = v 1 := by rw [hsc, one_mul]

/-- Linear 4D normal-fiber reflection `(q, v) ↦ (q, swRSpliceReflY2D b_w v)`. -/
def swRSpliceReflV4D (b_w : Bool) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((swRSpliceReflY2D b_w).comp euc4SndCLM))

lemma swRSpliceReflV4D_apply (b_w : Bool) (z : Euc4) :
    swRSpliceReflV4D b_w z = euc2ProdToEuc4 (euc4FstCLM z, swRSpliceReflY2D b_w (euc4SndCLM z)) := rfl

lemma swRSpliceReflV4D_invol (b_w : Bool) (z : Euc4) :
    swRSpliceReflV4D b_w (swRSpliceReflV4D b_w z) = z := by
  rw [swRSpliceReflV4D_apply, swRSpliceReflV4D_apply]
  have h1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, swRSpliceReflY2D b_w (euc4SndCLM z))) =
      euc4FstCLM z := by ext i; fin_cases i <;> rfl
  have h2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, swRSpliceReflY2D b_w (euc4SndCLM z))) =
      swRSpliceReflY2D b_w (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
  rw [h1, h2, swRSpliceReflY2D_invol]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma swRSpliceReflV4D_bijective (b_w : Bool) : Function.Bijective (swRSpliceReflV4D b_w) :=
  ⟨Function.LeftInverse.injective (swRSpliceReflV4D_invol b_w),
   Function.RightInverse.surjective (swRSpliceReflV4D_invol b_w)⟩

/-- Smooth normal-fiber reflection on `torusThickOpenDom`:
`torusThickMap θ φ v ↦ torusThickMap θ φ (swRSpliceReflY2D b_w v)`. -/
def swRSpliceNormalRefl (b_w : Bool) (z : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (swRSpliceReflY2D b_w (torusThickInvV z))

private lemma swRSplice_torusThickMap_wide_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]; exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; fin_cases i <;> simp [torusThickInvV, hn1, hn2]

lemma swRSpliceNormalRefl_torusThickMap (b_w : Bool) {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    swRSpliceNormalRefl b_w (torusThickMap θ φ v) = torusThickMap θ φ (swRSpliceReflY2D b_w v) := by
  have hinv := torusThickInv_leftInverse hθ hφ hv
  simp [swRSpliceNormalRefl, hinv.1, hinv.2.1, hinv.2.2]

lemma swRSpliceNormalRefl_mem_and_invol (b_w : Bool) {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    swRSpliceNormalRefl b_w z ∈ torusThickOpenDom ∧
    swRSpliceNormalRefl b_w (swRSpliceNormalRefl b_w z) = z := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  have hθ : ‖torusThickInvTheta z‖ = 1 := by
    unfold torusThickInvTheta; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  have hφ : ‖torusThickInvPhi z‖ = 1 := by
    unfold torusThickInvPhi; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  have hv0 : |torusThickInvV z 0| < 2 := by
    have : torusThickInvV z 0 = 4 * (‖(euc4ToEuc2Prod z).1‖ - 1) := by simp [torusThickInvV]
    rw [this]; exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  have hv1 : |torusThickInvV z 1| < 2 := by
    have : torusThickInvV z 1 = 4 * (‖(euc4ToEuc2Prod z).2‖ - 1) := by simp [torusThickInvV]
    rw [this]; exact abs_lt.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have hc := swRSpliceReflY2D_apply b_w (torusThickInvV z)
  have hw := swRSplice_torusThickMap_wide_inv hθ hφ (by rw [hc.1]; exact hv0)
    (by rw [hc.2]; cases b_w <;> simpa using hv1)
  refine ⟨hw.1, ?_⟩
  change torusThickMap (torusThickInvTheta (torusThickMap _ _ _))
    (torusThickInvPhi (torusThickMap _ _ _)) (swRSpliceReflY2D b_w (torusThickInvV (torusThickMap _ _ _))) = z
  rw [hw.2.1, hw.2.2.1, hw.2.2.2, swRSpliceReflY2D_invol]
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
  unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
  congr 1; apply Prod.ext
  · simp [smul_smul]; rw [mul_inv_cancel₀ hn1.ne', one_smul]
  · simp [smul_smul]; rw [mul_inv_cancel₀ hn2.ne', one_smul]

lemma swRSpliceNormalRefl_contDiffOn (b_w : Bool) :
    ContDiffOn ℝ ∞ (swRSpliceNormalRefl b_w) torusThickOpenDom := by
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom :=
    contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv
  have hv : ContDiffOn ℝ ∞ (fun z => swRSpliceReflY2D b_w (torusThickInvV z)) torusThickOpenDom :=
    (swRSpliceReflY2D b_w).contDiff.comp_contDiffOn
      ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv)
  have hv0 : ContDiffOn ℝ ∞ (fun z => (swRSpliceReflY2D b_w (torusThickInvV z)) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun z => (swRSpliceReflY2D b_w (torusThickInvV z)) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hθ).prodMk
      ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hφ))

lemma swRSpliceNormalRefl_bijective_fderiv (b_w : Bool) {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ (swRSpliceNormalRefl b_w) z) := by
  set Ψ := swRSpliceNormalRefl b_w
  have hcd := swRSpliceNormalRefl_contDiffOn b_w
  have hΨz := (swRSpliceNormalRefl_mem_and_invol b_w hz).1
  have hev : (Ψ ∘ Ψ) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (isOpen_torusThickOpenDom.mem_nhds hz)
      fun y hy => (swRSpliceNormalRefl_mem_and_invol b_w hy).2
  have hfd : (fderiv ℝ Ψ (Ψ z)).comp (fderiv ℝ Ψ z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((hcd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hΨz)).differentiableAt (by simp))
        ((hcd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)),
      hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ Ψ z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = (fderiv ℝ Ψ (Ψ z)) ((fderiv ℝ Ψ z) x) := by simpa using hx.symm
      _ = (fderiv ℝ Ψ (Ψ z)) ((fderiv ℝ Ψ z) y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swRSpliceNormalRefl_mem_model (b_w : Bool) {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    swRSpliceNormalRefl b_w z ∈ modelPuncturedTorus4D := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  rw [swRSpliceNormalRefl_torusThickMap b_w (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
  exact ⟨((θ, φ), ⟨swRSpliceReflY2D b_w v.1, mem_closedBall_zero_iff.mpr
    (by rw [swRSpliceReflY2D_norm]; exact mem_closedBall_zero_iff.mp v.2)⟩), ⟨hp, trivial⟩, rfl⟩

lemma swRSpliceNormalRefl_torusChordMap (b_w : Bool) {q v : Euc 2}
    (hq : ‖q‖ < 2) (hv : ‖v‖ ≤ 1) :
    swRSpliceNormalRefl b_w (torusChordMap (euc2ProdToEuc4 (q, v))) =
      torusChordMap (euc2ProdToEuc4 (q, swRSpliceReflY2D b_w v)) := by
  have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq).le
  have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq).le
  rw [torusChordMap, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact swRSpliceNormalRefl_torusThickMap b_w (norm_chordS1 hq0) (norm_chordS1 hq1) hv

/-- Normal-fiber reflected attaching coordinate `(u, v) ↦ (u, swRSpliceReflY2D b_w v)`. -/
def swRSpliceReflHandle (b_w : Bool) (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨swRSpliceReflY2D b_w p.2.1, mem_closedBall_zero_iff.mpr
    (by rw [swRSpliceReflY2D_norm]; exact mem_closedBall_zero_iff.mp p.2.2)⟩)

def swRSpliceReflAttach (b_w : Bool) (p : attachingRegion) : attachingRegion :=
  ⟨swRSpliceReflHandle b_w p.1, p.2⟩

lemma swRSpliceNormalRefl_torusBasisA (b_w : Bool) (p : attachingRegion) :
    swRSpliceNormalRefl b_w (torusBasisAMap p) = torusBasisAMap (swRSpliceReflAttach b_w p) := by
  unfold torusBasisAMap
  have h2 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h3 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ ≤ 1 := by
    rw [norm_rotAngle2D]; unfold torusBaseE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [swRSpliceNormalRefl_torusThickMap b_w (mem_sphere_zero_iff_norm.mp p.2) h2 h3,
    swRSpliceReflY2D_rotAngle2D_base]
  have ha := swRSpliceReflY2D_apply b_w p.1.2.1
  congr 1
  · change rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 =
      rotAngle2D ((1 / 8 : ℝ) * (swRSpliceReflY2D b_w p.1.2.1) 0) torusAntiE0
    rw [ha.1]
  · change rotAngle2D (if b_w then (1 / 8 : ℝ) * p.1.2.1 1 else -((1 / 8 : ℝ) * p.1.2.1 1)) torusBaseE0 =
      rotAngle2D ((1 / 8 : ℝ) * (swRSpliceReflY2D b_w p.1.2.1) 1) torusBaseE0
    rw [ha.2]; cases b_w <;> simp [mul_neg]

lemma swRSpliceNormalRefl_torusBasisB (b_w : Bool) (p : attachingRegion) :
    swRSpliceNormalRefl b_w (torusBasisBMap p) = torusBasisBMap (swRSpliceReflAttach b_w p) := by
  unfold torusBasisBMap
  have h1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h3 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [swRSpliceNormalRefl_torusThickMap b_w h1 (mem_sphere_zero_iff_norm.mp p.2) h3,
    swRSpliceReflY2D_rotAngle2D_anti]
  have ha := swRSpliceReflY2D_apply b_w p.1.2.1
  congr 1
  · change rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 =
      rotAngle2D ((1 / 8 : ℝ) * (swRSpliceReflY2D b_w p.1.2.1) 0) torusAntiE0
    rw [ha.1]
  · change rotAngle2D (if b_w then (1 / 8 : ℝ) * p.1.2.1 1 else -((1 / 8 : ℝ) * p.1.2.1 1)) torusAntiE0 =
      rotAngle2D ((1 / 8 : ℝ) * (swRSpliceReflY2D b_w p.1.2.1) 1) torusAntiE0
    rw [ha.2]; cases b_w <;> simp [mul_neg]

/-- Normal-fiber reflected `FramedDiskBoundary`. -/
def swRSpliceReflBoundary {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (b_w : Bool) : FramedDiskBoundary M K where
  map p := b.map (swRSpliceReflAttach b_w p)
  isEmbedding := by
    let e : attachingRegion ≃ₜ attachingRegion :=
      { toFun := swRSpliceReflAttach b_w
        invFun := swRSpliceReflAttach b_w
        left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (swRSpliceReflY2D_invol b_w p.1.2.1)))
        right_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (swRSpliceReflY2D_invol b_w p.1.2.1)))
        continuous_toFun := Continuous.subtype_mk
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk ((swRSpliceReflY2D b_w).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)) _
        continuous_invFun := Continuous.subtype_mk
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (Continuous.subtype_mk ((swRSpliceReflY2D b_w).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _)) _ }
    exact b.isEmbedding.comp e.isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

/-- Normal-fiber reflected `SmoothCap4D`: preserves `core`, `discCoreMap4D`, `Set.range framing`,
open framing image, `doublePoints`, and `CdxUltra25TopCapGood` verbatim! -/
def swRSpliceReflCap {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (b_w : Bool) : SmoothCap4D (swRSpliceReflBoundary b b_w) := by
  let R := swRSpliceReflV4D b_w
  let mH := swRSpliceReflHandle b_w
  have hmH_cont : Continuous mH := continuous_fst.prodMk
    (Continuous.subtype_mk ((swRSpliceReflY2D b_w).continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hmH_invol : ∀ p : StandardHandle, mH (mH p) = p := fun p =>
    Prod.ext rfl (Subtype.ext (swRSpliceReflY2D_invol b_w p.2.1))
  have hmH_eq : ∀ p : StandardHandle, R (handleToEuc4 p) = handleToEuc4 (mH p) := fun p => by
    rw [swRSpliceReflV4D_apply]
    have h1 : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (handleToEuc4 p) = p.2.1 := by ext i; fin_cases i <;> rfl
    rw [h1, h2]; rfl
  let D : CInfFramedDisc (swRSpliceReflBoundary b b_w) :=
    { framing := ⟨fun p => C.disc.framing (mH p), C.disc.framing.continuous.comp hmH_cont⟩
      agrees_boundary := fun p => C.disc.agrees_boundary (swRSpliceReflAttach b_w p)
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (mH p)
        exact ⟨mH ⁻¹' U, hmH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy h => (Function.LeftInverse.injective hmH_invol) (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ R
      contMDiff_extMap := C.disc.contMDiff_extMap.comp R.contDiff.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (R (handleToEuc4 p)) = C.disc.framing (mH p)
        rw [hmH_eq p, C.disc.extMap_eq] }
  refine ⟨D, fun p => ?_, C.open_disj_bdy.mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨mH p, hp, rfl⟩)
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)⟩
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (R (handleToEuc4 p))) ∘ C.disc.extMap) ∘ R)
    (handleToEuc4 p))
  have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (R (handleToEuc4 p))) ∘ C.disc.extMap)
      (R (handleToEuc4 p)) := by
    let e := chartAt Euc4 (C.disc.extMap (R (handleToEuc4 p)))
    exact contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (R (handleToEuc4 p)))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (R (handleToEuc4 p))
        C.disc.contMDiff_extMap.contMDiffAt)
  rw [fderiv_comp _ (hcd.differentiableAt (by simp)) R.differentiableAt, hmH_eq p, ContinuousLinearMap.fderiv]
  exact (C.bij_fderiv (mH p)).comp (swRSpliceReflV4D_bijective b_w)

lemma swRSpliceReflCap_invariants {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (b_w : Bool) :
    (swRSpliceReflCap C b_w).disc.core = C.disc.core ∧
    discCoreMap4D (swRSpliceReflCap C b_w).disc = discCoreMap4D C.disc ∧
    Set.range (swRSpliceReflCap C b_w).disc.framing = Set.range C.disc.framing ∧
    (swRSpliceReflCap C b_w).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} =
      C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} ∧
    (swRSpliceReflCap C b_w).disc.doublePoints = C.disc.doublePoints := by
  have hCore : (swRSpliceReflCap C b_w).disc.core = C.disc.core := by
    ext u; change C.disc.framing (u, ⟨swRSpliceReflY2D b_w 0, _⟩) = C.disc.framing (u, ⟨0, _⟩)
    simp only [map_zero]
  have hCoreMap : discCoreMap4D (swRSpliceReflCap C b_w).disc = discCoreMap4D C.disc := by
    funext z; change C.disc.extMap (swRSpliceReflV4D b_w (euc2ProdToEuc4 (z, 0))) = C.disc.extMap (euc2ProdToEuc4 (z, 0))
    rw [swRSpliceReflV4D_apply]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (z, (0 : Euc 2))) = z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (euc2ProdToEuc4 (z, (0 : Euc 2))) = 0 := by ext i; fin_cases i <;> rfl
    rw [h1, h2, map_zero]
  refine ⟨hCore, hCoreMap, ?_, ?_, ?_⟩
  · refine subset_antisymm (by rintro _ ⟨p, rfl⟩; exact ⟨swRSpliceReflHandle b_w p, rfl⟩) ?_
    rintro _ ⟨p, rfl⟩; refine ⟨swRSpliceReflHandle b_w p, ?_⟩
    change C.disc.framing (swRSpliceReflHandle b_w (swRSpliceReflHandle b_w p)) = C.disc.framing p
    rw [show swRSpliceReflHandle b_w (swRSpliceReflHandle b_w p) = p from
      Prod.ext rfl (Subtype.ext (swRSpliceReflY2D_invol b_w p.2.1))]
  · refine subset_antisymm (by rintro _ ⟨p, hp, rfl⟩; exact ⟨swRSpliceReflHandle b_w p, hp, rfl⟩) ?_
    rintro _ ⟨p, hp, rfl⟩; refine ⟨swRSpliceReflHandle b_w p, hp, ?_⟩
    change C.disc.framing (swRSpliceReflHandle b_w (swRSpliceReflHandle b_w p)) = C.disc.framing p
    rw [show swRSpliceReflHandle b_w (swRSpliceReflHandle b_w p) = p from
      Prod.ext rfl (Subtype.ext (swRSpliceReflY2D_invol b_w p.2.1))]
  · ext p
    change (p.1 ≠ p.2 ∧ (swRSpliceReflCap C b_w).disc.core p.1 = (swRSpliceReflCap C b_w).disc.core p.2) ↔
      (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2)
    rw [hCore]

lemma swRSpliceReflCap_topCapGood {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {oc : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (b_w : Bool) (hGood : CdxUltra25TopCapGood (sep := sep) C) :
    CdxUltra25TopCapGood (sep := sep) (swRSpliceReflCap C b_w) := by
  obtain ⟨hCore, hCoreMap, hRange, _, _⟩ := swRSpliceReflCap_invariants C b_w
  refine ⟨by rw [hRange]; exact hGood.1,
    fun m => by rw [hCore]; exact hGood.2.1 m,
    fun m => by rw [hCore]; exact hGood.2.2.1 m,
    fun m u v h => by rw [hCore] at h; exact hGood.2.2.2.1 m u v h,
    fun m u v h => by rw [hCore] at h; rw [hCoreMap]; exact hGood.2.2.2.2.1 m u v h,
    fun m => by rw [hCore, hCoreMap]; exact hGood.2.2.2.2.2 m⟩

#print axioms swRSpliceNormalRefl_bijective_fderiv
#print axioms swRSpliceNormalRefl_torusBasisA
#print axioms swRSpliceNormalRefl_torusBasisB
#print axioms swRSpliceReflCap_invariants
#print axioms swRSpliceReflCap_topCapGood

end Poincare4DModern.Core
