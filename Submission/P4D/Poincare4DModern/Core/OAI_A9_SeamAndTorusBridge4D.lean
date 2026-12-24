import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIHandleSitesReparam4D
import Submission.P4D.Poincare4DModern.Core.OAIBasisCoreTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A3_EuclideanHeight2Model4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOffCore4D
import Mathlib.Analysis.Real.Pi.Bounds
import Submission.P4D.OAIBridge.EuclideanCompat
import Submission.P4D.OAI.DifferentialTopology.Handles.FramedSurface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Part (b) Module 1 — Coordinate Dictionary, 2D Torus Bridge & OAI-Aligned Framed Basis Transport (`OAI_A9_SeamAndTorusBridge4D`)

Self-contained differential-topology primitives for helper lane W2-A9 (P1B item 5):

1. **Coordinate dictionary**:
   - `euc2ToComplex_A9 : Euc2 ≃ₗᵢ[ℝ] ℂ` (explicit `u ↦ ⟨u 0, u 1⟩`, matching `re`/`im` by `rfl`),
   - `oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace` (`euc2ProdToEuc4 (u, v) ↦ (oaiEuc2Iso u, oaiEuc2Iso v)`),
     `oaiComplexToEuc4_A9 := oaiEuc4ToComplex_A9.symm`,
   - `unitCircleEquivBoundaryS1_A9 : unitCircle ≃ₜ BoundaryS1`.
2. **1D Turn-Bridge & 2D Torus Bridge (`oaiCircleBridge_A9`, `oaiTorusBridge_A9`)**:
   An explicit global `C^∞` diffeomorphism `unitCircle → unitCircle` (and its square
   `twoTorus → BoundaryS1 × BoundaryS1`) that:
   - maps OAI's `diskInTorus z` (`‖z‖ ≤ 2`) identically onto `chordPairA3 ((1 / 4 : ℝ) • euc2ToComplex_A9.symm z)`,
   - maps OAI's `puncturedTorus` bijectively onto `torusPunctured2D`,
   - equals literal negation `u ↦ -u` on `{u : unitCircle | 0 < u.val.re}` (open half-circle around `1`),
     so `oaiTorusBridge_A9` equals `(-θ, -φ)` on an open neighborhood of both OAI torus axes!
3. **OAI-Aligned 4D Framed Basis Transport (`basisFramedTransportOAI_A9`)**:
   Full-width nonsingular `C^∞` 4D opposite-ray normal transport on `modelPuncturedTorus4D`
   with explicit `C^∞` inverse, using `+sin (w₁ / 8)` on BOTH sides so both A (`.first`) and
   B (`.second`) match OAI's `TorusFactor.outletCoordinates` orientation and framing signs;
   at `‖u‖ = 3/4`, `false` hits `torusBasisAMap` and `true` hits `torusBasisBMap ∘ refl1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter MeasureTheory intervalIntegral
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

/-! ## Section 1 — Explicit `Euc2 ≃ₗᵢ ℂ` and `Euc4 ≃L complexTwoSpace` Equivalences -/

/-- Explicit canonical linear isometry `Euc2 ≃ₗᵢ[ℝ] ℂ` with `(euc2ToComplex_A9 u).re = u 0`
and `(euc2ToComplex_A9 u).im = u 1`. -/
def euc2ToComplex_A9 : Euc2 ≃ₗᵢ[ℝ] ℂ where
  toFun u := ⟨u 0, u 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv u := by ext i; fin_cases i <;> rfl
  right_inv z := by cases z; rfl
  map_add' u v := by apply Complex.ext <;> rfl
  map_smul' r u := by apply Complex.ext <;> simp
  norm_map' u := by
    change ‖(⟨u 0, u 1⟩ : ℂ)‖ = ‖u‖
    have hsq : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, euc2_norm_sq_expand]; ring
    nlinarith [norm_nonneg (⟨u 0, u 1⟩ : ℂ), norm_nonneg u]

@[simp] lemma euc2ToComplex_A9_re (u : Euc2) : (euc2ToComplex_A9 u).re = u 0 := rfl
@[simp] lemma euc2ToComplex_A9_im (u : Euc2) : (euc2ToComplex_A9 u).im = u 1 := rfl
@[simp] lemma euc2ToComplex_A9_symm_zero (z : ℂ) : euc2ToComplex_A9.symm z 0 = z.re := rfl
@[simp] lemma euc2ToComplex_A9_symm_one (z : ℂ) : euc2ToComplex_A9.symm z 1 = z.im := rfl

lemma euc2ToComplex_A9_torusBaseE0 : euc2ToComplex_A9 torusBaseE0 = 1 := by
  apply Complex.ext <;> simp [torusBaseE0]

lemma euc2ToComplex_A9_torusAntiE0 : euc2ToComplex_A9 torusAntiE0 = -1 := by
  apply Complex.ext <;> simp [torusAntiE0]

lemma euc2ToComplex_A9_rotAngle2D (t : ℝ) (u : Euc2) :
    euc2ToComplex_A9 (rotAngle2D t u) = Complex.exp (↑t * Complex.I) * euc2ToComplex_A9 u := by
  apply Complex.ext <;>
    (simp [rotAngle2D, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; try ring)

lemma euc2ToComplex_A9_symm_exp (t : ℝ) :
    euc2ToComplex_A9.symm (Complex.exp (↑t * Complex.I)) = rotAngle2D t torusBaseE0 := by
  apply euc2ToComplex_A9.injective
  rw [LinearIsometryEquiv.apply_symm_apply, euc2ToComplex_A9_rotAngle2D,
    euc2ToComplex_A9_torusBaseE0, mul_one]

lemma euc2ToComplex_A9_symm_neg_exp (t : ℝ) :
    euc2ToComplex_A9.symm (-Complex.exp (↑t * Complex.I)) = rotAngle2D t torusAntiE0 := by
  apply euc2ToComplex_A9.injective
  rw [LinearIsometryEquiv.apply_symm_apply, euc2ToComplex_A9_rotAngle2D,
    euc2ToComplex_A9_torusAntiE0, mul_neg_one]

/-- Continuous linear equivalence `Euc4 ≃L[ℝ] complexTwoSpace` matching `oaiEuc2Iso` on both
factors: `euc2ProdToEuc4 (u, v) ↦ (oaiEuc2Iso u, oaiEuc2Iso v)`. -/
def oaiEuc4ToComplex_A9 : Euc4 ≃L[ℝ] complexTwoSpace where
  toFun z := (oaiEuc2Iso (euc4ToEuc2Prod z).1, oaiEuc2Iso (euc4ToEuc2Prod z).2)
  invFun p := euc2ProdToEuc4 (oaiEuc2Iso.symm p.1, oaiEuc2Iso.symm p.2)
  left_inv z := by simp [euc2ProdToEuc4_euc4ToEuc2Prod]
  right_inv p := by ext <;> simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  map_add' x y := by
    have h1 : (euc4ToEuc2Prod (x + y)).1 = (euc4ToEuc2Prod x).1 + (euc4ToEuc2Prod y).1 := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (x + y)).2 = (euc4ToEuc2Prod x).2 + (euc4ToEuc2Prod y).2 := by
      ext i; fin_cases i <;> rfl
    ext <;> simp [h1, h2]
  map_smul' r x := by
    have h1 : (euc4ToEuc2Prod (r • x)).1 = r • (euc4ToEuc2Prod x).1 := by
      ext i; fin_cases i <;> rfl
    have h2 : (euc4ToEuc2Prod (r • x)).2 = r • (euc4ToEuc2Prod x).2 := by
      ext i; fin_cases i <;> rfl
    ext <;> simp [h1, h2]
  continuous_toFun :=
    (oaiEuc2Iso.continuous.comp euc4FstCLM.continuous).prodMk
      (oaiEuc2Iso.continuous.comp euc4SndCLM.continuous)
  continuous_invFun :=
    euc2ProdToEuc4CLM.continuous.comp
      ((oaiEuc2Iso.symm.continuous.comp continuous_fst).prodMk
        (oaiEuc2Iso.symm.continuous.comp continuous_snd))

abbrev oaiComplexToEuc4_A9 : complexTwoSpace ≃L[ℝ] Euc4 := oaiEuc4ToComplex_A9.symm

@[simp] lemma oaiEuc4ToComplex_A9_prod (u v : Euc2) :
    oaiEuc4ToComplex_A9 (euc2ProdToEuc4 (u, v)) = (oaiEuc2Iso u, oaiEuc2Iso v) := by
  change (oaiEuc2Iso (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1,
    oaiEuc2Iso (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

@[simp] lemma oaiComplexToEuc4_A9_apply (z w : ℂ) :
    oaiComplexToEuc4_A9 (z, w) = euc2ProdToEuc4 (oaiEuc2Iso.symm z, oaiEuc2Iso.symm w) := rfl

/-- Homeomorphism between OAI's `unitCircle` (`unitSphere ℂ`) and `BoundaryS1` (`sphere 0 1 ⊂ Euc2`)
via `euc2ToComplex_A9`. -/
def unitCircleEquivBoundaryS1_A9 : unitCircle ≃ₜ BoundaryS1 where
  toFun u := ⟨euc2ToComplex_A9.symm u.val,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact unitSphere.unit u)⟩
  invFun θ := ⟨euc2ToComplex_A9 θ.1,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp θ.2)⟩
  left_inv u := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  right_inv θ := Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
  continuous_toFun := (euc2ToComplex_A9.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (euc2ToComplex_A9.continuous.comp continuous_subtype_val).subtype_mk _

/-- Reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `Euc2`: fixes `±e₀` pointwise and has determinant `-1`. -/
def euc2Refl1_A9 : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun v := WithLp.toLp 2 ![v 0, -(v 1)]
  invFun v := WithLp.toLp 2 ![v 0, -(v 1)]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![v 0, -(v 1)] : Euc2)‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![v 0, -(v 1)] : Euc2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, -(v 1)] : Euc2), norm_nonneg v]

@[simp] lemma euc2Refl1_A9_zero (v : Euc2) : euc2Refl1_A9 v 0 = v 0 := rfl
@[simp] lemma euc2Refl1_A9_one (v : Euc2) : euc2Refl1_A9 v 1 = -(v 1) := rfl
@[simp] lemma euc2Refl1_A9_self (v : Euc2) : euc2Refl1_A9 (euc2Refl1_A9 v) = v :=
  euc2Refl1_A9.left_inv v
@[simp] lemma euc2Refl1_A9_torusBaseE0 : euc2Refl1_A9 torusBaseE0 = torusBaseE0 := by
  ext i; fin_cases i <;> simp [torusBaseE0]
@[simp] lemma euc2Refl1_A9_torusAntiE0 : euc2Refl1_A9 torusAntiE0 = torusAntiE0 := by
  ext i; fin_cases i <;> simp [torusAntiE0]

lemma euc2Refl1_A9_rotAngle2D_base (t : ℝ) :
    euc2Refl1_A9 (rotAngle2D t torusBaseE0) = rotAngle2D (-t) torusBaseE0 := by
  rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
  ext i; fin_cases i <;> simp

lemma euc2Refl1_A9_rotAngle2D_anti (t : ℝ) :
    euc2Refl1_A9 (rotAngle2D t torusAntiE0) = rotAngle2D (-t) torusAntiE0 := by
  rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
  ext i; fin_cases i <;> simp

/-! ## Section 2 — 1D Turn-Bridge and Global `C^∞` 2D Torus Bridge -/

private def tbChi1 (s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - (1 / 32 : ℝ) ^ 2) / ((3 / 64 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2))

private def tbChi2 (s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - (15 / 64 : ℝ) ^ 2) / ((1 / 4 : ℝ) ^ 2 - (15 / 64 : ℝ) ^ 2))

private def tbBump (s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - (1 / 16 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)) *
    (1 - Real.smoothTransition ((s ^ 2 - (3 / 16 : ℝ) ^ 2) / ((7 / 32 : ℝ) ^ 2 - (3 / 16 : ℝ) ^ 2)))

private def tbBaseDeriv (s : ℝ) : ℝ :=
  (1 - tbChi1 s) * ((8 / π) * stripDeriv (8 * s)) +
    tbChi1 s * ((1 - tbChi2 s) * (1 / 8) + tbChi2 s * 1)

private lemma tbChi1_contDiff : ContDiff ℝ ∞ tbChi1 :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

private lemma tbChi2_contDiff : ContDiff ℝ ∞ tbChi2 :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

private lemma tbBump_contDiff : ContDiff ℝ ∞ tbBump :=
  (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)))

private lemma tbBaseDeriv_contDiff : ContDiff ℝ ∞ tbBaseDeriv :=
  ((contDiff_const.sub tbChi1_contDiff).mul
      (contDiff_const.mul (contDiff_stripDeriv.comp (contDiff_const.mul contDiff_id)))).add
    (tbChi1_contDiff.mul
      (((contDiff_const.sub tbChi2_contDiff).mul contDiff_const).add
        (tbChi2_contDiff.mul contDiff_const)))

private lemma tbChi1_even (s : ℝ) : tbChi1 (-s) = tbChi1 s := by simp [tbChi1]
private lemma tbChi2_even (s : ℝ) : tbChi2 (-s) = tbChi2 s := by simp [tbChi2]
private lemma tbBump_even (s : ℝ) : tbBump (-s) = tbBump s := by simp [tbBump]

private lemma tbBaseDeriv_even (s : ℝ) : tbBaseDeriv (-s) = tbBaseDeriv s := by
  unfold tbBaseDeriv
  rw [tbChi1_even, tbChi2_even, show (8 : ℝ) * -s = -(8 * s) by ring, stripDeriv_even]

private lemma tbChi1_zero {s : ℝ} (hs : |s| ≤ 1 / 32) : tbChi1 s = 0 := by
  unfold tbChi1
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · have := sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 1 / 32) |>.mpr hs
    rw [sq_abs] at this; linarith
  · norm_num

private lemma tbChi1_one {s : ℝ} (hs : 3 / 64 ≤ |s|) : tbChi1 s = 1 := by
  unfold tbChi1
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by norm_num : (0 : ℝ) < (3 / 64 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)]
  have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 64) (abs_nonneg s) |>.mpr hs
  rw [sq_abs] at this; linarith

private lemma tbChi2_zero {s : ℝ} (hs : |s| ≤ 15 / 64) : tbChi2 s = 0 := by
  unfold tbChi2
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · have := sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 15 / 64) |>.mpr hs
    rw [sq_abs] at this; linarith
  · norm_num

private lemma tbChi2_one {s : ℝ} (hs : 1 / 4 ≤ |s|) : tbChi2 s = 1 := by
  unfold tbChi2
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by norm_num : (0 : ℝ) < (1 / 4 : ℝ) ^ 2 - (15 / 64 : ℝ) ^ 2)]
  have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (abs_nonneg s) |>.mpr hs
  rw [sq_abs] at this; linarith

private lemma tbBump_nonneg (s : ℝ) : 0 ≤ tbBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private lemma tbBump_zero_of_le {s : ℝ} (hs : |s| ≤ 1 / 16) : tbBump s = 0 := by
  unfold tbBump
  have h0 : Real.smoothTransition ((s ^ 2 - (1 / 16 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg
    · have := sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 1 / 16) |>.mpr hs
      rw [sq_abs] at this; linarith
    · norm_num
  rw [h0, zero_mul]

private lemma tbBump_zero_of_ge {s : ℝ} (hs : 7 / 32 ≤ |s|) : tbBump s = 0 := by
  unfold tbBump
  have h1 : Real.smoothTransition ((s ^ 2 - (3 / 16 : ℝ) ^ 2) / ((7 / 32 : ℝ) ^ 2 - (3 / 16 : ℝ) ^ 2)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by norm_num : (0 : ℝ) < (7 / 32 : ℝ) ^ 2 - (3 / 16 : ℝ) ^ 2)]
    have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 32) (abs_nonneg s) |>.mpr hs
    rw [sq_abs] at this; linarith
  rw [h1, sub_self, mul_zero]

private lemma tbBump_one_of_mem {s : ℝ} (h1 : 1 / 8 ≤ |s|) (h2 : |s| ≤ 3 / 16) : tbBump s = 1 := by
  unfold tbBump
  have ha : Real.smoothTransition ((s ^ 2 - (1 / 16 : ℝ) ^ 2) / ((1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div (by norm_num : (0 : ℝ) < (1 / 8 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2)]
    have := sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (abs_nonneg s) |>.mpr h1
    rw [sq_abs] at this; linarith
  have hb : Real.smoothTransition ((s ^ 2 - (3 / 16 : ℝ) ^ 2) / ((7 / 32 : ℝ) ^ 2 - (3 / 16 : ℝ) ^ 2)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg
    · have := sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 3 / 16) |>.mpr h2
      rw [sq_abs] at this; linarith
    · norm_num
  rw [ha, hb]; ring

private lemma tbBaseDeriv_bounds (s : ℝ) : 1 / 8 ≤ tbBaseDeriv s ∧ tbBaseDeriv s ≤ 4 := by
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi4 : π < 4 := Real.pi_lt_four
  have hsd := stripDeriv_bounds (8 * s)
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hmain_lo : 2 ≤ (8 / π) * stripDeriv (8 * s) := by
    have h8pi : (2 : ℝ) ≤ 8 / π := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    nlinarith [hsd.1]
  have hmain_hi : (8 / π) * stripDeriv (8 * s) ≤ 4 := by
    have h8pi : 8 / π ≤ 8 / 3 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
    nlinarith [hsd.1, hsd.2, hsqrt]
  have hc10 : 0 ≤ tbChi1 s := Real.smoothTransition.nonneg _
  have hc11 : tbChi1 s ≤ 1 := Real.smoothTransition.le_one _
  have hc20 : 0 ≤ tbChi2 s := Real.smoothTransition.nonneg _
  have hc21 : tbChi2 s ≤ 1 := Real.smoothTransition.le_one _
  have hmid_lo : 1 / 8 ≤ (1 - tbChi2 s) * (1 / 8) + tbChi2 s * 1 := by nlinarith
  have hmid_hi : (1 - tbChi2 s) * (1 / 8) + tbChi2 s * 1 ≤ 1 := by nlinarith
  unfold tbBaseDeriv
  constructor <;> nlinarith

private lemma tbBaseDeriv_eq_small {s : ℝ} (hs : |s| ≤ 1 / 32) :
    tbBaseDeriv s = (8 / π) * stripDeriv (8 * s) := by
  unfold tbBaseDeriv; rw [tbChi1_zero hs]; ring

private lemma tbBaseDeriv_eq_mid {s : ℝ} (h1 : 3 / 64 ≤ |s|) (h2 : |s| ≤ 15 / 64) :
    tbBaseDeriv s = 1 / 8 := by
  unfold tbBaseDeriv; rw [tbChi1_one h1, tbChi2_zero h2]; ring

private lemma tbBaseDeriv_eq_one {s : ℝ} (hs : 1 / 4 ≤ |s|) :
    tbBaseDeriv s = 1 := by
  unfold tbBaseDeriv
  rw [tbChi1_one (by linarith), tbChi2_one hs]; ring

private def tbBumpMass : ℝ := ∫ s in (0 : ℝ)..(1 / 4), tbBump s
private def tbBaseMass : ℝ := ∫ s in (0 : ℝ)..(1 / 4), tbBaseDeriv s

private lemma tbBumpMass_pos : 0 < tbBumpMass := by
  have hc : Continuous tbBump := tbBump_contDiff.continuous
  have h1 : (1 / 16 : ℝ) ≤ ∫ s in (1 / 8 : ℝ)..(3 / 16), tbBump s := by
    have heq : ∫ s in (1 / 8 : ℝ)..(3 / 16), tbBump s = ∫ _ in (1 / 8 : ℝ)..(3 / 16), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 3 / 16)] at hs
      exact tbBump_one_of_mem (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
        (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2)
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hsplit : tbBumpMass =
      (∫ s in (0 : ℝ)..(1 / 8), tbBump s) +
      (∫ s in (1 / 8 : ℝ)..(3 / 16), tbBump s) +
      (∫ s in (3 / 16 : ℝ)..(1 / 4), tbBump s) := by
    unfold tbBumpMass
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (1 / 8)) (hc.intervalIntegrable (μ := volume) (1 / 8) (3 / 16))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (3 / 16)) (hc.intervalIntegrable (μ := volume) (3 / 16) (1 / 4))
    linarith
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 8), tbBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => tbBump_nonneg s
  have hnn2 : 0 ≤ ∫ s in (3 / 16 : ℝ)..(1 / 4), tbBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => tbBump_nonneg s
  linarith

private lemma tbBaseMass_lt_quarter : tbBaseMass < 1 / 4 := by
  have hc : Continuous tbBaseDeriv := tbBaseDeriv_contDiff.continuous
  have hsplit : tbBaseMass =
      (∫ s in (0 : ℝ)..(3 / 64), tbBaseDeriv s) +
      (∫ s in (3 / 64 : ℝ)..(15 / 64), tbBaseDeriv s) +
      (∫ s in (15 / 64 : ℝ)..(1 / 4), tbBaseDeriv s) := by
    unfold tbBaseMass
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (3 / 64)) (hc.intervalIntegrable (μ := volume) (3 / 64) (15 / 64))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (15 / 64)) (hc.intervalIntegrable (μ := volume) (15 / 64) (1 / 4))
    linarith
  have hI1 : ∫ s in (0 : ℝ)..(3 / 64), tbBaseDeriv s ≤ 3 / 16 := by
    have h := intervalIntegral.integral_mono_on (g := fun _ => (4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 3 / 64)
      (hc.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
      (fun s _ => (tbBaseDeriv_bounds s).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  have hI2 : ∫ s in (3 / 64 : ℝ)..(15 / 64), tbBaseDeriv s = 3 / 128 := by
    have heq : ∫ s in (3 / 64 : ℝ)..(15 / 64), tbBaseDeriv s =
        ∫ _ in (3 / 64 : ℝ)..(15 / 64), (1 / 8 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (3 / 64 : ℝ) ≤ 15 / 64)] at hs
      exact tbBaseDeriv_eq_mid (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1)
        (by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2)
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hI3 : ∫ s in (15 / 64 : ℝ)..(1 / 4), tbBaseDeriv s ≤ 1 / 64 := by
    have h := intervalIntegral.integral_mono_on (g := fun _ => (1 : ℝ)) (by norm_num : (15 / 64 : ℝ) ≤ 1 / 4)
      (hc.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const (fun s hs => by
        have hchi1 : tbChi1 s = 1 := tbChi1_one (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1])
        have hc20 : 0 ≤ tbChi2 s := Real.smoothTransition.nonneg _
        have hc21 : tbChi2 s ≤ 1 := Real.smoothTransition.le_one _
        unfold tbBaseDeriv; rw [hchi1]; nlinarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
  linarith

private def tbCoeff : ℝ := (1 / 4 - tbBaseMass) / tbBumpMass

private lemma tbCoeff_pos : 0 < tbCoeff :=
  div_pos (sub_pos.mpr tbBaseMass_lt_quarter) tbBumpMass_pos

/-- Deviation from `1` supported in `[-1/4, 1/4]` with zero average shift on `[-1/2, 1/2]`. -/
private def tbDelta (s : ℝ) : ℝ := (tbBaseDeriv s + tbCoeff * tbBump s) - 1

private lemma tbDelta_contDiff : ContDiff ℝ ∞ tbDelta :=
  (tbBaseDeriv_contDiff.add (contDiff_const.mul tbBump_contDiff)).sub contDiff_const

private lemma tbDelta_even (s : ℝ) : tbDelta (-s) = tbDelta s := by
  unfold tbDelta; rw [tbBaseDeriv_even, tbBump_even]

private lemma tbDelta_zero_of_ge {s : ℝ} (hs : 1 / 4 ≤ |s|) : tbDelta s = 0 := by
  unfold tbDelta
  rw [tbBaseDeriv_eq_one hs, tbBump_zero_of_ge (by linarith)]; ring

private lemma tbDelta_ge (s : ℝ) : -(7 / 8 : ℝ) ≤ tbDelta s := by
  unfold tbDelta
  have h1 := (tbBaseDeriv_bounds s).1
  have h2 : 0 ≤ tbCoeff * tbBump s := mul_nonneg tbCoeff_pos.le (tbBump_nonneg s)
  linarith

private lemma tbDelta_integral_quarter : ∫ s in (0 : ℝ)..(1 / 4), (1 + tbDelta s) = 1 / 4 := by
  have hEq : (fun s => 1 + tbDelta s) = fun s => tbBaseDeriv s + tbCoeff * tbBump s := by
    funext s; unfold tbDelta; ring
  have hadd := intervalIntegral.integral_add
    (f := tbBaseDeriv) (g := fun s => tbCoeff * tbBump s)
    (tbBaseDeriv_contDiff.continuous.intervalIntegrable (μ := volume) 0 (1 / 4))
    ((continuous_const.mul tbBump_contDiff.continuous).intervalIntegrable (μ := volume) 0 (1 / 4))
  rw [hEq, hadd, intervalIntegral.integral_const_mul]
  change tbBaseMass + tbCoeff * tbBumpMass = 1 / 4
  unfold tbCoeff
  rw [div_mul_cancel₀ _ tbBumpMass_pos.ne']
  ring

/-- 1-periodic smooth positive derivative on `ℝ` defining the turn-bridge. -/
def turnBridgeDeriv_A9 (s : ℝ) : ℝ :=
  1 + tbDelta (s - (round s : ℝ))

lemma turnBridgeDeriv_A9_periodic (s : ℝ) : turnBridgeDeriv_A9 (s + 1) = turnBridgeDeriv_A9 s := by
  unfold turnBridgeDeriv_A9
  have hr : round (s + 1) = round s + 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, round_add_intCast]
  rw [hr, Int.cast_add, Int.cast_one]
  congr 2; ring

lemma turnBridgeDeriv_A9_periodic_int (s : ℝ) (m : ℤ) :
    turnBridgeDeriv_A9 (s + m) = turnBridgeDeriv_A9 s := by
  unfold turnBridgeDeriv_A9
  rw [round_add_intCast s m, Int.cast_add]
  congr 2; ring

lemma turnBridgeDeriv_A9_ge (s : ℝ) : 1 / 8 ≤ turnBridgeDeriv_A9 s := by
  unfold turnBridgeDeriv_A9; linarith [tbDelta_ge (s - (round s : ℝ))]

lemma turnBridgeDeriv_A9_eq_of_abs_le_quarter {s : ℝ} (hs : |s| ≤ 1 / 4) :
    turnBridgeDeriv_A9 s = 1 + tbDelta s := by
  unfold turnBridgeDeriv_A9
  have hround : round s = 0 := by
    rw [round_eq]
    have h1 : (0 : ℝ) ≤ s + 1 / 2 := by linarith [(abs_le.mp hs).1]
    have h2 : s + 1 / 2 < 1 := by linarith [(abs_le.mp hs).2]
    exact Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
  rw [hround, Int.cast_zero, sub_zero]

lemma turnBridgeDeriv_A9_eq_one_of_quarter_le {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 3 / 4) :
    turnBridgeDeriv_A9 s = 1 := by
  unfold turnBridgeDeriv_A9
  have hge : 1 / 4 ≤ |s - (round s : ℝ)| := by
    rcases le_or_gt (round s) 0 with hle | hgt
    · have hle' : (round s : ℝ) ≤ 0 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge1 : (1 : ℝ) ≤ (round s : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [tbDelta_zero_of_ge hge, add_zero]

lemma turnBridgeDeriv_A9_contDiff : ContDiff ℝ ∞ turnBridgeDeriv_A9 := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  by_cases hclose : ∃ m : ℤ, |s₀ - (m : ℝ)| < 3 / 8
  · obtain ⟨m, hm⟩ := hclose
    have hopen : IsOpen {s : ℝ | |s - (m : ℝ)| < 3 / 8} :=
      isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
    have hev : turnBridgeDeriv_A9 =ᶠ[𝓝 s₀] fun s => 1 + tbDelta (s - (m : ℝ)) := by
      filter_upwards [hopen.mem_nhds hm] with s hs
      have hr : round s = m := by
        rw [round_eq, Int.floor_eq_iff]
        exact ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
      unfold turnBridgeDeriv_A9; rw [hr]
    exact ((contDiff_const.add (tbDelta_contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq hev
  · push Not at hclose
    have hopen : IsOpen {s : ℝ | 5 / 16 < |s - (round s₀ : ℝ)| ∧ |s - ((round s₀ + 1 : ℤ) : ℝ)| > 5 / 16 ∧
        |s - ((round s₀ - 1 : ℤ) : ℝ)| > 5 / 16} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).inter
        ((isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs))
    have hmem : s₀ ∈ {s : ℝ | 5 / 16 < |s - (round s₀ : ℝ)| ∧ |s - ((round s₀ + 1 : ℤ) : ℝ)| > 5 / 16 ∧
        |s - ((round s₀ - 1 : ℤ) : ℝ)| > 5 / 16} :=
      ⟨by linarith [hclose (round s₀)], by linarith [hclose (round s₀ + 1)],
       by linarith [hclose (round s₀ - 1)]⟩
    have hev : turnBridgeDeriv_A9 =ᶠ[𝓝 s₀] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem, Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 16)] with s hs hball
      have hdist : |s - s₀| < 1 / 16 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hball
      have hsr : |s₀ - (round s₀ : ℝ)| ≤ 1 / 2 := abs_sub_round s₀
      have hrm : round s = round s₀ ∨ round s = round s₀ + 1 ∨ round s = round s₀ - 1 := by
        have hsr' : |s - (round s : ℝ)| ≤ 1 / 2 := abs_sub_round s
        have hdiff : |(round s : ℝ) - (round s₀ : ℝ)| < 2 := by
          have := abs_add_le (s - (round s₀ : ℝ)) ((round s : ℝ) - s)
          have h1 : |s - (round s₀ : ℝ)| < 9 / 16 := by
            have := abs_add_le (s - s₀) (s₀ - (round s₀ : ℝ))
            rw [show s - s₀ + (s₀ - (round s₀ : ℝ)) = s - (round s₀ : ℝ) by ring] at this
            linarith
          rw [show s - (round s₀ : ℝ) + ((round s : ℝ) - s) = (round s : ℝ) - (round s₀ : ℝ) by ring,
            abs_sub_comm (round s : ℝ) s] at this
          linarith
        have hdiffZ : |round s - round s₀| < 2 := by exact_mod_cast hdiff
        rw [abs_lt] at hdiffZ; omega
      have hge : 1 / 4 ≤ |s - (round s : ℝ)| := by
        rcases hrm with h | h | h <;> rw [h]
        · linarith [hs.1]
        · linarith [hs.2.1]
        · linarith [hs.2.2]
      unfold turnBridgeDeriv_A9
      rw [tbDelta_zero_of_ge hge, add_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Smooth 1D turn-bridge `ℝ → ℝ` sending `[-1/32, 1/32]` via `(1/π) arcsin(8 s)` and fixing `[1/4, 3/4]`. -/
def turnBridge_A9 (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, turnBridgeDeriv_A9 t

lemma turnBridge_A9_zero : turnBridge_A9 0 = 0 := intervalIntegral.integral_same

lemma turnBridge_A9_hasDerivAt (s : ℝ) : HasDerivAt turnBridge_A9 (turnBridgeDeriv_A9 s) s := by
  have hc := turnBridgeDeriv_A9_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma turnBridge_A9_contDiff : ContDiff ℝ ∞ turnBridge_A9 := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (turnBridge_A9_hasDerivAt s).continuousAt
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (turnBridge_A9_hasDerivAt s).differentiableAt, ?_, ?_⟩
    · simp
    · have hEq : deriv turnBridge_A9 = turnBridgeDeriv_A9 :=
        funext fun s => (turnBridge_A9_hasDerivAt s).deriv
      rw [hEq]
      exact turnBridgeDeriv_A9_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)

lemma turnBridge_A9_strictMono : StrictMono turnBridge_A9 :=
  strictMono_of_deriv_pos fun s => by
    rw [(turnBridge_A9_hasDerivAt s).deriv]; linarith [turnBridgeDeriv_A9_ge s]

lemma turnBridge_A9_quarter : turnBridge_A9 (1 / 4) = 1 / 4 := by
  unfold turnBridge_A9
  have heq : ∫ t in (0 : ℝ)..(1 / 4), turnBridgeDeriv_A9 t =
      ∫ t in (0 : ℝ)..(1 / 4), (1 + tbDelta t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    exact turnBridgeDeriv_A9_eq_of_abs_le_quarter (by rw [abs_of_nonneg ht.1]; exact ht.2)
  rw [heq]; exact tbDelta_integral_quarter

lemma turnBridge_A9_eq_self_of_quarter_le {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 3 / 4) :
    turnBridge_A9 s = s := by
  have hc := turnBridgeDeriv_A9_contDiff.continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (1 / 4)) (hc.intervalIntegrable (μ := volume) (1 / 4) s)
  have h2' : ∫ t in (1 / 4 : ℝ)..s, turnBridgeDeriv_A9 t = s - 1 / 4 := by
    have heq : ∫ t in (1 / 4 : ℝ)..s, turnBridgeDeriv_A9 t = ∫ _ in (1 / 4 : ℝ)..s, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h1] at ht
      exact turnBridgeDeriv_A9_eq_one_of_quarter_le ht.1 (ht.2.trans h2)
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  change ∫ t in (0 : ℝ)..s, turnBridgeDeriv_A9 t = s
  rw [← hadd, show ∫ t in (0 : ℝ)..(1 / 4), turnBridgeDeriv_A9 t = turnBridge_A9 (1 / 4) from rfl,
    turnBridge_A9_quarter, h2']
  ring

lemma turnBridge_A9_odd (s : ℝ) : turnBridge_A9 (-s) = -turnBridge_A9 s := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => turnBridge_A9 (-x) + turnBridge_A9 x) 0 t := by
    intro t
    have h1 := (turnBridge_A9_hasDerivAt (-t)).comp t (hasDerivAt_neg t)
    have h2 := turnBridge_A9_hasDerivAt t
    have heven : turnBridgeDeriv_A9 (-t) = turnBridgeDeriv_A9 t := by
      by_cases hhalf : ∃ k : ℤ, t = k + 1 / 2
      · obtain ⟨k, rfl⟩ := hhalf
        have h1' : turnBridgeDeriv_A9 (k + 1 / 2) = 1 := by
          rw [add_comm, turnBridgeDeriv_A9_periodic_int]
          exact turnBridgeDeriv_A9_eq_one_of_quarter_le (by norm_num) (by norm_num)
        have h2' : turnBridgeDeriv_A9 (-(k + 1 / 2)) = 1 := by
          have : -(k + (1 / 2 : ℝ)) = 1 / 2 + ((-k - 1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, turnBridgeDeriv_A9_periodic_int]
          exact turnBridgeDeriv_A9_eq_one_of_quarter_le (by norm_num) (by norm_num)
        rw [h1', h2']
      · push Not at hhalf
        have hnr : round (-t) = -round t := by
          have ha : |t - (round t : ℝ)| < 1 / 2 := by
            rcases (abs_sub_round t).lt_or_eq with hlt | heq
            · exact hlt
            · exfalso
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp heq with hpos | hneg
              · exact hhalf (round t) (by linarith)
              · exact hhalf (round t - 1) (by push_cast; linarith)
          rw [round_eq, Int.floor_eq_iff]
          constructor <;> (push_cast; linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2])
        unfold turnBridgeDeriv_A9
        rw [hnr, Int.cast_neg, show -t - -(round t : ℝ) = -(t - (round t : ℝ)) by ring, tbDelta_even]
    have hadd := h1.add h2
    refine hadd.congr_deriv ?_
    rw [heven]; ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) s 0
  simp only [neg_zero, turnBridge_A9_zero, add_zero] at hconst
  linarith

lemma turnBridge_A9_add_one (s : ℝ) : turnBridge_A9 (s + 1) = turnBridge_A9 s + 1 := by
  have hc := turnBridgeDeriv_A9_contDiff.continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (s + 1))
  have hper : ∫ t in s..(s + 1), turnBridgeDeriv_A9 t = ∫ t in (0 : ℝ)..1, turnBridgeDeriv_A9 t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 (1 + s))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 s) (hc.intervalIntegrable (μ := volume) s (1 + s))
    have h3 : ∫ t in (1 : ℝ)..(1 + s), turnBridgeDeriv_A9 t = ∫ t in (0 : ℝ)..s, turnBridgeDeriv_A9 t := by
      have := intervalIntegral.integral_comp_add_left turnBridgeDeriv_A9 (1 : ℝ) (a := (0 : ℝ)) (b := s)
      simp only [add_zero] at this
      rw [← this]
      apply intervalIntegral.integral_congr
      intro t _; dsimp only; rw [add_comm, turnBridgeDeriv_A9_periodic]
    have hshift : ∫ t in s..(s + 1), turnBridgeDeriv_A9 t = ∫ t in s..(1 + s), turnBridgeDeriv_A9 t := by
      congr 1; ring
    rw [hshift]; linarith
  have hunit : ∫ t in (0 : ℝ)..1, turnBridgeDeriv_A9 t = 1 := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (3 / 4)) (hc.intervalIntegrable (μ := volume) (3 / 4) 1)
    have hfirst : ∫ t in (0 : ℝ)..(3 / 4), turnBridgeDeriv_A9 t = 3 / 4 :=
      turnBridge_A9_eq_self_of_quarter_le (by norm_num) le_rfl
    have hlast : ∫ t in (3 / 4 : ℝ)..1, turnBridgeDeriv_A9 t = 1 / 4 := by
      have hcomp := intervalIntegral.integral_comp_add_right turnBridgeDeriv_A9 (1 : ℝ) (a := -(1 / 4 : ℝ)) (b := 0)
      rw [show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, zero_add] at hcomp
      have hper' : ∫ t in (-(1 / 4 : ℝ))..0, turnBridgeDeriv_A9 (t + 1) =
          ∫ t in (-(1 / 4 : ℝ))..0, turnBridgeDeriv_A9 t :=
        intervalIntegral.integral_congr fun t _ => turnBridgeDeriv_A9_periodic t
      rw [hper'] at hcomp
      rw [← hcomp, intervalIntegral.integral_symm]
      change -turnBridge_A9 (-(1 / 4)) = 1 / 4
      rw [turnBridge_A9_odd, neg_neg, turnBridge_A9_quarter]
    linarith
  change ∫ t in (0 : ℝ)..(s + 1), turnBridgeDeriv_A9 t = _
  rw [← hadd, hper, hunit]; rfl

lemma turnBridge_A9_add_int (s : ℝ) (m : ℤ) : turnBridge_A9 (s + m) = turnBridge_A9 s + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : (s + ((n + 1 : ℤ) : ℝ)) = (s + (n : ℤ)) + 1 := by push_cast; ring
    rw [h1, turnBridge_A9_add_one, ih]; push_cast; ring
  | pred n ih =>
    push_cast
    have h := turnBridge_A9_add_one (s + (-(n : ℝ) - 1))
    rw [show s + (-(n : ℝ) - 1) + 1 = s + -(n : ℝ) by ring] at h
    have h' : turnBridge_A9 (s + -(n : ℝ)) = turnBridge_A9 s + -(n : ℝ) := by
      simpa using ih
    linarith

lemma turnBridge_A9_eq_arcsin {s : ℝ} (hs : |s| ≤ 1 / 32) :
    turnBridge_A9 s = (1 / π) * Real.arcsin (8 * s) := by
  let g : ℝ → ℝ := fun t => turnBridge_A9 t - (1 / π) * stripAngle (8 * t)
  have hderiv : ∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (1 / 32), HasDerivAt g 0 t := by
    intro t ht
    have ht' : |t| ≤ 1 / 32 := abs_le.mpr ht
    have h1 := turnBridge_A9_hasDerivAt t
    have h2 : HasDerivAt (fun x : ℝ => (1 / π) * stripAngle (8 * x))
        ((1 / π) * (stripDeriv (8 * t) * 8)) t := by
      have ha := (hasDerivAt_stripAngle (8 * t)).comp t ((hasDerivAt_id t).const_mul 8)
      simpa using ha.const_mul (1 / π)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    rw [turnBridgeDeriv_A9_eq_of_abs_le_quarter (by linarith), tbDelta,
      tbBaseDeriv_eq_small ht', tbBump_zero_of_le (by linarith)]
    ring
  have h0 : g 0 = 0 := by simp [g, turnBridge_A9_zero, stripAngle_zero]
  have hgs : g s = 0 := by
    have hs_mem : s ∈ Set.Icc (-(1 / 32 : ℝ)) (1 / 32) := abs_le.mp hs
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-(1 / 32 : ℝ)) (1 / 32) := by norm_num
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
        (fun t ht => (hderiv t ⟨hs_mem.1.trans ht.1, ht.2.trans h0_mem.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t ⟨hs_mem.1.trans ht.1.le, ht.2.le.trans h0_mem.2⟩).differentiableAt.differentiableWithinAt)
      rw [(hderiv ξ ⟨hs_mem.1.trans hξ.1.le, hξ.2.le.trans h0_mem.2⟩).deriv, h0, zero_sub] at hslope
      have := (eq_div_iff (by linarith : 0 - s ≠ 0)).mp hslope; linarith
    · exact h0
    · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hgt
        (fun t ht => (hderiv t ⟨h0_mem.1.trans ht.1, ht.2.trans hs_mem.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t ⟨h0_mem.1.trans ht.1.le, ht.2.le.trans hs_mem.2⟩).differentiableAt.differentiableWithinAt)
      rw [(hderiv ξ ⟨h0_mem.1.trans hξ.1.le, hξ.2.le.trans hs_mem.2⟩).deriv, h0, sub_zero] at hslope
      have := (eq_div_iff (by linarith : s - 0 ≠ 0)).mp hslope; linarith
  have h8s : |8 * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hEq : turnBridge_A9 s = (1 / π) * stripAngle (8 * s) := sub_eq_zero.mp hgs
  rw [hEq, stripAngle_eq_arcsin h8s]

/-- Global `C^∞` circle diffeomorphism `unitCircle → unitCircle` sending OAI's puncture circle
onto `chordS1` and equal to `u ↦ -u` on the open half-circle `{u | 0 < u.val.re}`. -/
def oaiCircleBridge_A9 (u : unitCircle) : unitCircle :=
  circleParam (turnBridge_A9 (argumentLift 0 u + 1 / 2))

lemma oaiCircleBridge_A9_circleParam (t : ℝ) :
    oaiCircleBridge_A9 (circleParam t) = circleParam (turnBridge_A9 (t + 1 / 2)) := by
  unfold oaiCircleBridge_A9
  have hdiff := circleParam_iff.mp (circleParam_argumentLift (0 : ℝ) (circleParam t))
  obtain ⟨m, hm⟩ := hdiff
  have heq : argumentLift 0 (circleParam t) + 1 / 2 = (t + 1 / 2) + m := by linarith
  rw [heq, turnBridge_A9_add_int, circleParam_add, circleParam_int, mul_one]

lemma oaiCircleBridge_A9_bijective : Function.Bijective oaiCircleBridge_A9 := by
  constructor
  · intro u v heq
    obtain ⟨t₁, rfl⟩ := circleParam_surj u
    obtain ⟨t₂, rfl⟩ := circleParam_surj v
    rw [oaiCircleBridge_A9_circleParam, oaiCircleBridge_A9_circleParam, circleParam_eq] at heq
    obtain ⟨m, hm⟩ := heq
    rw [← turnBridge_A9_add_int] at hm
    have hlin := turnBridge_A9_strictMono.injective hm
    exact circleParam_eq.mpr ⟨m, by linarith⟩
  · intro w
    obtain ⟨y, rfl⟩ := circleParam_surj w
    have hsurj : Function.Surjective turnBridge_A9 := by
      intro z
      have hcont := turnBridge_A9_contDiff.continuous
      have hlo : turnBridge_A9 (⌊z⌋ - 1) ≤ z := by
        have h := turnBridge_A9_add_int 0 (⌊z⌋ - 1)
        simp only [zero_add, turnBridge_A9_zero, Int.cast_sub, Int.cast_one] at h
        rw [h]; linarith [Int.floor_le z]
      have hhi : z ≤ turnBridge_A9 (⌊z⌋ + 1) := by
        have h := turnBridge_A9_add_int 0 (⌊z⌋ + 1)
        simp only [zero_add, turnBridge_A9_zero, Int.cast_add, Int.cast_one] at h
        rw [h]; linarith [Int.lt_floor_add_one z]
      have hle : (⌊z⌋ : ℝ) - 1 ≤ (⌊z⌋ : ℝ) + 1 := by linarith
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hsurj y
    refine ⟨circleParam (s - 1 / 2), ?_⟩
    rw [oaiCircleBridge_A9_circleParam, sub_add_cancel, hs]

lemma oaiCircleBridge_A9_localDiffeoAt (u : unitCircle) : LocalDiffeoAt oaiCircleBridge_A9 u := by
  obtain ⟨t, rfl⟩ := circleParam_surj u
  have hcomp : oaiCircleBridge_A9 ∘ circleParam = fun x => circleParam (turnBridge_A9 (x + 1 / 2)) :=
    funext oaiCircleBridge_A9_circleParam
  have hsm : SmoothAt (oaiCircleBridge_A9 ∘ circleParam) t := by
    rw [hcomp]
    have h1 : SmoothAt (fun x : ℝ => turnBridge_A9 (x + 1 / 2)) t :=
      SmoothAt.of_contDiff (turnBridge_A9_contDiff.comp (contDiff_id.add contDiff_const))
    exact h1.thenComp (smoothAt_circleParam _)
  have hd : LocalDiffeoAt (fun x : ℝ => turnBridge_A9 (x + 1 / 2)) t := by
    have hcd : ContDiff ℝ ∞ (fun x : ℝ => turnBridge_A9 (x + 1 / 2)) :=
      turnBridge_A9_contDiff.comp (contDiff_id.add contDiff_const)
    have hbij : ∀ x ∈ (univ : Set ℝ), Function.Bijective (fderiv ℝ (fun y : ℝ => turnBridge_A9 (y + 1 / 2)) x) := fun x _ => by
      have hdx : HasDerivAt (fun y : ℝ => turnBridge_A9 (y + 1 / 2)) (turnBridgeDeriv_A9 (x + 1 / 2)) x := by
        have h1 := (turnBridge_A9_hasDerivAt (x + 1 / 2)).comp x ((hasDerivAt_id' x).add_const (1 / 2 : ℝ))
        have hEq : turnBridge_A9 ∘ (fun y : ℝ => y + 1 / 2) = fun y : ℝ => turnBridge_A9 (y + 1 / 2) := rfl
        rw [hEq, mul_one] at h1; exact h1
      have hnx : turnBridgeDeriv_A9 (x + 1 / 2) ≠ 0 := by linarith [turnBridgeDeriv_A9_ge (x + 1 / 2)]
      rw [hdx.hasFDerivAt.fderiv]
      refine ⟨fun a b h => ?_, fun y => ⟨y / turnBridgeDeriv_A9 (x + 1 / 2), ?_⟩⟩
      · change a * turnBridgeDeriv_A9 (x + 1 / 2) = b * turnBridgeDeriv_A9 (x + 1 / 2) at h
        exact mul_right_cancel₀ hnx h
      · change (y / turnBridgeDeriv_A9 (x + 1 / 2)) * turnBridgeDeriv_A9 (x + 1 / 2) = y
        exact div_mul_cancel₀ y hnx
    have hinj : InjOn (fun x : ℝ => turnBridge_A9 (x + 1 / 2)) univ := fun a _ b _ h => by
      have := turnBridge_A9_strictMono.injective h; linarith
    exact ((OAIBridge.diffeoOn_iff_contDiffOn isOpen_univ).mpr ⟨hcd.contDiffOn, hinj, hbij⟩).localDiffeoAt t trivial
  have hjoin : LocalDiffeoAt (oaiCircleBridge_A9 ∘ circleParam) t := by
    rw [hcomp]; exact hd.join (localDiffeoAt_circleParam _)
  exact hjoin.of_comp_localDiffeoAt (localDiffeoAt_circleParam t)

/-- On the open half-circle `{u | 0 < u.val.re}` (around `1`), `oaiCircleBridge_A9 u = -u`! -/
lemma oaiCircleBridge_A9_eq_neg_of_re_pos {u : unitCircle} (hu : 0 < u.val.re) :
    oaiCircleBridge_A9 u = -u := by
  obtain ⟨t, ht, rfl⟩ := circleParam_Ico (-(1 / 2 : ℝ)) u
  have hre : Real.cos (2 * π * t) = (circleParam t).val.re := by
    rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
  rw [← hre] at hu
  have hlt1 : -(1 / 4 : ℝ) < t := by
    by_contra hle; push Not at hle
    have hcos : Real.cos (2 * π * t) ≤ 0 := by
      have h1 : -π ≤ 2 * π * t := by nlinarith [Real.pi_pos, ht.1]
      have h2 : 2 * π * t ≤ -(π / 2) := by nlinarith [Real.pi_pos]
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith
  have hlt2 : t < 1 / 4 := by
    by_contra hge; push Not at hge
    have hcos : Real.cos (2 * π * t) ≤ 0 := by
      have h1 : π / 2 ≤ 2 * π * t := by nlinarith [Real.pi_pos]
      have h2 : 2 * π * t ≤ π := by nlinarith [Real.pi_pos, ht.2]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
    linarith
  rw [oaiCircleBridge_A9_circleParam,
    turnBridge_A9_eq_self_of_quarter_le (by linarith) (by linarith)]
  apply Subtype.ext
  rw [circleParam_add, Subtype.coe_mk]
  change (circleParam t).val * (circleParam (1 / 2)).val = -(circleParam t).val
  have hhalf : (circleParam (1 / 2)).val = -1 := by
    rw [circleParam_val, show (2 * π * (1 / 2 : ℝ) : ℝ) = π by ring, Complex.exp_pi_mul_I]
  rw [hhalf, mul_neg_one]

/-- On `circleParam (1/2 + x/64)` for `|x| ≤ 2`, `oaiCircleBridge_A9` maps directly to `chordS1 (x/4)`! -/
lemma oaiCircleBridge_A9_puncture {x : ℝ} (hx : |x| ≤ 2) :
    (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (circleParam (1 / 2 + x / 64)))).1 =
      chordS1 ((1 / 4 : ℝ) * x) := by
  have hx32 : |x / 64| ≤ 1 / 32 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]; linarith
  rw [oaiCircleBridge_A9_circleParam, show (1 / 2 + x / 64) + 1 / 2 = x / 64 + (1 : ℤ) by push_cast; ring,
    turnBridge_A9_add_int, circleParam_add, circleParam_int, mul_one,
    turnBridge_A9_eq_arcsin hx32]
  have harg : 2 * π * ((1 / π) * Real.arcsin (8 * (x / 64))) = 2 * Real.arcsin (x / 8) := by
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  have hx8_lo : -1 ≤ x / 8 := by linarith [(abs_le.mp hx).1]
  have hx8_hi : x / 8 ≤ 1 := by linarith [(abs_le.mp hx).2]
  ext i; fin_cases i
  · change (circleParam ((1 / π) * Real.arcsin (8 * (x / 64)))).val.re = _
    rw [circleParam_val, harg, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul',
      Real.sin_arcsin hx8_lo hx8_hi, Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hx8_lo, hx8_hi])]
    change 1 - (x / 8) ^ 2 - (x / 8) ^ 2 = 1 - ((1 / 4 : ℝ) * x) ^ 2 / 2
    ring
  · change (circleParam ((1 / π) * Real.arcsin (8 * (x / 64)))).val.im = _
    rw [circleParam_val, harg, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul,
      Real.sin_arcsin hx8_lo hx8_hi, Real.cos_arcsin]
    change 2 * (x / 8) * Real.sqrt (1 - (x / 8) ^ 2) =
      (1 / 4 : ℝ) * x * Real.sqrt (1 - ((1 / 4 : ℝ) * x) ^ 2 / 4)
    have hsq : 1 - (x / 8) ^ 2 = 1 - ((1 / 4 : ℝ) * x) ^ 2 / 4 := by ring
    rw [hsq]; ring

/-- Global `C^∞` 2D torus bridge `twoTorus → BoundaryS1 × BoundaryS1`. -/
def oaiTorusBridge_A9 (q : twoTorus) : BoundaryS1 × BoundaryS1 :=
  (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 q.1),
   unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 q.2))

/-- Exact `twoTorus → twoTorus` version (for OAI `DiffeoOn` lemmas). -/
def oaiTorusBridgeCircle_A9 (q : twoTorus) : twoTorus :=
  (oaiCircleBridge_A9 q.1, oaiCircleBridge_A9 q.2)

lemma oaiTorusBridgeCircle_A9_diffeo :
    (∀ q : twoTorus, LocalDiffeoAt oaiTorusBridgeCircle_A9 q) ∧
    Function.Bijective oaiTorusBridgeCircle_A9 :=
  ⟨fun q => (oaiCircleBridge_A9_localDiffeoAt q.1).prodMap (oaiCircleBridge_A9_localDiffeoAt q.2),
   oaiCircleBridge_A9_bijective.prodMap oaiCircleBridge_A9_bijective⟩

lemma oaiTorusBridge_A9_bijective : Function.Bijective oaiTorusBridge_A9 :=
  (unitCircleEquivBoundaryS1_A9.bijective.comp oaiCircleBridge_A9_bijective).prodMap
    (unitCircleEquivBoundaryS1_A9.bijective.comp oaiCircleBridge_A9_bijective)

lemma oaiTorusBridge_A9_diskInTorus {z : ℂ} (hz : ‖z‖ ≤ 2) :
    let q := (1 / 4 : ℝ) • euc2ToComplex_A9.symm z
    have hq : ‖q‖ < 1 := by
      dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        LinearIsometryEquiv.norm_map]; linarith
    oaiTorusBridge_A9 (diskInTorus z) = chordPairA3 q hq := by
  intro q hq
  have hre : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 2 := (Complex.abs_im_le_norm z).trans hz
  have h1 : (diskInTorus z).1 = circleParam (1 / 2 + z.re / 64) := by
    simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
  have h2 : (diskInTorus z).2 = circleParam (1 / 2 + z.im / 64) := by
    simp [diskInTorus, torusParam, ScaledDisk.parametrize, punctureDisk, squareCenter]; ring_nf
  apply Prod.ext <;> apply Subtype.ext
  · change (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (diskInTorus z).1)).1 = chordS1 (q 0)
    rw [h1, oaiCircleBridge_A9_puncture hre]; rfl
  · change (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 (diskInTorus z).2)).1 = chordS1 (q 1)
    rw [h2, oaiCircleBridge_A9_puncture him]; rfl

lemma oaiTorusBridge_A9_mem_puncturedTorus_iff (x : twoTorus) :
    x ∈ puncturedTorus ↔ oaiTorusBridge_A9 x ∈ torusPunctured2D := by
  constructor
  · intro hx
    by_contra hnot
    change ¬ ((1 / 16 : ℝ) ≤ ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖ ^ 2 +
      ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖ ^ 2) at hnot
    push Not at hnot
    -- Reconstruct `z` with `‖z‖ < 1` and `diskInTorus z = x`:
    have hlt1 : ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖ < 1 / 4 := by
      nlinarith [sq_nonneg ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖,
        sq_nonneg ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖,
        norm_nonneg ((oaiTorusBridge_A9 x).1.1 - torusBaseE0)]
    have hlt2 : ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖ < 1 / 4 := by
      nlinarith [sq_nonneg ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖,
        sq_nonneg ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖,
        norm_nonneg ((oaiTorusBridge_A9 x).2.1 - torusBaseE0)]
    have ha1 : -1 < (oaiTorusBridge_A9 x).1.1 0 := by
      have hc : |((oaiTorusBridge_A9 x).1.1 - torusBaseE0) 0| ≤ ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have := (abs_le.mp (hc.trans hlt1.le)).1
      change -(1 / 4 : ℝ) ≤ (oaiTorusBridge_A9 x).1.1 0 - 1 at this; linarith
    have ha2 : -1 < (oaiTorusBridge_A9 x).2.1 0 := by
      have hc : |((oaiTorusBridge_A9 x).2.1 - torusBaseE0) 0| ≤ ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have := (abs_le.mp (hc.trans hlt2.le)).1
      change -(1 / 4 : ℝ) ≤ (oaiTorusBridge_A9 x).2.1 0 - 1 at this; linarith
    let q : Euc2 := WithLp.toLp 2 ![chordInv (oaiTorusBridge_A9 x).1.1, chordInv (oaiTorusBridge_A9 x).2.1]
    have hq_sq : ‖q‖ ^ 2 < 1 / 16 := by
      have hcs1 : chordInv (oaiTorusBridge_A9 x).1.1 ^ 2 = ‖(oaiTorusBridge_A9 x).1.1 - torusBaseE0‖ ^ 2 := by
        have hu := euc2_norm_sq_expand (oaiTorusBridge_A9 x).1.1
        rw [mem_sphere_zero_iff_norm.mp (oaiTorusBridge_A9 x).1.2] at hu
        have hpos : 0 < (1 + (oaiTorusBridge_A9 x).1.1 0) / 2 := by linarith
        rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have h1 : (oaiTorusBridge_A9 x).1.1 1 ^ 2 =
            (1 - (oaiTorusBridge_A9 x).1.1 0) * (1 + (oaiTorusBridge_A9 x).1.1 0) := by nlinarith
        rw [h1]; field_simp [show 1 + (oaiTorusBridge_A9 x).1.1 0 ≠ 0 by linarith]; ring
      have hcs2 : chordInv (oaiTorusBridge_A9 x).2.1 ^ 2 = ‖(oaiTorusBridge_A9 x).2.1 - torusBaseE0‖ ^ 2 := by
        have hu := euc2_norm_sq_expand (oaiTorusBridge_A9 x).2.1
        rw [mem_sphere_zero_iff_norm.mp (oaiTorusBridge_A9 x).2.2] at hu
        have hpos : 0 < (1 + (oaiTorusBridge_A9 x).2.1 0) / 2 := by linarith
        rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have h1 : (oaiTorusBridge_A9 x).2.1 1 ^ 2 =
            (1 - (oaiTorusBridge_A9 x).2.1 0) * (1 + (oaiTorusBridge_A9 x).2.1 0) := by nlinarith
        rw [h1]; field_simp [show 1 + (oaiTorusBridge_A9 x).2.1 0 ≠ 0 by linarith]; ring
      rw [euc2_norm_sq_expand]; simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hq_norm : ‖q‖ < 1 / 4 := by nlinarith [norm_nonneg q]
    let z : ℂ := (4 : ℝ) • euc2ToComplex_A9 q
    have hz_norm : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        LinearIsometryEquiv.norm_map]; linarith
    have hbr := oaiTorusBridge_A9_diskInTorus (z := z) (by linarith)
    have hqeq : (1 / 4 : ℝ) • euc2ToComplex_A9.symm z = q := by
      dsimp only [z]; rw [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; norm_num
    have heq : oaiTorusBridge_A9 (diskInTorus z) = oaiTorusBridge_A9 x := by
      rw [hbr]
      apply Prod.ext <;> apply Subtype.ext
      · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 0) = _
        rw [hqeq]; change chordS1 (chordInv (oaiTorusBridge_A9 x).1.1) = _
        exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp (oaiTorusBridge_A9 x).1.2) ha1
      · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 1) = _
        rw [hqeq]; change chordS1 (chordInv (oaiTorusBridge_A9 x).2.1) = _
        exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp (oaiTorusBridge_A9 x).2.2) ha2
    have hxz : diskInTorus z = x := oaiTorusBridge_A9_bijective.1 heq
    exact hx ⟨z, mem_ball_zero_iff.mpr hz_norm, hxz⟩
  · intro hmem hnot
    obtain ⟨z, hz, rfl⟩ := hnot
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hbr := oaiTorusBridge_A9_diskInTorus (z := z) (by linarith)
    rw [hbr] at hmem
    change (1 / 16 : ℝ) ≤ ‖chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 1) - torusBaseE0‖ ^ 2 at hmem
    have hq_norm : ‖(1 / 4 : ℝ) • euc2ToComplex_A9.symm z‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        LinearIsometryEquiv.norm_map]; linarith
    have hi (i : Fin 2) : |((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) i| ≤ 2 := by
      have hle := PiLp.norm_apply_le ((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) i
      rw [Real.norm_eq_abs] at hle; linarith
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)] at hmem
    have hsq := euc2_norm_sq_expand ((1 / 4 : ℝ) • euc2ToComplex_A9.symm z)
    nlinarith [norm_nonneg ((1 / 4 : ℝ) • euc2ToComplex_A9.symm z)]

/-- On the `.first` axis `(θ, 1)` (and nearby `0 < φ.val.re`), the second factor is `-euc2ToComplex_A9.symm φ.val`
(so at `φ = 1`, it is `torusAntiE0`). -/
lemma oaiTorusBridge_A9_first_axis (θ : unitCircle) :
    (oaiTorusBridge_A9 (TorusFactor.first.coordinateCircle θ)).2.1 = torusAntiE0 := by
  change (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 1)).1 = torusAntiE0
  rw [oaiCircleBridge_A9_eq_neg_of_re_pos (by simp : (0 : ℝ) < (1 : unitCircle).val.re)]
  change euc2ToComplex_A9.symm (-1) = torusAntiE0
  rw [← euc2ToComplex_A9_torusAntiE0, LinearIsometryEquiv.symm_apply_apply]

lemma oaiTorusBridge_A9_second_axis (φ : unitCircle) :
    (oaiTorusBridge_A9 (TorusFactor.second.coordinateCircle φ)).1.1 = torusAntiE0 := by
  change (unitCircleEquivBoundaryS1_A9 (oaiCircleBridge_A9 1)).1 = torusAntiE0
  rw [oaiCircleBridge_A9_eq_neg_of_re_pos (by simp : (0 : ℝ) < (1 : unitCircle).val.re)]
  change euc2ToComplex_A9.symm (-1) = torusAntiE0
  rw [← euc2ToComplex_A9_torusAntiE0, LinearIsometryEquiv.symm_apply_apply]

/-! ## Section 3 — OAI-Aligned 4D Framed Basis Transport (`basisFramedTransportOAI_A9`) -/

/-- Signed Cartesian normal rectangle with `+sin (w/8)` on BOTH signs (`side = false` uses `+t`,
`side = true` uses `-t`), aligning BOTH A and B with OAI's `TorusFactor.outletCoordinates` (`+z₂.im`). -/
def basisNormalRectOAI_A9 (side : Bool) (t w : ℝ) : Euc2 :=
  WithLp.toLp 2 ![(if side then -t else t) * Real.cos (w / 8), Real.sin (w / 8)]

def basisNormalRectOAIInv_A9 (side : Bool) (v : Euc2) : Euc2 :=
  WithLp.toLp 2 ![(if side then -1 else 1) * (v 0 / Real.cos (stripAngle (v 1))),
    8 * stripAngle (v 1)]

private lemma bnr_angle_bounds {w : ℝ} (hw : |w| < 2) :
    w / 8 ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [(abs_lt.mp hw).1, Real.two_le_pi],
   by linarith [(abs_lt.mp hw).2, Real.two_le_pi]⟩

lemma bnr_cos_pos {w : ℝ} (hw : |w| < 2) : 0 < Real.cos (w / 8) :=
  Real.cos_pos_of_mem_Ioo (bnr_angle_bounds hw)

lemma bnr_sin_abs_lt_half {w : ℝ} (hw : |w| < 2) : |Real.sin (w / 8)| < 1 / 2 := by
  have h1 : |Real.sin (w / 8)| ≤ |w / 8| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  linarith

lemma basisNormalRectOAI_A9_norm_sq (side : Bool) (t w : ℝ) :
    ‖basisNormalRectOAI_A9 side t w‖ ^ 2 =
      t ^ 2 * Real.cos (w / 8) ^ 2 + Real.sin (w / 8) ^ 2 := by
  rw [euc2_norm_sq_expand]
  cases side <;> simp [basisNormalRectOAI_A9, mul_pow]

lemma basisNormalRectOAI_A9_norm_le_one (side : Bool) {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) :
    ‖basisNormalRectOAI_A9 side t w‖ ≤ 1 := by
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hmul := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (Real.cos (w / 8)))
  have hsq := basisNormalRectOAI_A9_norm_sq side t w
  nlinarith [Real.cos_sq_add_sin_sq (w / 8), norm_nonneg (basisNormalRectOAI_A9 side t w)]

lemma basisNormalRectOAI_A9_norm_lt_two (side : Bool) {t : ℝ} (ht : |t| < 5 / 4) (w : ℝ) :
    ‖basisNormalRectOAI_A9 side t w‖ < 2 := by
  have ht2 : t ^ 2 < (5 / 4 : ℝ) ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hc : Real.cos (w / 8) ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq (w / 8)]
  have hs : Real.sin (w / 8) ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq (w / 8)]
  have hmul := mul_le_of_le_one_right (sq_nonneg t) hc
  have hsq := basisNormalRectOAI_A9_norm_sq side t w
  nlinarith [norm_nonneg (basisNormalRectOAI_A9 side t w)]

lemma basisNormalRectOAI_A9_at_one_A (w : ℝ) :
    basisNormalRectOAI_A9 false 1 w = rotAngle2D (w / 8) torusBaseE0 := by
  rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [basisNormalRectOAI_A9]

lemma basisNormalRectOAI_A9_at_one_B (w : ℝ) :
    basisNormalRectOAI_A9 true 1 w = rotAngle2D ((-w) / 8) torusAntiE0 := by
  rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> simp [basisNormalRectOAI_A9, neg_div]

lemma basisNormalRectOAI_A9_inv_left (side : Bool) (t w : ℝ) (hw : |w| < 2) :
    basisNormalRectOAIInv_A9 side (basisNormalRectOAI_A9 side t w) = WithLp.toLp 2 ![t, w] := by
  have ha := bnr_angle_bounds hw
  have hst : stripAngle (Real.sin (w / 8)) = w / 8 := by
    rw [stripAngle_eq_arcsin (bnr_sin_abs_lt_half hw).le,
      Real.arcsin_sin (by linarith [ha.1]) ha.2.le]
  have hc : Real.cos (w / 8) ≠ 0 := (bnr_cos_pos hw).ne'
  ext i; fin_cases i
  · cases side
    · simp [basisNormalRectOAIInv_A9, basisNormalRectOAI_A9, hst, hc]
    · simp [basisNormalRectOAIInv_A9, basisNormalRectOAI_A9, hst, neg_div, mul_div_cancel_right₀ _ hc]
  · cases side <;> (simp [basisNormalRectOAIInv_A9, basisNormalRectOAI_A9, hst]; ring)

lemma basisNormalRectOAI_A9_contDiff (side : Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => basisNormalRectOAI_A9 side p.1 p.2) := by
  unfold basisNormalRectOAI_A9
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · cases side
    · exact contDiff_fst.mul (Real.contDiff_cos.comp (contDiff_snd.div_const 8))
    · exact contDiff_fst.neg.mul (Real.contDiff_cos.comp (contDiff_snd.div_const 8))
  · exact Real.contDiff_sin.comp (contDiff_snd.div_const 8)

lemma basisNormalRectOAIInv_A9_contDiffAt (side : Bool) {v : Euc2} (hv : |v 1| < 1 / 2) :
    ContDiffAt ℝ ∞ (basisNormalRectOAIInv_A9 side) v := by
  have ha : ContDiffAt ℝ ∞ (fun u : Euc2 => stripAngle (u 1)) v :=
    (contDiff_stripAngle.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffAt
  have hc : Real.cos (stripAngle (v 1)) ≠ 0 := by
    rw [stripAngle_eq_arcsin hv.le, Real.cos_arcsin]
    exact (Real.sqrt_pos.mpr (by nlinarith [(abs_lt.mp hv).1, (abs_lt.mp hv).2])).ne'
  unfold basisNormalRectOAIInv_A9
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp v
    (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiffAt_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).div
      (Real.contDiff_cos.contDiffAt.comp v ha) hc)
  · exact contDiffAt_const.mul ha

/-- Radial transport parameter (`‖u‖ = 1 ↦ t = 0`, `‖u‖ = 3/4 ↦ t = 1`). -/
def basisFramedT_A9 (z : Euc4) : ℝ := 4 * (1 - ‖(euc4ToEuc2Prod z).1‖)
def basisFramedDir_A9 (z : Euc4) : Euc2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
def basisFramedCross_A9 (z : Euc4) : Euc2 := rotAngle2D ((euc4ToEuc2Prod z).2 0 / 8) torusAntiE0

/-- OAI-aligned 4D framed basis transport `Euc4 → Euc4` inside `modelPuncturedTorus4D`.
- `side = false` (A): `‖u‖ = 1, w = 0` is A-axis `(θ, -e₀, 0)`; `‖u‖ = 3/4` is `torusBasisAMap (θ, w)`.
- `side = true` (B): `‖u‖ = 1, w = 0` is B-axis `(-e₀, φ, 0)`; `‖u‖ = 3/4` is `torusBasisBMap (φ, euc2Refl1_A9 w)`. -/
def basisFramedTransportOAI_A9 (side : Bool) (z : Euc4) : Euc4 :=
  torusThickMap
    (if side then basisFramedCross_A9 z else basisFramedDir_A9 z)
    (if side then basisFramedDir_A9 z else basisFramedCross_A9 z)
    (basisNormalRectOAI_A9 side (basisFramedT_A9 z) ((euc4ToEuc2Prod z).2 1))

def basisFramedDomOAI_A9 : Set Euc4 :=
  {z | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ |basisFramedT_A9 z| < 5 / 4 ∧
    |(euc4ToEuc2Prod z).2 0| < 2 ∧ |(euc4ToEuc2Prod z).2 1| < 2}

lemma basisFramedDomOAI_A9_open : IsOpen basisFramedDomOAI_A9 := by
  have ht : Continuous basisFramedT_A9 :=
    continuous_const.mul (continuous_const.sub euc4FstCLM.continuous.norm)
  have h (i : Fin 2) : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4SndCLM.continuous
  exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt ht.abs continuous_const).inter
      ((isOpen_lt (h 0).abs continuous_const).inter (isOpen_lt (h 1).abs continuous_const)))

def basisFramedInvOAI_A9 (side : Bool) (y : Euc4) : Euc4 :=
  let dir := if side then torusThickInvPhi y else torusThickInvTheta y
  let cross := if side then torusThickInvTheta y else torusThickInvPhi y
  let nr := basisNormalRectOAIInv_A9 side (torusThickInvV y)
  euc2ProdToEuc4 ((1 - nr 0 / 4) • dir, WithLp.toLp 2 ![8 * torusUnitAngle cross, nr 1])

private lemma wide_torus_inv_A9 {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < _ ∧ _ < 3 / 2 ∧ 1 / 2 < _ ∧ _ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma basisFramedTransportOAI_A9_invCoords (side : Bool) {z : Euc4} (hz : z ∈ basisFramedDomOAI_A9) :
    basisFramedTransportOAI_A9 side z ∈ torusThickOpenDom ∧
    torusThickInvTheta (basisFramedTransportOAI_A9 side z) =
      (if side then basisFramedCross_A9 z else basisFramedDir_A9 z) ∧
    torusThickInvPhi (basisFramedTransportOAI_A9 side z) =
      (if side then basisFramedDir_A9 z else basisFramedCross_A9 z) ∧
    torusThickInvV (basisFramedTransportOAI_A9 side z) =
      basisNormalRectOAI_A9 side (basisFramedT_A9 z) ((euc4ToEuc2Prod z).2 1) := by
  have hdir : ‖basisFramedDir_A9 z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    unfold basisFramedDir_A9
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hcr : ‖basisFramedCross_A9 z‖ = 1 := by
    rw [basisFramedCross_A9, norm_rotAngle2D, norm_torusAntiE0]
  apply wide_torus_inv_A9
  · cases side <;> simpa using (by first | exact hdir | exact hcr)
  · cases side <;> simpa using (by first | exact hdir | exact hcr)
  · exact basisNormalRectOAI_A9_norm_lt_two side hz.2.1 _

lemma basisFramedInvOAI_A9_left (side : Bool) {z : Euc4} (hz : z ∈ basisFramedDomOAI_A9) :
    basisFramedInvOAI_A9 side (basisFramedTransportOAI_A9 side z) = z := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have ha : |(euc4ToEuc2Prod z).2 0 / 8| < π := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hz.2.2.1, Real.two_le_pi]
  obtain ⟨_, hθ, hφ, hv⟩ := basisFramedTransportOAI_A9_invCoords side hz
  have hdir_eq : (if side then torusThickInvPhi (basisFramedTransportOAI_A9 side z)
      else torusThickInvTheta (basisFramedTransportOAI_A9 side z)) = basisFramedDir_A9 z := by
    rw [hθ, hφ]; cases side <;> rfl
  have hcr_eq : (if side then torusThickInvTheta (basisFramedTransportOAI_A9 side z)
      else torusThickInvPhi (basisFramedTransportOAI_A9 side z)) = basisFramedCross_A9 z := by
    rw [hθ, hφ]; cases side <;> rfl
  unfold basisFramedInvOAI_A9
  dsimp only
  rw [hdir_eq, hcr_eq, hv, basisNormalRectOAI_A9_inv_left side _ _ hz.2.2.2,
    basisFramedCross_A9, torusUnitAngle_rotAngle2D ha]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht : 1 - basisFramedT_A9 z / 4 = ‖(euc4ToEuc2Prod z).1‖ := by unfold basisFramedT_A9; ring
  have hu : (1 - basisFramedT_A9 z / 4) • basisFramedDir_A9 z = (euc4ToEuc2Prod z).1 := by
    rw [ht, basisFramedDir_A9, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hw : (WithLp.toLp 2 ![8 * ((euc4ToEuc2Prod z).2 0 / 8), (euc4ToEuc2Prod z).2 1] : Euc2) =
      (euc4ToEuc2Prod z).2 := by ext i; fin_cases i <;> (simp; try ring)
  rw [hu, hw, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma basisFramedTransportOAI_A9_contDiffOn (side : Bool) :
    ContDiffOn ℝ ∞ (basisFramedTransportOAI_A9 side) basisFramedDomOAI_A9 := by
  intro z hz
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hpos.ne')).comp z euc4FstCLM.contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ basisFramedDir_A9 z :=
    (hn.inv hpos.ne').smul euc4FstCLM.contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ basisFramedT_A9 z :=
    contDiffAt_const.mul (contDiffAt_const.sub hn)
  have hw (i : Fin 2) : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff
  have ha : ContDiff ℝ ∞ (fun u : ℝ => rotAngle2D u torusAntiE0) := by
    simp_rw [rotAngle2D_torusAntiE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg
  have hcr : ContDiffAt ℝ ∞ basisFramedCross_A9 z := (ha.comp ((hw 0).div_const 8)).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun x => basisNormalRectOAI_A9 side (basisFramedT_A9 x) ((euc4ToEuc2Prod x).2 1)) z :=
    (basisNormalRectOAI_A9_contDiff side).contDiffAt.comp z (ht.prodMk (hw 1).contDiffAt)
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hv
  have hθ : ContDiffAt ℝ ∞ (fun x => if side then basisFramedCross_A9 x else basisFramedDir_A9 x) z := by
    cases side <;> simpa using (by first | exact hd | exact hcr)
  have hφ : ContDiffAt ℝ ∞ (fun x => if side then basisFramedDir_A9 x else basisFramedCross_A9 x) z := by
    cases side <;> simpa using (by first | exact hd | exact hcr)
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    (((contDiffAt_const.add (contDiffAt_const.mul hv0)).smul hθ).prodMk
      ((contDiffAt_const.add (contDiffAt_const.mul hv1)).smul hφ))).contDiffWithinAt

lemma basisFramedInvOAI_A9_contDiffAt_image (side : Bool) {z : Euc4} (hz : z ∈ basisFramedDomOAI_A9) :
    ContDiffAt ℝ ∞ (basisFramedInvOAI_A9 side) (basisFramedTransportOAI_A9 side z) := by
  let y := basisFramedTransportOAI_A9 side z
  obtain ⟨hy, hθ, hφ, hv_eq⟩ := basisFramedTransportOAI_A9_invCoords side hz
  have hv : ContDiffAt ℝ ∞ torusThickInvV y :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy)
  have hsin : |torusThickInvV y 1| < 1 / 2 := by
    change |torusThickInvV (basisFramedTransportOAI_A9 side z) 1| < 1 / 2
    rw [hv_eq]; exact bnr_sin_abs_lt_half hz.2.2.2
  have hn : ContDiffAt ℝ ∞ (fun q => basisNormalRectOAIInv_A9 side (torusThickInvV q)) y :=
    (basisNormalRectOAIInv_A9_contDiffAt side hsin).comp y hv
  have htθ : ContDiffAt ℝ ∞ torusThickInvTheta y :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy)
  have htφ : ContDiffAt ℝ ∞ torusThickInvPhi y :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hy)
  have hdir : ContDiffAt ℝ ∞ (fun q => if side then torusThickInvPhi q else torusThickInvTheta q) y := by
    cases side <;> simpa using (by first | exact htθ | exact htφ)
  have hcr : ContDiffAt ℝ ∞ (fun q => if side then torusThickInvTheta q else torusThickInvPhi q) y := by
    cases side <;> simpa using (by first | exact htθ | exact htφ)
  have hcr0 : (if side then torusThickInvTheta y else torusThickInvPhi y) 0 < 1 := by
    have hEq : (if side then torusThickInvTheta y else torusThickInvPhi y) = basisFramedCross_A9 z := by
      change (if side then torusThickInvTheta (basisFramedTransportOAI_A9 side z)
        else torusThickInvPhi (basisFramedTransportOAI_A9 side z)) = _
      rw [hθ, hφ]; cases side <;> rfl
    rw [hEq, basisFramedCross_A9, rotAngle2D_torusAntiE0]
    change -Real.cos ((euc4ToEuc2Prod z).2 0 / 8) < 1
    linarith [bnr_cos_pos hz.2.2.1]
  have hOpen : IsOpen {q : Euc2 | q 0 < 1} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
  have ha : ContDiffAt ℝ ∞ (fun q => torusUnitAngle (if side then torusThickInvTheta q else torusThickInvPhi q)) y :=
    ContDiffAt.comp (g := torusUnitAngle)
      (f := fun q => if side then torusThickInvTheta q else torusThickInvPhi q)
      y (contDiffOn_torusUnitAngle.contDiffAt (hOpen.mem_nhds hcr0)) hcr
  have hn0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hn
  have hn1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hn
  have h2 : ContDiffAt ℝ ∞ (fun q => (WithLp.toLp 2 ![8 * torusUnitAngle
      (if side then torusThickInvTheta q else torusThickInvPhi q),
      basisNormalRectOAIInv_A9 side (torusThickInvV q) 1] : Euc2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y
      (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffAt_const.mul ha
    · exact hn1
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
    (((contDiffAt_const.sub (hn0.div_const 4)).smul hdir).prodMk h2)

lemma basisFramedTransportOAI_A9_injOn (side : Bool) :
    InjOn (basisFramedTransportOAI_A9 side) basisFramedDomOAI_A9 := fun x hx y hy h => by
  rw [← basisFramedInvOAI_A9_left side hx, ← basisFramedInvOAI_A9_left side hy, h]

lemma basisFramedTransportOAI_A9_bijective_fderiv (side : Bool) {z : Euc4} (hz : z ∈ basisFramedDomOAI_A9) :
    Function.Bijective (fderiv ℝ (basisFramedTransportOAI_A9 side) z) := by
  have hF := ((basisFramedTransportOAI_A9_contDiffOn side).contDiffAt
    (basisFramedDomOAI_A9_open.mem_nhds hz)).differentiableAt (by simp)
  have hG := (basisFramedInvOAI_A9_contDiffAt_image side hz).differentiableAt (by simp)
  have hleft : (basisFramedInvOAI_A9 side ∘ basisFramedTransportOAI_A9 side) =ᶠ[𝓝 z] id := by
    filter_upwards [basisFramedDomOAI_A9_open.mem_nhds hz] with q hq
    exact basisFramedInvOAI_A9_left side hq
  have hcomp := hleft.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hG hF, fderiv_id] at hcomp
  have hi : Function.Injective (fderiv ℝ (basisFramedTransportOAI_A9 side) z) := fun u v huv => by
    have ha (x : Euc4) : fderiv ℝ (basisFramedInvOAI_A9 side) (basisFramedTransportOAI_A9 side z)
        (fderiv ℝ (basisFramedTransportOAI_A9 side) z x) = x :=
      congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    rw [← ha u, ← ha v, huv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

lemma basisFramedTransportOAI_A9_mem_torus (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedDomOAI_A9) (ht : |basisFramedT_A9 z| ≤ 1) :
    basisFramedTransportOAI_A9 side z ∈ modelPuncturedTorus4D := by
  have hdir : ‖basisFramedDir_A9 z‖ = 1 := by
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    unfold basisFramedDir_A9
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hcr : ‖basisFramedCross_A9 z‖ = 1 := by
    rw [basisFramedCross_A9, norm_rotAngle2D, norm_torusAntiE0]
  have hp : 1 ≤ ‖basisFramedCross_A9 z - torusBaseE0‖ := by
    have h := PiLp.norm_apply_le (basisFramedCross_A9 z - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h
    have hcoord : (basisFramedCross_A9 z - torusBaseE0) 0 < -1 := by
      simp only [PiLp.sub_apply, basisFramedCross_A9, rotAngle2D_torusAntiE0, torusBaseE0,
        Matrix.cons_val_zero]
      linarith [bnr_cos_pos hz.2.2.1]
    exact (show 1 ≤ |(basisFramedCross_A9 z - torusBaseE0) 0| by
      rw [abs_of_neg (by linarith : (basisFramedCross_A9 z - torusBaseE0) 0 < 0)]; linarith).trans h
  let θv := if side then basisFramedCross_A9 z else basisFramedDir_A9 z
  let φv := if side then basisFramedDir_A9 z else basisFramedCross_A9 z
  have hθ : ‖θv‖ = 1 := by dsimp [θv]; cases side <;> simpa using (by first | exact hdir | exact hcr)
  have hφ : ‖φv‖ = 1 := by dsimp [φv]; cases side <;> simpa using (by first | exact hdir | exact hcr)
  have hdist : (1 / 16 : ℝ) ≤ ‖θv - torusBaseE0‖ ^ 2 + ‖φv - torusBaseE0‖ ^ 2 := by
    dsimp [θv, φv]; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      nlinarith [sq_nonneg ‖basisFramedDir_A9 z - torusBaseE0‖]
  exact ⟨((⟨θv, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φv, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨basisNormalRectOAI_A9 side (basisFramedT_A9 z) ((euc4ToEuc2Prod z).2 1),
      mem_closedBall_zero_iff.mpr (basisNormalRectOAI_A9_norm_le_one side ht _)⟩),
    ⟨hdist, mem_univ _⟩, rfl⟩

/-- At `‖u‖ = 3/4`, `basisFramedTransportOAI_A9 false` matches `torusBasisAMap` verbatim. -/
lemma basisFramedTransportOAI_A9_at_offset_A (p : attachingRegion) :
    basisFramedTransportOAI_A9 false (euc2ProdToEuc4 ((3 / 4 : ℝ) • p.1.1.1, p.1.2.1)) =
      torusBasisAMap p := by
  have hn : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hu : ‖(3 / 4 : ℝ) • p.1.1.1‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hn, mul_one]
  unfold basisFramedTransportOAI_A9 basisFramedT_A9 basisFramedDir_A9 basisFramedCross_A9
  simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, hu, smul_smul,
    show (3 / 4 : ℝ)⁻¹ * (3 / 4) = 1 by norm_num, one_smul,
    show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num, basisNormalRectOAI_A9_at_one_A, torusBasisAMap]
  congr 1 <;> congr 1 <;> ring

/-- At `‖u‖ = 3/4`, `basisFramedTransportOAI_A9 true` matches `torusBasisBMap` with `euc2Refl1_A9` on normal `w`. -/
lemma basisFramedTransportOAI_A9_at_offset_B (p : attachingRegion) :
    basisFramedTransportOAI_A9 true (euc2ProdToEuc4 ((3 / 4 : ℝ) • p.1.1.1, p.1.2.1)) =
      torusBasisBMap ⟨(p.1.1, ⟨euc2Refl1_A9 p.1.2.1, mem_closedBall_zero_iff.mpr (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.mp p.1.2.2)⟩), p.2⟩ := by
  have hn : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hu : ‖(3 / 4 : ℝ) • p.1.1.1‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hn, mul_one]
  unfold basisFramedTransportOAI_A9 basisFramedT_A9 basisFramedDir_A9 basisFramedCross_A9
  simp only [↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, hu, smul_smul,
    show (3 / 4 : ℝ)⁻¹ * (3 / 4) = 1 by norm_num, one_smul,
    show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num, basisNormalRectOAI_A9_at_one_B,
    torusBasisBMap, euc2Refl1_A9_zero, euc2Refl1_A9_one]
  congr 1 <;> congr 1 <;> ring

/-- At `w = 0`, `basisFramedTransportOAI_A9` equals P1B's `basisCoreModelPoint`. -/
lemma basisFramedTransportOAI_A9_at_core (side : Bool) (p : BasisCoreAnnulus) :
    basisFramedTransportOAI_A9 side (euc2ProdToEuc4 ((1 - (p.2 : ℝ) / 4) • p.1.1, 0)) =
      basisCoreModelPoint side p := by
  have hp : 0 < 1 - (p.2 : ℝ) / 4 := by linarith [p.2.2.2]
  have hn : ‖(1 - (p.2 : ℝ) / 4) • p.1.1‖ = 1 - (p.2 : ℝ) / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  unfold basisFramedTransportOAI_A9 basisFramedT_A9 basisFramedDir_A9 basisFramedCross_A9
    basisCoreModelPoint
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hn, smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
    PiLp.zero_apply, zero_div, rotAngle2D_zero,
    show (4 : ℝ) * (1 - (1 - (p.2 : ℝ) / 4)) = (p.2 : ℝ) by ring]
  have hv : basisNormalRectOAI_A9 side (p.2 : ℝ) 0 = (p.2 : ℝ) • basisCoreNormal side := by
    cases side <;> ext i <;> fin_cases i <;>
      simp [basisNormalRectOAI_A9, basisCoreNormal, torusBaseE0, torusAntiE0]
  rw [hv]
  cases side <;> simp [basisCoreAngles, basisCoreAntipode]

end Poincare4DModern.Core
