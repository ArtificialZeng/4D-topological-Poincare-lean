import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_Stage3Model4D
import Submission.P4D.OAI.DifferentialTopology.Handles.SlitTorus
import Submission.P4D.OAI.DifferentialTopology.Handles.MatchPreimages
import Submission.P4D.OAI.DifferentialTopology.Handles.ReplaceDisks
import Submission.P4D.OAI.DifferentialTopology.Handles.ResolvedStage
import Submission.P4D.OAIBridge.A8_MultiKinkStage

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Final Seal — Module 2: Teardrop-Aligned `SlitCompactification` & Explicit 1-Kink Resolution (`OAI_SwarmTower_FinalSeal_TeardropSlit4D`)

Constructs:
1. **Section 1**: Explicit global `C^∞` diffeomorphism `fsMobiusThird : modelSphere → modelSphere`
   combining the 90° linear isometry `fsMobiusIso` (`w ↦ I * (1 - w) / (1 + w)`) with the
   global rational sphere dilation `fsSphereScale (1/3)` (`w ↦ (1/3) • w`), mapping:
   - `0 ↦ +(1/3) I`, `∞ ↦ -(1/3) I`, `(0, +∞) ↦ (-I/3, +I/3)`,
   - the entire puncture disk `radialSphereChart r '' (diskInTorus '' closedDisk 2)` into the
     open cap `{x : modelSphere | splitSphere.latitude x < 4/5}`,
   - the closed ball `splitSphere.stereographic '' closedBall 0 (1/3)` into `{4/5 ≤ latitude}`.
2. **Section 2**: Teardrop-aligned `SlitCompactification` (`fs_exists_teardropSlit`) built by
   applying OAI's `move_starConvex` strictly inside `{latitude < 4/5}` (hence equal to `id` on
   the entire closed ball `closedBall 0 (1/3)` containing `[-I/3, +I/3]` and `±(1/3) I`!),
   so that:
   - `l.positiveSide u = (I/3)(1 - u)/(1 + u)` near `0`,
   - `l.negativeSide u = (I/3)(conj u - 1)/(conj u + 1)` near `0`,
   - for EVERY `v : unitCircle`, `v ≠ 1`, `l.chart (1, v)` lies strictly on the open imaginary
     segment `{z : ℂ | z.re = 0 ∧ -1/3 < z.im ∧ z.im < 1/3}`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Explicit Möbius Rotation + `1/3`-Dilation on `modelSphere` -/

section MobiusSphereMap

/-- Linear map on `ℂ × ℝ` permuting `(a + i b, t) ↦ (b + i t, a)`. -/
def fsRotPairLM : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) where
  toFun p := (toComplex p.1.im p.2, p.1.re)
  map_add' p q := by
    apply Prod.ext
    · apply Complex.ext <;> simp [toComplex_re, toComplex_im]
    · simp
  map_smul' c p := by
    apply Prod.ext
    · apply Complex.ext <;> simp [toComplex_re, toComplex_im]
    · simp

/-- Inverse linear map on `ℂ × ℝ` permuting `(b + i t, a) ↦ (a + i b, t)`. -/
def fsRotPairInvLM : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) where
  toFun q := (toComplex q.2 q.1.re, q.1.im)
  map_add' p q := by
    apply Prod.ext
    · apply Complex.ext <;> simp [toComplex_re, toComplex_im]
    · simp
  map_smul' c p := by
    apply Prod.ext
    · apply Complex.ext <;> simp [toComplex_re, toComplex_im]
    · simp

lemma fsRotPairLM_left (p : ℂ × ℝ) : fsRotPairInvLM (fsRotPairLM p) = p := by
  apply Prod.ext
  · apply Complex.ext <;> simp [fsRotPairLM, fsRotPairInvLM, toComplex_re, toComplex_im]
  · simp [fsRotPairLM, fsRotPairInvLM, toComplex_im]

lemma fsRotPairLM_right (q : ℂ × ℝ) : fsRotPairLM (fsRotPairInvLM q) = q := by
  apply Prod.ext
  · apply Complex.ext <;> simp [fsRotPairLM, fsRotPairInvLM, toComplex_re, toComplex_im]
  · simp [fsRotPairLM, fsRotPairInvLM, toComplex_re]

/-- Linear isometry of `euclidean 3` realizing the 90° Möbius rotation `w ↦ I * (1 - w) / (1 + w)`. -/
def fsMobiusIso : euclidean 3 ≃ₗᵢ[ℝ] euclidean 3 :=
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap
        (splitSphere.equiv.symm.toLinearMap.comp (fsRotPairLM.comp splitSphere.equiv.toLinearMap))
        (splitSphere.equiv.symm.toLinearMap.comp (fsRotPairInvLM.comp splitSphere.equiv.toLinearMap))
        (LinearMap.ext fun x => by
          change splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv
            (splitSphere.equiv.symm (fsRotPairInvLM (splitSphere.equiv x))))) = x
          rw [splitSphere.equiv.apply_symm_apply, fsRotPairLM_right,
            splitSphere.equiv.symm_apply_apply])
        (LinearMap.ext fun x => by
          change splitSphere.equiv.symm (fsRotPairInvLM (splitSphere.equiv
            (splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv x))))) = x
          rw [splitSphere.equiv.apply_symm_apply, fsRotPairLM_left,
            splitSphere.equiv.symm_apply_apply])
    norm_map' := fun x => by
      change ‖splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv x))‖ = ‖x‖
      have hsq : ‖splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv x))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [splitSphere.norm_sq_symm, ← splitSphere.normSq x]
        simp only [fsRotPairLM, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
        have h1 : ‖toComplex (splitSphere.equiv x).1.im (splitSphere.equiv x).2‖ ^ 2 =
            (splitSphere.equiv x).1.im ^ 2 + (splitSphere.equiv x).2 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re, toComplex_im]; ring
        have h2 : ‖(splitSphere.equiv x).1‖ ^ 2 =
            (splitSphere.equiv x).1.re ^ 2 + (splitSphere.equiv x).1.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [h1, h2]; ring
      have hnn1 : 0 ≤ ‖splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv x))‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith }

lemma fsMobiusIso_split (x : euclidean 3) :
    splitSphere.equiv (fsMobiusIso x) =
      (toComplex (splitSphere.equiv x).1.im (splitSphere.equiv x).2, (splitSphere.equiv x).1.re) := by
  unfold fsMobiusIso
  change splitSphere.equiv (splitSphere.equiv.symm (fsRotPairLM (splitSphere.equiv x))) = _
  rw [splitSphere.equiv.apply_symm_apply]; rfl

private lemma fsSphereScale_denom_pos {c t : ℝ} (hc : 0 < c) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    0 < (1 + c ^ 2) + (1 - c ^ 2) * t := by
  have heq : (1 + c ^ 2) + (1 - c ^ 2) * t = (1 + t) + c ^ 2 * (1 - t) := by ring
  rw [heq]
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · nlinarith [sq_pos_of_pos hc]
  · nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr ht2)]

/-- Global `C^∞` rational sphere dilation realizing `v ↦ c • v` in stereographic coordinates. -/
def fsSphereScale (c : ℝ) (hc : 0 < c) (x : modelSphere) : modelSphere :=
  let p := splitSphere.equiv x.val
  let d : ℝ := (1 + c ^ 2) + (1 - c ^ 2) * p.2
  ⟨splitSphere.equiv.symm (((2 * c / d) : ℝ) • p.1, ((1 - c ^ 2) + (1 + c ^ 2) * p.2) / d), by
    apply splitSphere.mem_unitSphere
    have ht := splitSphere.latitude_range x
    have hu := splitSphere.unit_latitude x
    change ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 at hu
    have hd_pos : 0 < d := fsSphereScale_denom_pos hc ht.1 ht.2
    have hnorm : ‖((2 * c / d) : ℝ) • p.1‖ ^ 2 = (2 * c / d) ^ 2 * ‖p.1‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm2 : ‖((1 - c ^ 2) + (1 + c ^ 2) * p.2) / d‖ ^ 2 =
        (((1 - c ^ 2) + (1 + c ^ 2) * p.2) / d) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm, hnorm2]
    have h1p : ‖p.1‖ ^ 2 = 1 - p.2 ^ 2 := by linarith
    rw [h1p]
    field_simp [hd_pos.ne']
    dsimp only [d]; ring⟩

lemma fsSphereScale_inv {c : ℝ} (hc : 0 < c) (x : modelSphere) :
    fsSphereScale c⁻¹ (inv_pos.mpr hc) (fsSphereScale c hc x) = x := by
  apply splitSphere.eq_of_split_eq
  set p := splitSphere.equiv x.val
  have ht := splitSphere.latitude_range x
  have hd1 : 0 < (1 + c ^ 2) + (1 - c ^ 2) * p.2 := fsSphereScale_denom_pos hc ht.1 ht.2
  have hd2_eq : (1 + c⁻¹ ^ 2) + (1 - c⁻¹ ^ 2) * (((1 - c ^ 2) + (1 + c ^ 2) * p.2) /
      ((1 + c ^ 2) + (1 - c ^ 2) * p.2)) =
      4 / ((1 + c ^ 2) + (1 - c ^ 2) * p.2) := by
    field_simp [hc.ne', hd1.ne']; ring
  have hd2 : (1 + c⁻¹ ^ 2) + (1 - c⁻¹ ^ 2) * (((1 - c ^ 2) + (1 + c ^ 2) * p.2) /
      ((1 + c ^ 2) + (1 - c ^ 2) * p.2)) ≠ 0 := by
    rw [hd2_eq]; exact div_ne_zero (by norm_num) hd1.ne'
  simp only [fsSphereScale, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change ((2 * c⁻¹ / ((1 + c⁻¹ ^ 2) + (1 - c⁻¹ ^ 2) *
        (((1 - c ^ 2) + (1 + c ^ 2) * p.2) / ((1 + c ^ 2) + (1 - c ^ 2) * p.2)))) : ℝ) •
        (((2 * c / ((1 + c ^ 2) + (1 - c ^ 2) * p.2)) : ℝ) • p.1) = p.1
    rw [smul_smul, hd2_eq]
    have hcoeff : 2 * c⁻¹ / (4 / ((1 + c ^ 2) + (1 - c ^ 2) * p.2)) *
        (2 * c / ((1 + c ^ 2) + (1 - c ^ 2) * p.2)) = 1 := by
      field_simp [hc.ne', hd1.ne']; ring
    rw [hcoeff, one_smul]
  · change ((1 - c⁻¹ ^ 2) + (1 + c⁻¹ ^ 2) * (((1 - c ^ 2) + (1 + c ^ 2) * p.2) /
        ((1 + c ^ 2) + (1 - c ^ 2) * p.2))) /
      ((1 + c⁻¹ ^ 2) + (1 - c⁻¹ ^ 2) * (((1 - c ^ 2) + (1 + c ^ 2) * p.2) /
        ((1 + c ^ 2) + (1 - c ^ 2) * p.2))) = p.2
    rw [hd2_eq]
    field_simp [hc.ne', hd1.ne']; ring

lemma smoothAt_fsSphereScale {c : ℝ} (hc : 0 < c) (x : modelSphere) :
    SmoothAt (fsSphereScale c hc) x := by
  apply SmoothAt.of_embed
  have ht := splitSphere.latitude_range x
  have hd_ne : (1 + c ^ 2) + (1 - c ^ 2) * (splitSphere.equiv x.val).2 ≠ 0 :=
    (fsSphereScale_denom_pos hc ht.1 ht.2).ne'
  change SmoothAt (fun y : modelSphere =>
    splitSphere.equiv.symm
      (((2 * c / ((1 + c ^ 2) + (1 - c ^ 2) * (splitSphere.equiv y.val).2)) : ℝ) •
          (splitSphere.equiv y.val).1,
       ((1 - c ^ 2) + (1 + c ^ 2) * (splitSphere.equiv y.val).2) /
         ((1 + c ^ 2) + (1 - c ^ 2) * (splitSphere.equiv y.val).2))) x
  fun_prop (disch := assumption)

lemma isDiffeomorphism_fsSphereScale {c : ℝ} (hc : 0 < c) :
    IsDiffeomorphism (fsSphereScale c hc) := by
  have hL : LeftInverse (fsSphereScale c⁻¹ (inv_pos.mpr hc)) (fsSphereScale c hc) :=
    fsSphereScale_inv hc
  have hR : RightInverse (fsSphereScale c⁻¹ (inv_pos.mpr hc)) (fsSphereScale c hc) := fun x => by
    have h := fsSphereScale_inv (inv_pos.mpr hc) x
    simpa only [inv_inv] using h
  refine ⟨fun x => ?_, hL.injective, hR.surjective⟩
  exact InverseGerms.localDiffeoAt (g := fsSphereScale c⁻¹ (inv_pos.mpr hc))
    ⟨⟨smoothAt_fsSphereScale hc x,
      smoothAt_fsSphereScale (inv_pos.mpr hc) (fsSphereScale c hc x),
      Eventually.of_forall hL⟩,
     Eventually.of_forall hR⟩

lemma fsSphereScale_stereographic {c : ℝ} (hc : 0 < c) (v : ℂ) :
    fsSphereScale c hc (splitSphere.stereographic v) = splitSphere.stereographic (c • v) := by
  apply splitSphere.eq_of_split_eq
  simp only [fsSphereScale, OrthogonalSplit.val_stereographic,
    ContinuousLinearEquiv.apply_symm_apply]
  have h1 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖c • v‖ ^ 2 := by positivity
  have hn : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  have hd_eq : (1 + c ^ 2) + (1 - c ^ 2) * ((1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) =
      2 * (1 + c ^ 2 * ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
    field_simp [h1.ne']; ring
  have hd_ne : (1 + c ^ 2) + (1 - c ^ 2) * ((1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)) ≠ 0 := by
    rw [hd_eq]; positivity
  have hden2 : (1 : ℝ) + c ^ 2 * ‖v‖ ^ 2 ≠ 0 := by positivity
  apply Prod.ext
  · dsimp only
    rw [smul_smul, smul_smul, hd_eq, hn]
    congr 1
    field_simp [h1.ne', hden2]
  · dsimp only
    rw [hd_eq, hn]
    field_simp [h1.ne', hden2]; ring

/-- Explicit global `C^∞` diffeomorphism of `modelSphere` realizing `w ↦ (I/3)(1 - w)/(1 + w)`. -/
def fsMobiusThird : modelSphere → modelSphere :=
  fsSphereScale (1 / 3) (by norm_num) ∘ sphereIsometry fsMobiusIso

lemma isDiffeomorphism_fsMobiusThird : IsDiffeomorphism fsMobiusThird := by
  have hIso : IsDiffeomorphism (sphereIsometry fsMobiusIso) :=
    ⟨fun x => (inverseGerms_sphereIsometry fsMobiusIso x).localDiffeoAt,
     (show LeftInverse (sphereIsometry fsMobiusIso.symm) (sphereIsometry fsMobiusIso) from
       fun x => (inverseGerms_sphereIsometry fsMobiusIso x).leftInverse_apply).injective,
     fun x => ⟨_, (inverseGerms_sphereIsometry fsMobiusIso.symm x).leftInverse_apply⟩⟩
  exact hIso.join (isDiffeomorphism_fsSphereScale (by norm_num))

/-- Explicit positive-branch Möbius formula `M_pos(u) = (I/3)(1 - u)/(1 + u)`. -/
def fsMobiusPos (u : ℂ) : ℂ :=
  (Complex.I / 3) * (1 - u) / (1 + u)

/-- Explicit negative-branch Möbius formula `M_neg(u) = (I/3)(conj u - 1)/(conj u + 1)`. -/
def fsMobiusNeg (u : ℂ) : ℂ :=
  (Complex.I / 3) * (starRingEnd ℂ u - 1) / (starRingEnd ℂ u + 1)

lemma fsMobiusIso_stereographic {w : ℂ} (hw : 1 + w ≠ 0) :
    sphereIsometry fsMobiusIso (splitSphere.stereographic w) =
      splitSphere.stereographic (Complex.I * (1 - w) / (1 + w)) := by
  apply splitSphere.eq_of_split_eq
  have h1 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1w : 0 < (1 + w.re) ^ 2 + w.im ^ 2 := by
    have hns : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr hw
    simpa [Complex.normSq_apply, sq] using hns
  have hdiv : Complex.I * (1 - w) / (1 + w) =
      toComplex (2 * w.im / ((1 + w.re) ^ 2 + w.im ^ 2))
        ((1 - w.re ^ 2 - w.im ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2)) := by
    rw [div_eq_iff hw]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, toComplex_re, toComplex_im]
      field_simp [h1w.ne']; ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, toComplex_re, toComplex_im]
      field_simp [h1w.ne']; ring
  have hnorm_w : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnorm_mw : ‖Complex.I * (1 - w) / (1 + w)‖ ^ 2 = ((1 - w.re) ^ 2 + w.im ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have hden_mw : 1 + ‖Complex.I * (1 - w) / (1 + w)‖ ^ 2 =
      2 * (1 + w.re ^ 2 + w.im ^ 2) / ((1 + w.re) ^ 2 + w.im ^ 2) := by
    rw [hnorm_mw]; field_simp [h1w.ne']; ring
  simp only [sphereIsometry, OrthogonalSplit.val_stereographic, fsMobiusIso_split,
    ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · dsimp only
    rw [hden_mw, hdiv]
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero, hnorm_w]
      field_simp [h1w.ne', show (1 : ℝ) + w.re ^ 2 + w.im ^ 2 ≠ 0 by positivity]; ring
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        toComplex_re, toComplex_im, zero_mul, add_zero, hnorm_w]
      field_simp [h1w.ne', show (1 : ℝ) + w.re ^ 2 + w.im ^ 2 ≠ 0 by positivity]; ring
  · dsimp only
    rw [hden_mw, hnorm_mw, hnorm_w]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [h1w.ne', show (1 : ℝ) + w.re ^ 2 + w.im ^ 2 ≠ 0 by positivity]; ring

lemma fsMobiusThird_stereographic {w : ℂ} (hw : 1 + w ≠ 0) :
    fsMobiusThird (splitSphere.stereographic w) = splitSphere.stereographic (fsMobiusPos w) := by
  unfold fsMobiusThird
  rw [Function.comp_apply, fsMobiusIso_stereographic hw, fsSphereScale_stereographic]
  congr 1
  unfold fsMobiusPos
  simp only [Complex.real_smul]
  push_cast; ring

lemma fsMobiusThird_reflect_stereographic {u : ℂ} (hu : 1 + u ≠ 0) :
    fsMobiusThird (splitSphere.reflect.stereographic u) =
      splitSphere.stereographic (fsMobiusNeg u) := by
  by_cases hu0 : u = 0
  · subst hu0
    have hpole : splitSphere.reflect.stereographic 0 = splitSphere.reflect.pole :=
      splitSphere.reflect.zero_stereographic
    rw [hpole]
    apply splitSphere.eq_of_split_eq
    have hval : (splitSphere.equiv (splitSphere.reflect.pole).val) = (0, -1) := by
      change splitSphere.equiv (splitSphere.equiv.symm (0, -1)) = (0, -1)
      exact splitSphere.equiv.apply_symm_apply _
    have hneg0 : fsMobiusNeg 0 = toComplex 0 (-1 / 3) := by
      unfold fsMobiusNeg; apply Complex.ext <;> (simp [toComplex_re, toComplex_im]; try norm_num)
    rw [hneg0]
    simp only [fsMobiusThird, Function.comp_apply, fsSphereScale, sphereIsometry,
      fsMobiusIso_split, hval, OrthogonalSplit.val_stereographic,
      ContinuousLinearEquiv.apply_symm_apply]
    have hnorm : ‖toComplex 0 (-1 / 3)‖ ^ 2 = 1 / 9 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re, toComplex_im]; ring
    rw [hnorm]
    apply Prod.ext
    · apply Complex.ext <;> simp [Complex.real_smul, toComplex_re, toComplex_im] <;> norm_num
    · norm_num
  · have hsi : splitSphere.reflect.stereographic u = splitSphere.stereographic (sphereInversion u) := by
      rw [← splitSphere.reflect.reflect_stereographic hu0, splitSphere.reflect_reflect]
    rw [hsi]
    have hinv_eq : sphereInversion u = (starRingEnd ℂ u)⁻¹ := by
      have hmul : sphereInversion u * starRingEnd ℂ u = 1 := by
        unfold sphereInversion
        rw [Complex.real_smul, mul_assoc, Complex.mul_conj',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hu0)).ne', Complex.ofReal_one]
      have hcne : starRingEnd ℂ u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
      exact eq_inv_of_mul_eq_one_left hmul
    have h1inv : 1 + sphereInversion u ≠ 0 := by
      rw [hinv_eq]
      have hcne : starRingEnd ℂ u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
      have h1c : starRingEnd ℂ u + 1 ≠ 0 := by
        have h : starRingEnd ℂ (1 + u) = 1 + starRingEnd ℂ u := by simp
        rw [add_comm, ← h]
        exact (map_ne_zero (starRingEnd ℂ)).mpr hu
      rw [show (1 : ℂ) + (starRingEnd ℂ u)⁻¹ = (starRingEnd ℂ u + 1) / starRingEnd ℂ u by
        field_simp [hcne]]
      exact div_ne_zero h1c hcne
    rw [fsMobiusThird_stereographic h1inv]
    congr 1
    unfold fsMobiusPos fsMobiusNeg
    rw [hinv_eq]
    have hcne : starRingEnd ℂ u ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu0
    have h1c : starRingEnd ℂ u + 1 ≠ 0 := by
      have h : starRingEnd ℂ (1 + u) = 1 + starRingEnd ℂ u := by simp
      rw [add_comm, ← h]; exact (map_ne_zero (starRingEnd ℂ)).mpr hu
    field_simp [hcne, h1c]

lemma fsMobiusThird_latitude_lt_four_fifths_of_neg_re {w : ℂ} (hw : w.re < 0) :
    splitSphere.latitude (fsMobiusThird (splitSphere.stereographic w)) < 4 / 5 := by
  by_cases h1w : 1 + w = 0
  · have hw_eq : w = -1 := by linear_combination h1w
    subst hw_eq
    have hlat : splitSphere.latitude (fsMobiusThird (splitSphere.stereographic (-1))) = -1 := by
      have hval : splitSphere.equiv (splitSphere.stereographic (-1)).val = (-1, 0) := by
        simp only [OrthogonalSplit.val_stereographic, ContinuousLinearEquiv.apply_symm_apply]
        norm_num
      simp only [OrthogonalSplit.latitude, fsMobiusThird, Function.comp_apply, fsSphereScale,
        sphereIsometry, fsMobiusIso_split, hval, ContinuousLinearEquiv.apply_symm_apply]
      norm_num
    rw [hlat]; norm_num
  · rw [fsMobiusThird_stereographic h1w, OrthogonalSplit.latitude_stereographic]
    have hgt : (1 / 3 : ℝ) ^ 2 < ‖fsMobiusPos w‖ ^ 2 := by
      unfold fsMobiusPos
      rw [show (Complex.I / 3) * (1 - w) / (1 + w) = (Complex.I / 3) * ((1 - w) * (1 + w)⁻¹) by ring,
        norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, mul_pow, div_pow, one_pow]
      have hlt : ‖1 + w‖ ^ 2 < ‖1 - w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        nlinarith
      have hpos : 0 < ‖1 + w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1w)
      have hratio : 1 < ‖(1 - w) * (1 + w)⁻¹‖ ^ 2 := by
        rw [norm_mul, norm_inv, mul_pow, inv_pow, ← div_eq_mul_inv, one_lt_div hpos]
        exact hlt
      nlinarith
    have hden : 0 < 1 + ‖fsMobiusPos w‖ ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith

lemma fsMobiusThird_positive_real {t : ℝ} (ht : 0 < t) :
    fsMobiusThird (splitSphere.stereographic (t : ℂ)) =
      splitSphere.stereographic (toComplex 0 ((1 - t) / (3 * (1 + t)))) := by
  have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr; linarith
  rw [fsMobiusThird_stereographic h1t]
  congr 1
  unfold fsMobiusPos
  have ht1 : (1 : ℝ) + t ≠ 0 := by linarith
  have hreal : (Complex.I / 3) * ((1 : ℂ) - (t : ℂ)) / ((1 : ℂ) + (t : ℂ)) =
      (Complex.I / 3) * (((1 - t) / (1 + t) : ℝ) : ℂ) := by
    push_cast; field_simp [h1t]
  rw [hreal]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, toComplex_re]; ring
  · simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, toComplex_im]
    field_simp [ht1]; ring

end MobiusSphereMap

/-! ## Section 2 — Teardrop-Aligned `SlitCompactification` (`fs_exists_teardropSlit`) -/

section TeardropSlitCompact

/-- The open southern cap `{x : modelSphere | splitSphere.latitude x < 4/5}`, which is
`splitSphere.reflect.stereographic '' ball 0 3` (open, preconnected, and disjoint from the
closed teardrop ball `splitSphere.stereographic '' closedBall 0 (1/3)`). -/
def fsSouthCap : Set modelSphere :=
  {x : modelSphere | splitSphere.latitude x < 4 / 5}

lemma isOpen_fsSouthCap : IsOpen fsSouthCap :=
  isOpen_lt (continuous_iff_continuousAt.mpr fun x => (splitSphere.smoothAt_latitude x).continuousAt)
    continuous_const

lemma fsSouthCap_eq_reflect_ball :
    fsSouthCap = splitSphere.reflect.stereographic '' ball (0 : ℂ) 3 := by
  ext x
  constructor
  · intro hx
    have hne : x ≠ splitSphere.pole := by
      rintro rfl; simp [fsSouthCap] at hx; norm_num at hx
    have hne' : x ≠ splitSphere.reflect.reflect.pole := by rwa [OrthogonalSplit.reflect_reflect]
    refine ⟨splitSphere.reflect.projection x, ?_, splitSphere.reflect.stereographic_projection hne'⟩
    rw [mem_ball_zero_iff]
    have hsq := splitSphere.reflect.projection_norm_sq hne'
    have hlat : splitSphere.reflect.latitude x = -splitSphere.latitude x := rfl
    rw [hlat] at hsq
    have hpos : 0 < 1 - splitSphere.latitude x := by
      change splitSphere.latitude x < 4 / 5 at hx; linarith
    have hlt9 : ‖splitSphere.reflect.projection x‖ ^ 2 < 9 := by
      have : 2 / (1 + -splitSphere.latitude x) < 10 := by
        rw [div_lt_iff₀ (by linarith : 0 < 1 + -splitSphere.latitude x)]
        change splitSphere.latitude x < 4 / 5 at hx; linarith
      linarith
    nlinarith [norm_nonneg (splitSphere.reflect.projection x)]
  · rintro ⟨v, hv, rfl⟩
    change splitSphere.latitude (splitSphere.reflect.stereographic v) < 4 / 5
    have hlat : splitSphere.latitude (splitSphere.reflect.stereographic v) =
        -(1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
      have h := splitSphere.reflect.latitude_stereographic v
      change -splitSphere.latitude (splitSphere.reflect.stereographic v) = _ at h
      rw [neg_div]; linarith
    rw [hlat]
    have hv3 : ‖v‖ < 3 := mem_ball_zero_iff.mp hv
    have hden : 0 < 1 + ‖v‖ ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith [norm_nonneg v]

lemma isPreconnected_fsSouthCap : IsPreconnected fsSouthCap := by
  rw [fsSouthCap_eq_reflect_ball]
  exact (convex_ball (0 : ℂ) 3).isPreconnected.image _
    (splitSphere.reflect.diffeoOn_stereographic.cont.mono (subset_univ _))

lemma reflect_stereographic_closedDisk2_sub_fsSouthCap :
    MapsTo splitSphere.reflect.stereographic (closedDisk 2) fsSouthCap := by
  intro z hz
  rw [fsSouthCap_eq_reflect_ball]
  exact mem_image_of_mem _ (mem_ball_zero_iff.mpr ((closedDisk_mem.mp hz).trans_lt (by norm_num)))

lemma stereographic_closedBall_third_disj_fsSouthCap {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) :
    splitSphere.stereographic w ∉ fsSouthCap := by
  change ¬ splitSphere.latitude (splitSphere.stereographic w) < 4 / 5
  rw [OrthogonalSplit.latitude_stereographic, not_lt]
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [norm_nonneg w]

lemma circleParam_re_neg_of_punctureDisk {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ((diskInTorus z).1.val).re < 0 := by
  have hb := (punctureDisk_coordinate_bounds hz).1
  change (circleParam (punctureDisk.parametrize z).re).val.re < 0
  rw [circleParam_val, Complex.exp_ofReal_mul_I_re]
  have hlo : Real.pi / 2 < 2 * Real.pi * (punctureDisk.parametrize z).re := by
    nlinarith [Real.pi_pos, hb.1]
  have hhi : 2 * Real.pi * (punctureDisk.parametrize z).re < Real.pi + Real.pi / 2 := by
    nlinarith [Real.pi_pos, hb.2]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi

lemma orientationSign_fsSphereScale {c : ℝ} (hc : 0 < c) (y : modelSphere) :
    orientationSign modelOrientation modelOrientation (fsSphereScale c hc) y = 1 := by
  have hd := isDiffeomorphism_fsSphereScale hc
  rw [orientationSign_constant_on _ _ preconnected_modelSphere (fun x _ => hd.localDiffeoAt x)
    (mem_univ y) (mem_univ (splitSphere.stereographic 0))]
  have hcomp : fsSphereScale c hc ∘ splitSphere.stereographic =
      splitSphere.stereographic ∘ (fun v : ℂ => c • v) := by
    funext v; exact fsSphereScale_stereographic hc v
  have hsm_ld : LocalDiffeoAt (fun v : ℂ => c • v) 0 := by
    let hcle : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun v => c • v
        invFun := fun v => c⁻¹ • v
        map_add' := fun x y => smul_add c x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        left_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        right_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        continuous_toFun := continuous_const_smul c
        continuous_invFun := continuous_const_smul c⁻¹ }
    exact LocalDiffeoAt.lin hcle 0
  have hL : orientationSign (.std ℂ) modelOrientation (fsSphereScale c hc ∘ splitSphere.stereographic) 0 =
      orientationSign (.std ℂ) modelOrientation splitSphere.stereographic 0 *
        orientationSign modelOrientation modelOrientation (fsSphereScale c hc) (splitSphere.stereographic 0) :=
    orientationSign_join (.std ℂ) modelOrientation modelOrientation
      (splitSphere.inverseGerms_stereographic 0).localDiffeoAt (hd.localDiffeoAt _)
  have hR : orientationSign (.std ℂ) modelOrientation (splitSphere.stereographic ∘ (fun v : ℂ => c • v)) 0 =
      orientationSign (.std ℂ) (.std ℂ) (fun v : ℂ => c • v) 0 *
        orientationSign (.std ℂ) modelOrientation splitSphere.stereographic 0 := by
    simpa [smul_zero] using orientationSign_join (.std ℂ) (.std ℂ) modelOrientation hsm_ld
      (by simpa [smul_zero] using (splitSphere.inverseGerms_stereographic 0).localDiffeoAt)
  have hst : orientationSign (.std ℂ) modelOrientation splitSphere.stereographic 0 = 1 :=
    splitSphere.orientationSign_stereographic 0
  have hlin : orientationSign (.std ℂ) (.std ℂ) (fun v : ℂ => c • v) 0 = 1 := by
    rw [orientationSign_read _ hsm_ld]
    change detSign (differential (fun v : ℂ => c • v) 0) = 1
    have hdiff : differential (fun v : ℂ => c • v) 0 = c • (1 : ℂ →L[ℝ] ℂ) := by
      ext v
      rw [differential_eq_fderiv]
      have hf : HasFDerivAt (fun w : ℂ => c • w) (c • (1 : ℂ →L[ℝ] ℂ)) 0 :=
        (hasFDerivAt_id 0).const_smul c
      rw [hf.fderiv]
    rw [hdiff]
    exact detSign_plus (by
      unfold ContinuousLinearMap.det
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      simp [Complex.finrank_real_complex]
      positivity)
  rw [hcomp] at hL
  rw [hL, hst, one_mul] at hR
  rw [hR, hlin, one_mul]

lemma orientationSign_fsMobiusIso (y : modelSphere) :
    orientationSign modelOrientation modelOrientation (sphereIsometry fsMobiusIso) y = 1 := by
  rw [modelOrientation, orientationSign_sphereIsometry]
  apply detSign_plus
  change 0 < (fsMobiusIso.toLinearEquiv : euclidean 3 →ₗ[ℝ] euclidean 3).det
  let bPair : Module.Basis (Fin 2 ⊕ Unit) ℝ (ℂ × ℝ) :=
    Complex.basisOneI.prod (Module.Basis.singleton Unit ℝ)
  have hdet_eq : (fsMobiusIso.toLinearEquiv : euclidean 3 →ₗ[ℝ] euclidean 3).det =
      LinearMap.det fsRotPairLM := by
    have hconj : (fsMobiusIso.toLinearEquiv : euclidean 3 →ₗ[ℝ] euclidean 3) =
        (splitSphere.equiv.symm.toLinearEquiv : (ℂ × ℝ) →ₗ[ℝ] euclidean 3).comp
          (fsRotPairLM.comp
            (splitSphere.equiv.symm.toLinearEquiv.symm : euclidean 3 →ₗ[ℝ] (ℂ × ℝ))) := by
      apply LinearMap.ext; intro x; rfl
    rw [hconj, LinearMap.det_conj]
  rw [hdet_eq, ← LinearMap.det_toMatrix bPair]
  have heq : LinearMap.toMatrix bPair bPair fsRotPairLM =
      Matrix.of (fun i j : Fin 2 ⊕ Unit =>
        match i, j with
        | .inl 0, .inl 1 => (1 : ℝ)
        | .inl 1, .inr () => 1
        | .inr (), .inl 0 => 1
        | _, _ => 0) := by
    ext i j
    rcases i with i | u <;> rcases j with j | v
    · fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, bPair, fsRotPairLM]
    · cases v; fin_cases i <;>
        simp [LinearMap.toMatrix_apply, bPair, fsRotPairLM]
    · cases u; fin_cases j <;>
        simp [LinearMap.toMatrix_apply, bPair, fsRotPairLM]
    · cases u; cases v
      simp [LinearMap.toMatrix_apply, bPair, fsRotPairLM]
  rw [heq]
  have hfin3 : (Matrix.of (fun i j : Fin 2 ⊕ Unit =>
        match i, j with
        | .inl 0, .inl 1 => (1 : ℝ)
        | .inl 1, .inr () => 1
        | .inr (), .inl 0 => 1
        | _, _ => 0)).det = 1 := by
    let e : Fin 3 ≃ Fin 2 ⊕ Unit :=
      { toFun := fun k => match k with | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr ()
        invFun := fun s => match s with | .inl 0 => 0 | .inl 1 => 1 | .inr () => 2
        left_inv := fun k => by fin_cases k <;> rfl
        right_inv := fun s => by
          rcases s with s | u
          · fin_cases s <;> rfl
          · cases u; rfl }
    rw [← Matrix.det_reindex_self e.symm]
    rw [Matrix.det_fin_three]
    norm_num [e]
  linarith

/-- **Teardrop-Aligned `SlitCompactification` (`fs_exists_teardropSlit`)**:
Produces a `SlitCompactification` `l` whose:
- `l.positiveSide =ᶠ[𝓝 0] fsMobiusPos` (with `l.positiveSide 0 = (1/3) • I`),
- `l.negativeSide =ᶠ[𝓝 0] fsMobiusNeg` (with `l.negativeSide 0 = -(1/3) • I`),
- for EVERY `v : unitCircle`, `v ≠ 1`, `l.chart (1, v)` lies strictly on the open imaginary
  segment `{z : ℂ | z.re = 0 ∧ -1/3 < z.im ∧ z.im < 1/3}`! -/
theorem fs_exists_teardropSlit :
    ∃ (l : SlitCompactification) (r : ℝ → ℝ),
      (∀ x ∈ Ioo (0 : ℝ) 1, IncreasingAt r x ∧ 0 < r x) ∧
      r =ᶠ[𝓝 (0 : ℝ)] id ∧
      r =ᶠ[𝓝 (1 : ℝ)] (fun x => (1 - x)⁻¹) ∧
      l.positiveSide =ᶠ[𝓝 (0 : ℂ)] fsMobiusPos ∧
      l.negativeSide =ᶠ[𝓝 (0 : ℂ)] fsMobiusNeg ∧
      (∀ v : unitCircle, v ≠ 1 →
        l.chart (1, v) = toComplex 0 ((1 - r (argumentLift 0 v)) / (3 * (1 + r (argumentLift 0 v))))) ∧
      (∀ v : unitCircle, v ≠ 1 →
        (l.chart (1, v)).re = 0 ∧ -1 / 3 < (l.chart (1, v)).im ∧ (l.chart (1, v)).im < 1 / 3) := by
  obtain ⟨r, hm, hr0, hr1⟩ := exists_radial_blowup_profile
  let j₀ : twoTorus → modelSphere := radialSphereChart r
  have ha : ∀ {v : unitCircle}, v ≠ 1 → argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := by
    intro v hv
    have hv' : v ≠ circleParam 0 := by simpa using hv
    simpa using argumentLift_gt hv'
  have hj₀_chart : DiffeoOn j₀ torusSlitᶜ := by
    have hb : DiffeoOn (Prod.map (id : unitCircle → unitCircle) (r ∘ argumentLift 0)) torusSlitᶜ := by
      refine ⟨fun x hx => LocalDiffeoAt.prodMap (LocalDiffeoAt.id _)
          ((localDiffeoAt_argumentLift (by simpa [torusSlit] using hx)).join
            (hm _ (ha hx)).1.localDiffeoAt), ?_⟩
      intro x hx y hy hEq
      have h1 := congrArg Prod.fst hEq
      exact Prod.ext h1 (by
        rw [← circleParam_argumentLift (a := 0) (z := x.2),
            ← circleParam_argumentLift (a := 0) (z := y.2),
            (IncreasingAt.diffeoOn (convex_Ioo _ _) (fun _ h => (hm _ h).1)).injOn
              (ha hx) (ha hy) (congrArg Prod.snd hEq)])
    exact hb.join ((diffeoOn_fromPolar ℂ).join splitSphere.diffeoOn_stereographic (mapsTo_univ ..))
      (fun _ hx => (hm _ (ha hx)).2)
  have hj₀_avoids : ∀ x ∈ torusSlitᶜ, j₀ x ≠ splitSphere.pole ∧ j₀ x ≠ splitSphere.reflect.pole := by
    intro x hx
    have hpos := (hm _ (ha hx)).2
    have ht := norm_fromPolar (q := (x.1, r (argumentLift 0 x.2))) hpos.le
    rw [← splitSphere.zero_stereographic]
    exact ⟨fun h => norm_pos_iff.mp (ht.symm ▸ hpos) (splitSphere.stereographic_inj h),
      splitSphere.stereographic_ne _⟩
  have hj₀_posEnd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : unitCircle, 0 < t →
      j₀ (cylinderParam (u, t)) = splitSphere.stereographic (t • u.val) := by
    filter_upwards [hr0, eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t e p u h
    simp [j₀, radialSphereChart, cylinderParam, fromPolar,
      argumentLift_circleParam (show t ∈ Ico (0 : ℝ) (0 + 1) by simpa using And.intro h.le p), e]
  have hj₀_negEnd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u : unitCircle, t < 0 →
      j₀ (cylinderParam (u, t)) = splitSphere.reflect.stereographic (-t • u.val) := by
    have s : Tendsto (fun t => 1 + t) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add 1
    filter_upwards [s.eventually hr1, eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t e p u h
    have e' : argumentLift 0 (circleParam t) = 1 + t := by
      rw [← one_mul (circleParam t), ← circleParam_one, ← circleParam_add,
        argumentLift_circleParam ⟨by linarith, by linarith⟩]
    have g : -t • u.val ≠ 0 := smul_ne_zero (neg_ne_zero.mpr h.ne) (unitSphere.ne _)
    rw [← splitSphere.reflect.reflect_stereographic g, inversion_smul]
    simp [j₀, radialSphereChart, cylinderParam, fromPolar, e', e, sphereInversion]
  let j₁ : twoTorus → modelSphere := fsMobiusThird ∘ j₀
  have hj₁_dif : DiffeoOn j₁ torusSlitᶜ :=
    hj₀_chart.join (isDiffeomorphism_fsMobiusThird.diffeoOn univ) (mapsTo_univ ..)
  have hj₁_disk_maps : MapsTo (j₁ ∘ diskInTorus) (closedDisk 2) fsSouthCap := by
    intro z hz
    have hne : (diskInTorus z).2 ≠ 1 := (diskInTorus_avoids_axes (closedDisk_mem.mp hz)).2
    have hpos := (hm _ (ha hne)).2
    have hre : (fromPolar ((diskInTorus z).1, r (argumentLift 0 (diskInTorus z).2))).re < 0 := by
      change (r (argumentLift 0 (diskInTorus z).2) • (diskInTorus z).1.val).re < 0
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_neg_of_pos_of_neg hpos (circleParam_re_neg_of_punctureDisk (closedDisk_mem.mp hz))
    exact fsMobiusThird_latitude_lt_four_fifths_of_neg_re hre
  have hf_dif : DiffeoOn (j₁ ∘ diskInTorus) (closedDisk 2) :=
    diffeoOn_diskInTorus.join hj₁_dif (fun _ hz => (diskInTorus_avoids_axes (closedDisk_mem.mp hz)).2)
  have hg_dif : DiffeoOn splitSphere.reflect.stereographic (closedDisk 2) :=
    splitSphere.reflect.diffeoOn_stereographic.mono (subset_univ _)
  have hsign_j0 : orientationSign (.std ℂ) modelOrientation (j₀ ∘ diskInTorus) 0 = -1 := by
    let F : ℂ → ℂ := fun z =>
      r ((1 / 2 : ℝ) + z.im / 64) • (circleParam ((1 / 2 : ℝ) + z.re / 64)).val
    have hev : (j₀ ∘ diskInTorus) =ᶠ[𝓝 (0 : ℂ)] (splitSphere.stereographic ∘ F) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 2 by norm_num)] with z hz
      have hbd := (punctureDisk_coordinate_bounds (mem_ball_zero_iff.mp hz).le).2
      have hre_p : (punctureDisk.parametrize z).re = (1 / 2 : ℝ) + z.re / 64 := by
        simp [ScaledDisk.parametrize]; ring
      have him_p : (punctureDisk.parametrize z).im = (1 / 2 : ℝ) + z.im / 64 := by
        simp [ScaledDisk.parametrize]; ring
      have harg : argumentLift 0 (circleParam ((1 / 2 : ℝ) + z.im / 64)) = (1 / 2 : ℝ) + z.im / 64 :=
        argumentLift_circleParam ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
      simp only [Function.comp_apply, j₀, radialSphereChart, diskInTorus, torusParam, fromPolar,
        Prod.map_apply, id_eq, hre_p, him_p, harg, F]
    rw [orientationSign_congrNear (.std ℂ) modelOrientation hev]
    have ⟨hr_inc, hr_val_pos⟩ := hm (1 / 2) (by norm_num)
    let r' : ℝ := fderiv ℝ r (1 / 2) 1
    have hr_deriv_pos : 0 < r' := by
      have hd := hr_inc.2
      rw [differential_eq_fderiv] at hd
      exact hd
    have hr_hasD : HasDerivAt r r' (1 / 2) :=
      (hr_inc.1.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    have hc_half : (circleParam (1 / 2)).val = (-1 : ℂ) := by
      rw [circleParam_val]
      have : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    let a₁ : ℝ := -(r' / 64)
    let a₂ : ℝ := -(Real.pi / 32 * r (1 / 2))
    let L : ℂ →L[ℝ] ℂ :=
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        (((a₁ • Complex.imCLM).prod (a₂ • Complex.reCLM)))
    have hF_fd : HasFDerivAt F L 0 := by
      have h1 : HasFDerivAt (fun z : ℂ => r ((1 / 2 : ℝ) + z.im / 64))
          ((r' / 64) • Complex.imCLM) 0 := by
        have hin : HasFDerivAt (fun z : ℂ => (1 / 2 : ℝ) + z.im / 64)
            ((1 / 64 : ℝ) • Complex.imCLM) 0 := by
          have h := (hasFDerivAt_const (1 / 2 : ℝ) (0 : ℂ)).add
            (Complex.imCLM.hasFDerivAt.const_smul (1 / 64 : ℝ))
          rw [zero_add] at h
          refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
          change (1 / 2 : ℝ) + z.im / 64 = (1 / 2 : ℝ) + (1 / 64 : ℝ) * z.im; ring
        have h0 : (1 / 2 : ℝ) + (0 : ℂ).im / 64 = 1 / 2 := by simp
        have hcomp : HasFDerivAt (fun z : ℂ => r ((1 / 2 : ℝ) + z.im / 64))
            (r' • ((1 / 64 : ℝ) • Complex.imCLM)) 0 :=
          (h0 ▸ hr_hasD).comp_hasFDerivAt (0 : ℂ) hin
        rw [smul_smul] at hcomp
        simpa [div_eq_mul_inv] using hcomp
      have h2 : HasFDerivAt (fun z : ℂ => (circleParam ((1 / 2 : ℝ) + z.re / 64)).val)
          (((-((Real.pi / 32 : ℝ) : ℂ) * Complex.I)) • Complex.ofRealCLM.comp Complex.reCLM) 0 := by
        have hin : HasFDerivAt (fun z : ℂ => (1 / 2 : ℝ) + z.re / 64)
            ((1 / 64 : ℝ) • Complex.reCLM) 0 := by
          have h := (hasFDerivAt_const (1 / 2 : ℝ) (0 : ℂ)).add
            (Complex.reCLM.hasFDerivAt.const_smul (1 / 64 : ℝ))
          rw [zero_add] at h
          refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
          change (1 / 2 : ℝ) + z.re / 64 = (1 / 2 : ℝ) + (1 / 64 : ℝ) * z.re; ring
        have h0 : (1 / 2 : ℝ) + (0 : ℂ).re / 64 = 1 / 2 := by simp
        have hcomp := (der_circleParam ((1 / 2 : ℝ) + (0 : ℂ).re / 64)).hasFDerivAt.comp (0 : ℂ) hin
        refine hcomp.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply, h0, hc_half,
          Complex.real_smul, smul_eq_mul]
        push_cast; ring
      have hsm := h1.smul h2
      convert hsm using 1
      apply ContinuousLinearMap.ext; intro z
      have h0im : (1 / 2 : ℝ) + (0 : ℂ).im / 64 = 1 / 2 := by simp
      have h0re : (1 / 2 : ℝ) + (0 : ℂ).re / 64 = 1 / 2 := by simp
      apply Complex.ext
      · simp only [L, a₁, a₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, Complex.imCLM_apply,
          Complex.reCLM_apply, Complex.ofRealCLM_apply, h0im, h0re, hc_half, smul_eq_mul]
        simp [Complex.real_smul]
      · simp only [L, a₁, a₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, Complex.imCLM_apply,
          Complex.reCLM_apply, Complex.ofRealCLM_apply, h0im, h0re, hc_half, smul_eq_mul]
        simp [Complex.real_smul]; ring
    have hL_det : L.det < 0 := by
      unfold ContinuousLinearMap.det
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 0 = 0 := by
        simp [LinearMap.toMatrix_apply, L]
      have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 1 = 0 := by
        simp [LinearMap.toMatrix_apply, L]
      have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 0 1 = a₁ := by
        simp [LinearMap.toMatrix_apply, L]
      have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap 1 0 = a₂ := by
        simp [LinearMap.toMatrix_apply, L]
      rw [h00, h11, h01, h10]
      have hprod : 0 < a₁ * a₂ := by
        dsimp only [a₁, a₂]
        have : 0 < Real.pi := Real.pi_pos
        nlinarith [mul_pos hr_deriv_pos hr_val_pos, mul_pos this hr_val_pos]
      linarith
    have hF_ld : LocalDiffeoAt F 0 := by
      have hF_eq : (splitSphere.projection ∘ (j₀ ∘ diskInTorus)) =ᶠ[𝓝 (0 : ℂ)] F :=
        hev.mono fun z hz => by
          rw [Function.comp_apply, hz, Function.comp_apply, splitSphere.projection_stereographic]
      have hdj : LocalDiffeoAt (j₀ ∘ diskInTorus) 0 :=
        (localDiffeoAt_diskInTorus 0).join
          (hj₀_chart.localDiffeoAt _ (diskInTorus_avoids_axes (by simp)).2)
      exact (hdj.join (splitSphere.localDiffeoAt_projection
        (hj₀_avoids _ (diskInTorus_avoids_axes (by simp)).2).2)).congrNear hF_eq.symm
    rw [orientationSign_join (.std ℂ) (.std ℂ) modelOrientation hF_ld
      (splitSphere.inverseGerms_stereographic _).localDiffeoAt,
      modelOrientation, splitSphere.orientationSign_stereographic, mul_one,
      orientationSign_read _ hF_ld]
    change detSign (differential F 0) = -1
    rw [differential_eq_fderiv, hF_fd.fderiv]
    exact detSign_minus hL_det
  have hsign_eq :
      modelOrientation.frameSign ((j₁ ∘ diskInTorus) 0) (differential (j₁ ∘ diskInTorus) 0) =
      modelOrientation.frameSign (splitSphere.reflect.stereographic 0)
        (differential splitSphere.reflect.stereographic 0) := by
    have hm0 : (0 : ℂ) ∈ closedDisk 2 := by simp
    rw [← orientationSign_read _ (hf_dif.localDiffeoAt 0 hm0),
      ← orientationSign_read _ (hg_dif.localDiffeoAt 0 hm0),
      modelOrientation, splitSphere.orientationSign_reflect_stereographic]
    have hdj0 : LocalDiffeoAt (j₀ ∘ diskInTorus) 0 :=
      (localDiffeoAt_diskInTorus 0).join
        (hj₀_chart.localDiffeoAt _ (diskInTorus_avoids_axes (by simp)).2)
    have hdiso : LocalDiffeoAt (sphereIsometry fsMobiusIso) ((j₀ ∘ diskInTorus) 0) :=
      (inverseGerms_sphereIsometry fsMobiusIso _).localDiffeoAt
    have hdsc : LocalDiffeoAt (fsSphereScale (1 / 3) (by norm_num))
        (sphereIsometry fsMobiusIso ((j₀ ∘ diskInTorus) 0)) :=
      (isDiffeomorphism_fsSphereScale (by norm_num)).localDiffeoAt _
    change orientationSign (.std ℂ) modelOrientation
      (fsSphereScale (1 / 3) (by norm_num) ∘ (sphereIsometry fsMobiusIso ∘ (j₀ ∘ diskInTorus))) 0 = -1
    rw [orientationSign_join (.std ℂ) modelOrientation modelOrientation (hdj0.join hdiso) hdsc,
      orientationSign_join (.std ℂ) modelOrientation modelOrientation hdj0 hdiso,
      hsign_j0, orientationSign_fsMobiusIso, orientationSign_fsSphereScale]
    simp
  obtain ⟨e, he_iso, _, he_eq⟩ := move_starConvex (isCompact_closedDisk 2)
    ((convex_closedBall (0 : ℂ) 2).starConvex (by simp : (0 : ℂ) ∈ closedDisk 2))
    (by simp : (0 : ℂ) ∈ closedDisk 2)
    hf_dif hg_dif isPreconnected_fsSouthCap
    (isOpen_fsSouthCap.mem_nhdsSet.mpr Subset.rfl)
    hj₁_disk_maps reflect_stereographic_closedDisk2_sub_fsSouthCap modelOrientation hsign_eq
  let d : modelSphere → modelSphere := (⇑e) ∘ fsMobiusThird
  have hd_dif : IsDiffeomorphism d := isDiffeomorphism_fsMobiusThird.join he_iso.diffeo
  have he_on : EqOn (d ∘ j₀ ∘ diskInTorus) splitSphere.reflect.stereographic (closedDisk 2) :=
    fun _ p => (he_eq.filter_mono (nhds_le_nhdsSet p)).eq_of_nhds
  have hrad {x} (p : x ∈ slitDomain) :
      d (j₀ x) ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d (j₀ x))‖ < 2 := by
    apply projection_bound_off_reflected_disk (r := 1 / 2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    have u := closedDisk_mem.mp m
    have g := hd_dif.bijective.1 ((he_on (closedDisk_mem.mpr (u.trans (by norm_num)))).trans t)
    exact p.1 ⟨_, m, hj₀_chart.injOn ((diskInTorus_avoids_axes (u.trans (by norm_num))).2) p.2 g⟩
  have atPole (w : modelSphere) (g : ∀ x ∈ torusSlitᶜ, j₀ x ≠ w) :
      d w ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d w)‖ < 1 / 2 := by
    apply projection_bound_off_reflected_disk (r := 2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    exact g _ ((diskInTorus_avoids_axes (closedDisk_mem.mp m)).2)
      (hd_dif.bijective.1 ((he_on m).trans t))
  have haPole := atPole _ (fun x i => (hj₀_avoids x i).1)
  have hbPole := atPole (splitSphere.reflect.stereographic 0)
    (fun x i t => (hj₀_avoids x i).2 (t.trans splitSphere.reflect.zero_stereographic))
  let f := splitSphere.projection ∘ d
  have hfinj {x y} (u : d x ≠ splitSphere.reflect.pole) (v : d y ≠ splitSphere.reflect.pole)
      (g : f x = f y) : x = y :=
    hd_dif.bijective.1 ((splitSphere.stereographic_projection u).symm.trans
      ((congrArg splitSphere.stereographic g).trans (splitSphere.stereographic_projection v)))
  have hfld {x} (u : d x ≠ splitSphere.reflect.pole) : LocalDiffeoAt f x :=
    (hd_dif.localDiffeoAt _).join (splitSphere.localDiffeoAt_projection u)
  rw [← splitSphere.zero_stereographic] at haPole
  let l : SlitCompactification :=
    { chart := f ∘ j₀
      positiveSide := f ∘ splitSphere.stereographic
      negativeSide := f ∘ splitSphere.reflect.stereographic
      positiveSmooth := (splitSphere.inverseGerms_stereographic _).localDiffeoAt.join (hfld haPole.1)
      negativeSmooth := (splitSphere.reflect.inverseGerms_stereographic _).localDiffeoAt.join (hfld hbPole.1)
      distinct := fun g => splitSphere.stereographic_ne _
        ((hfinj haPole.1 hbPole.1 g).trans splitSphere.reflect.zero_stereographic)
      contained := ⟨haPole.2, hbPole.2⟩
      embedding := ⟨fun x p => (hj₀_chart.localDiffeoAt x p.2).join (hfld (hrad p).1),
        fun x p y q b => hj₀_chart.injOn p.2 q.2 (hfinj (hrad p).1 (hrad q).1 b)⟩
      mapsTo := fun x p => ⟨(hrad p).2,
        fun g => (hj₀_avoids _ p.2).1 ((hfinj (hrad p).1 haPole.1 g).trans splitSphere.zero_stereographic),
        fun g => (hj₀_avoids _ p.2).2 ((hfinj (hrad p).1 hbPole.1 g).trans splitSphere.reflect.zero_stereographic)⟩
      center := fun x p => by
        have n := closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus p)
        exact (congrArg splitSphere.projection (he_on (closedDisk_mem.mpr p.2.le))).trans
          (by rw [← splitSphere.reflect.reflect_stereographic n, splitSphere.reflect_reflect]
              exact splitSphere.projection_stereographic _)
      positive_eq := hj₀_posEnd.mono fun _ i u t => congrArg f (i u t)
      negative_eq := hj₀_negEnd.mono fun _ i u t => congrArg f (i u t) }
  have he_germ := he_iso.germ
  have hpos_germ : l.positiveSide =ᶠ[𝓝 (0 : ℂ)] fsMobiusPos := by
    have h0_mem : fsMobiusThird (splitSphere.stereographic 0) ∈ fsSouthCapᶜ := by
      rw [fsMobiusThird_stereographic (by norm_num)]
      apply stereographic_closedBall_third_disj_fsSouthCap
      unfold fsMobiusPos
      simp [Complex.norm_I]
    have hcont : ContinuousAt (fun u : ℂ => fsMobiusThird (splitSphere.stereographic u)) 0 :=
      ((splitSphere.inverseGerms_stereographic 0).localDiffeoAt.join
        (isDiffeomorphism_fsMobiusThird.localDiffeoAt _)).smoothAt.continuousAt
    have hev_e : ∀ᶠ u in 𝓝 (0 : ℂ),
        e (fsMobiusThird (splitSphere.stereographic u)) = fsMobiusThird (splitSphere.stereographic u) :=
      hcont.eventually (he_germ.filter_mono (nhds_le_nhdsSet h0_mem))
    have hev_ne : ∀ᶠ u in 𝓝 (0 : ℂ), (1 : ℂ) + u ≠ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with u hu h0
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have : u = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hu1; linarith
    filter_upwards [hev_e, hev_ne] with u hue hne
    change splitSphere.projection (e (fsMobiusThird (splitSphere.stereographic u))) = fsMobiusPos u
    rw [hue, fsMobiusThird_stereographic hne, splitSphere.projection_stereographic]
  have hneg_germ : l.negativeSide =ᶠ[𝓝 (0 : ℂ)] fsMobiusNeg := by
    have h0_mem : fsMobiusThird (splitSphere.reflect.stereographic 0) ∈ fsSouthCapᶜ := by
      rw [fsMobiusThird_reflect_stereographic (by norm_num)]
      apply stereographic_closedBall_third_disj_fsSouthCap
      unfold fsMobiusNeg
      simp [Complex.norm_I]
    have hcont : ContinuousAt (fun u : ℂ => fsMobiusThird (splitSphere.reflect.stereographic u)) 0 :=
      ((splitSphere.reflect.inverseGerms_stereographic 0).localDiffeoAt.join
        (isDiffeomorphism_fsMobiusThird.localDiffeoAt _)).smoothAt.continuousAt
    have hev_e : ∀ᶠ u in 𝓝 (0 : ℂ),
        e (fsMobiusThird (splitSphere.reflect.stereographic u)) =
          fsMobiusThird (splitSphere.reflect.stereographic u) :=
      hcont.eventually (he_germ.filter_mono (nhds_le_nhdsSet h0_mem))
    have hev_ne : ∀ᶠ u in 𝓝 (0 : ℂ), (1 : ℂ) + u ≠ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with u hu h0
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      have : u = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hu1; linarith
    filter_upwards [hev_e, hev_ne] with u hue hne
    change splitSphere.projection (e (fsMobiusThird (splitSphere.reflect.stereographic u))) = fsMobiusNeg u
    rw [hue, fsMobiusThird_reflect_stereographic hne, splitSphere.projection_stereographic]
  have hseg_eq : ∀ v : unitCircle, v ≠ 1 →
      l.chart (1, v) = toComplex 0 ((1 - r (argumentLift 0 v)) / (3 * (1 + r (argumentLift 0 v)))) := by
    intro v hv
    set t : ℝ := r (argumentLift 0 v)
    have ht : 0 < t := (hm _ (ha hv)).2
    have hj0_v : j₀ (1, v) = splitSphere.stereographic (t : ℂ) := by
      simp [j₀, radialSphereChart, fromPolar, Complex.real_smul, t]
    have hm_v : fsMobiusThird (j₀ (1, v)) =
        splitSphere.stereographic (toComplex 0 ((1 - t) / (3 * (1 + t)))) := by
      rw [hj0_v]; exact fsMobiusThird_positive_real ht
    have hnorm_le : ‖toComplex 0 ((1 - t) / (3 * (1 + t)))‖ ≤ 1 / 3 := by
      have hsq : ‖toComplex 0 ((1 - t) / (3 * (1 + t)))‖ ^ 2 = ((1 - t) / (3 * (1 + t))) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re, toComplex_im]; ring
      have hden : 0 < (3 * (1 + t)) ^ 2 := by positivity
      have hlt : ((1 - t) / (3 * (1 + t))) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
        rw [div_pow, div_le_iff₀ hden]; nlinarith
      nlinarith [norm_nonneg (toComplex 0 ((1 - t) / (3 * (1 + t))))]
    have hfix : e (fsMobiusThird (j₀ (1, v))) = fsMobiusThird (j₀ (1, v)) :=
      he_iso.fixed_outside _ (hm_v ▸ stereographic_closedBall_third_disj_fsSouthCap hnorm_le)
    change splitSphere.projection (e (fsMobiusThird (j₀ (1, v)))) = _
    rw [hfix, hm_v, splitSphere.projection_stereographic]
  refine ⟨l, r, hm, hr0, hr1, hpos_germ, hneg_germ, hseg_eq, fun v hv => ?_⟩
  rw [hseg_eq v hv, toComplex_re, toComplex_im]
  have ht : 0 < r (argumentLift 0 v) := (hm _ (ha hv)).2
  have hden : 0 < 3 * (1 + r (argumentLift 0 v)) := by positivity
  exact ⟨rfl, (lt_div_iff₀ hden).mpr (by nlinarith), (div_lt_iff₀ hden).mpr (by nlinarith)⟩

end TeardropSlitCompact

#print axioms fs_exists_teardropSlit

end Poincare4DModern.Core
