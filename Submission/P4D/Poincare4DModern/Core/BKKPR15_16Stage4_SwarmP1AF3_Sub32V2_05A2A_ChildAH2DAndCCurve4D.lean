import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A1_ChildACollarEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module 05A2A: Radial Profile, Global `H_2D` Isotopy & Smooth 3-Leg `C`-Curve
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D`)

Pure 2D/4D `C^∞` Euclidean geometry building blocks for `ChildA` (`R2BChildAModelTaperData`):

1. **Section 1 — Smooth Strictly-Increasing Radial Profile (`childA_rhoRad`) & Isotopy Scale (`childA_tIso`)**:
   - `childA_rhoRad r_near c_Lam : ℝ → ℝ`: global `ContDiff ℝ ∞`, equals `id` on `(-∞, 9/16]`,
     equals `r_near + c_Lam * (r - 19/32)` on `[19/32, 25/32]` (hence `childA_rhoRad (19/32) = r_near`),
     equals `childA_lam c_Lam r` on `[27/32, 59/64]`, and has `deriv ≥ c_Lam > 0` EVERYWHERE on `[0, 1]`.
   - `childA_tIso c_Lam : ℝ → ℝ`: global `ContDiff ℝ ∞`, equals `1/2` on `(-∞, 25/32]`, equals
     `childA_lam c_Lam r` on `[27/32, 59/64]`, and takes values in `[1/2, 1]` on `[0, 61/64]`.
2. **Section 2 — Global `C^∞` 2D Isotopy Diffeomorphism (`childA_H2D`)**:
   - Bridges `rotAngle2D (φ + Real.pi) u` on `{‖u‖ ≤ 9/16}` and `(ρ_rad ‖u‖ / ‖u‖) • rotAngle2D (φ + Real.pi) u`
     on `{‖u‖ ≤ 25/32}` smoothly to `swarmPuncDiskDiffeo2D (childA_lam c_Lam ‖u‖ • rotAngle2D (φ + Real.pi) (u / ‖u‖))`
     on `{27/32 ≤ ‖u‖ ≤ 59/64}`, with exact norm `‖childA_H2D u‖ = childA_rhoRad r_near c_Lam ‖u‖`,
     bijective 2D `fderiv` at every `u` with `‖u‖ ≤ 29/32`, and global injectivity on `{‖u‖ ≤ 29/32}`!
3. **Section 3 — Exact `C^∞` 3-Leg `C`-Curve Path (`childA_cCurvePath`) & Normal Fiber Scale (`childA_sigmaProf`)**:
   - `childA_cCurvePath isB v0_s v1_s c₀ δ_t : ℝ → Euc 2`: global `ContDiff ℝ ∞`, constant
     `= r2bChildACentralVec isB δ_t` on `(-∞, 19/32]`, constant `= (v0_s, v1_s)` on `[25/32, ∞)`,
     lying LITERALLY inside `r2bChildACCurve2D isB v0_s v1_s c₀ δ_t` for ALL `r : ℝ`, with
     strictly negative second coordinate in Case A (`isB = false`) when `v1_s < 0, δ_t > 0`!
   - `childA_sigmaProf σ_tiny σ_hi : ℝ → ℝ`: smooth positive normal-fiber scale transitioning
     from `σ_tiny` on `(-∞, 25/32]` to `σ_hi` on `[27/32, ∞)`.
   - `childA_A_par`: global `C^∞` affine parallel-copy coordinate diffeomorphism `C_opp → M_opp`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Smooth Radial Profile `childA_rhoRad` & Isotopy Scale `childA_tIso` -/

section ChildARadialAndIso

private lemma childA_05a2a_hasDerivAt_smoothTrans_affine (a b r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.smoothTransition (a * (t - b)))
      (deriv Real.smoothTransition (a * (r - b)) * a) r := by
  have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (a * (r - b))).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => a * (t - b)) a r := by
    have := ((hasDerivAt_id r).sub_const b).const_mul a
    convert this using 1
    · funext t; rfl
    · ring
  simpa [Function.comp_def] using h1.comp r h2

/-- Smooth strictly-increasing radial profile `ρ_rad : ℝ → ℝ`:
- `= r` on `(-∞, 9/16]`,
- `= r_near + c_Lam * (r - 19/32)` on `[19/32, 25/32]` (hence `ρ_rad (19/32) = r_near`),
- `= 1 - c_Lam * (61/64 - r) = childA_lam c_Lam r` on `[27/32, 59/64]`. -/
def childA_rhoRad (r_near c_Lam r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (32 * (r - 9 / 16))) * r +
    Real.smoothTransition (32 * (r - 9 / 16)) * (r_near + c_Lam * (r - 19 / 32)) +
    Real.smoothTransition (16 * (r - 25 / 32)) * ((1 - r_near) - (23 / 64) * c_Lam)

lemma contDiff_childA_rhoRad (r_near c_Lam : ℝ) :
    ContDiff ℝ ∞ (childA_rhoRad r_near c_Lam) := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (32 * (r - 9 / 16))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (16 * (r - 25 / 32))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hlin : ContDiff ℝ ∞ (fun r : ℝ => r_near + c_Lam * (r - 19 / 32)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (((contDiff_const.sub h1).mul contDiff_id).add (h1.mul hlin)).add (h2.mul contDiff_const)

lemma childA_rhoRad_eq_id {r_near c_Lam r : ℝ} (hr : r ≤ 9 / 16) :
    childA_rhoRad r_near c_Lam r = r := by
  unfold childA_rhoRad
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 32 * (r - 9 / 16) ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (r - 25 / 32) ≤ 0)]
  ring

lemma childA_rhoRad_on_mid {r_near c_Lam r : ℝ} (hr0 : 19 / 32 ≤ r) (hr1 : r ≤ 25 / 32) :
    childA_rhoRad r_near c_Lam r = r_near + c_Lam * (r - 19 / 32) := by
  unfold childA_rhoRad
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 32 * (r - 9 / 16)),
    Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (r - 25 / 32) ≤ 0)]
  ring

lemma childA_rhoRad_at_19_32 (r_near c_Lam : ℝ) :
    childA_rhoRad r_near c_Lam (19 / 32) = r_near := by
  rw [childA_rhoRad_on_mid le_rfl (by norm_num)]; ring

lemma childA_rhoRad_eq_lam {r_near c_Lam r : ℝ} (hr0 : 27 / 32 ≤ r) (hr1 : r ≤ 59 / 64) :
    childA_rhoRad r_near c_Lam r = childA_lam c_Lam r := by
  rw [childA_lam_linear hr1]
  unfold childA_rhoRad
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 32 * (r - 9 / 16)),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * (r - 25 / 32))]
  ring

lemma deriv_childA_rhoRad_ge {r_near c_Lam r : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near) :
    c_Lam ≤ deriv (childA_rhoRad r_near c_Lam) r := by
  have hc_lt1 : c_Lam < 1 := by linarith
  have h1 := childA_05a2a_hasDerivAt_smoothTrans_affine 32 (9 / 16) r
  have h2 := childA_05a2a_hasDerivAt_smoothTrans_affine 16 (25 / 32) r
  have hlin : HasDerivAt (fun t : ℝ => r_near + c_Lam * (t - 19 / 32)) c_Lam r := by
    have := (((hasDerivAt_id r).sub_const (19 / 32 : ℝ)).const_mul c_Lam).const_add r_near
    convert this using 1
    · funext t; rfl
    · ring
  have hd : HasDerivAt (childA_rhoRad r_near c_Lam)
      (((0 - deriv Real.smoothTransition (32 * (r - 9 / 16)) * 32) * r +
          (1 - Real.smoothTransition (32 * (r - 9 / 16))) * 1) +
        (deriv Real.smoothTransition (32 * (r - 9 / 16)) * 32 * (r_near + c_Lam * (r - 19 / 32)) +
          Real.smoothTransition (32 * (r - 9 / 16)) * c_Lam) +
        (deriv Real.smoothTransition (16 * (r - 25 / 32)) * 16) * ((1 - r_near) - (23 / 64) * c_Lam)) r :=
    ((((hasDerivAt_const r (1 : ℝ)).sub h1).mul (hasDerivAt_id r)).add (h1.mul hlin)).add
      (h2.mul_const ((1 - r_near) - (23 / 64) * c_Lam))
  rw [hd.deriv]
  have hd1 : 0 ≤ deriv Real.smoothTransition (32 * (r - 9 / 16)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hd2 : 0 ≤ deriv Real.smoothTransition (16 * (r - 25 / 32)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have ht1_0 : 0 ≤ Real.smoothTransition (32 * (r - 9 / 16)) := Real.smoothTransition.nonneg _
  have ht1_1 : Real.smoothTransition (32 * (r - 9 / 16)) ≤ 1 := Real.smoothTransition.le_one _
  have hgap2 : 0 < (1 - r_near) - (23 / 64) * c_Lam := by nlinarith
  have hterm2 : 0 ≤ deriv Real.smoothTransition (16 * (r - 25 / 32)) * 16 * ((1 - r_near) - (23 / 64) * c_Lam) := by
    positivity
  have hterm1 : 0 ≤ deriv Real.smoothTransition (32 * (r - 9 / 16)) * 32 * ((r_near + c_Lam * (r - 19 / 32)) - r) := by
    by_cases h19 : r ≤ 19 / 32
    · have hdiff : 0 ≤ (r_near + c_Lam * (r - 19 / 32)) - r := by
        by_cases h9 : 9 / 16 ≤ r
        · nlinarith
        · push Not at h9
          nlinarith
      exact mul_nonneg (by positivity) hdiff
    · push Not at h19
      have hev : (fun t : ℝ => Real.smoothTransition (32 * (t - 9 / 16))) =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h19] with t ht
        change (19 / 32 : ℝ) < t at ht
        exact Real.smoothTransition.one_of_one_le (by linarith)
      have hdz : deriv Real.smoothTransition (32 * (r - 9 / 16)) * 32 = 0 := by
        rw [← h1.deriv, hev.deriv_eq, deriv_const]
      rw [hdz, zero_mul]
  nlinarith

lemma childA_rhoRad_strictMono {r_near c_Lam : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near) :
    StrictMono (childA_rhoRad r_near c_Lam) :=
  strictMono_of_deriv_pos fun _ => lt_of_lt_of_le hc0 (deriv_childA_rhoRad_ge hrn0 hrn1 hc0 hc_le)

lemma childA_rhoRad_pos {r_near c_Lam r : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near) (hr : 0 < r) :
    0 < childA_rhoRad r_near c_Lam r := by
  have h0 : childA_rhoRad r_near c_Lam 0 = 0 := childA_rhoRad_eq_id (by norm_num)
  rw [← h0]
  exact childA_rhoRad_strictMono hrn0 hrn1 hc0 hc_le hr

/-- Smooth isotopy scale `t_iso : ℝ → ℝ` for `swarmPuncDiskDiffeo2D`:
- `= 1/2` on `(-∞, 25/32]`,
- `= 1 - c_Lam * (61/64 - r) = childA_lam c_Lam r` on `[27/32, 59/64]`,
- takes values in `[1/2, 1]` on `[0, 61/64]`. -/
def childA_tIso (c_Lam r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (16 * (r - 25 / 32))) * (1 / 2) +
    Real.smoothTransition (16 * (r - 25 / 32)) * (1 - c_Lam * (61 / 64 - r))

lemma contDiff_childA_tIso (c_Lam : ℝ) : ContDiff ℝ ∞ (childA_tIso c_Lam) := by
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (16 * (r - 25 / 32))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hlin : ContDiff ℝ ∞ (fun r : ℝ => 1 - c_Lam * (61 / 64 - r)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact ((contDiff_const.sub h2).mul contDiff_const).add (h2.mul hlin)

lemma childA_tIso_eq_half {c_Lam r : ℝ} (hr : r ≤ 25 / 32) :
    childA_tIso c_Lam r = 1 / 2 := by
  unfold childA_tIso
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (r - 25 / 32) ≤ 0)]
  ring

lemma childA_tIso_eq_lam {c_Lam r : ℝ} (hr0 : 27 / 32 ≤ r) (hr1 : r ≤ 59 / 64) :
    childA_tIso c_Lam r = childA_lam c_Lam r := by
  rw [childA_lam_linear hr1]
  unfold childA_tIso
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * (r - 25 / 32))]
  ring

lemma childA_tIso_bounds {c_Lam r : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 61 / 64) :
    1 / 2 ≤ childA_tIso c_Lam r ∧ childA_tIso c_Lam r ≤ 1 := by
  unfold childA_tIso
  have ht0 := Real.smoothTransition.nonneg (16 * (r - 25 / 32))
  have ht1 := Real.smoothTransition.le_one (16 * (r - 25 / 32))
  have hl0 : 1 / 2 ≤ 1 - c_Lam * (61 / 64 - r) := by nlinarith
  have hl1 : 1 - c_Lam * (61 / 64 - r) ≤ 1 := by nlinarith
  constructor <;> nlinarith

end ChildARadialAndIso

/-! ## Section 2: Global `C^∞` 2D Isotopy Diffeomorphism `childA_H2D` -/

section ChildAH2D

private lemma childA_05a2a_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

private lemma childA_05a2a_rotAngle2D_const_contDiff (α : ℝ) :
    ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D α u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D α u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos α * u 0 - Real.sin α * u 1
        | ⟨1, _⟩ => Real.sin α * u 0 + Real.cos α * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma childA_05a2a_rotAngle2D_pi_add (φ : ℝ) (u : Euc 2) :
    rotAngle2D (φ + Real.pi) u = rotAngle2D φ (-u) := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add_pi, Real.sin_add_pi]

private lemma childA_05a2a_rotAngle2D_smul (α c : ℝ) (u : Euc 2) :
    rotAngle2D α (c • u) = c • rotAngle2D α u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma childA_05a2a_rotAngle2D_add (α β : ℝ) (u : Euc 2) :
    rotAngle2D α (rotAngle2D β u) = rotAngle2D (α + β) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma childA_05a2a_rotAngle2D_zero (u : Euc 2) :
    rotAngle2D 0 u = u := by
  ext i; fin_cases i <;> simp [rotAngle2D]

private lemma childA_05a2a_rotAngle2D_inj (α : ℝ) :
    Function.Injective (fun u : Euc 2 => rotAngle2D α u) := fun u₁ u₂ h => by
  have h1 := congrArg (rotAngle2D (-α)) h
  rwa [childA_05a2a_rotAngle2D_add, childA_05a2a_rotAngle2D_add, neg_add_cancel,
    childA_05a2a_rotAngle2D_zero, childA_05a2a_rotAngle2D_zero] at h1

private lemma childA_05a2a_hasDerivAt_rotAngle2D (u : Euc 2) :
    HasDerivAt (fun s : ℝ => rotAngle2D s u) (WithLp.toLp 2 ![-u 1, u 0]) 0 := by
  have h0 : HasDerivAt (fun s : ℝ => Real.cos s * u 0 - Real.sin s * u 1) (-u 1) 0 := by
    have ha := (Real.hasDerivAt_cos 0).mul_const (u 0)
    have hb := (Real.hasDerivAt_sin 0).mul_const (u 1)
    convert ha.sub hb using 1; simp
  have h1 : HasDerivAt (fun s : ℝ => Real.sin s * u 0 + Real.cos s * u 1) (u 0) 0 := by
    have ha := (Real.hasDerivAt_sin 0).mul_const (u 0)
    have hb := (Real.hasDerivAt_cos 0).mul_const (u 1)
    convert ha.add hb using 1; simp
  have hpi : HasDerivAt (fun s : ℝ => (fun i : Fin 2 => match i with
      | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
      | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1))
      (fun i : Fin 2 => match i with | ⟨0, _⟩ => -u 1 | ⟨1, _⟩ => u 0) 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hEq : (fun s : ℝ => rotAngle2D s u) =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2) ∘
        fun s : ℝ => (fun i : Fin 2 => match i with
          | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
          | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1) := by
    funext s; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  have hcomp := (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).hasFDerivAt).comp_hasDerivAt 0 hpi
  convert hcomp using 1
  ext i; fin_cases i <;> simp

/-- Global `C^∞` 2D isotopy diffeomorphism `childA_H2D`:
- on `{‖u‖ ≤ 9/16}`: equals `rotAngle2D (φ + Real.pi) u`,
- on `{‖u‖ ≤ 25/32}`: equals `(ρ_rad ‖u‖ / ‖u‖) • rotAngle2D (φ + Real.pi) u` (at `u ≠ 0`),
- on `{27/32 ≤ ‖u‖ ≤ 59/64}`: equals `swarmPuncDiskDiffeo2D (childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u)))`,
- preserves norm profile `‖childA_H2D u‖ = childA_rhoRad r_near c_Lam ‖u‖` everywhere on `‖u‖ ≤ 61/64`! -/
def childA_H2D (r_near c_Lam φ : ℝ) (u : Euc 2) : Euc 2 :=
  if ‖u‖ ≤ 1 / 2 then rotAngle2D (φ + Real.pi) u
  else (childA_rhoRad r_near c_Lam ‖u‖ / childA_tIso c_Lam ‖u‖) •
    swarmPuncDiskDiffeo2D.toEquiv ((childA_tIso c_Lam ‖u‖ / ‖u‖) • rotAngle2D (φ + Real.pi) u)

lemma childA_H2D_eq_rot_of_le_25_32 {r_near c_Lam φ : ℝ} {u : Euc 2}
    (hu : ‖u‖ ≤ 25 / 32) :
    childA_H2D r_near c_Lam φ u =
      if u = 0 then 0 else (childA_rhoRad r_near c_Lam ‖u‖ / ‖u‖) • rotAngle2D (φ + Real.pi) u := by
  unfold childA_H2D
  by_cases h12 : ‖u‖ ≤ 1 / 2
  · simp only [h12, ↓reduceIte]
    by_cases hu0 : u = 0
    · subst hu0; simp only [↓reduceIte]; ext i; fin_cases i <;> simp [rotAngle2D]
    · simp only [hu0, ↓reduceIte]
      rw [childA_rhoRad_eq_id (h12.trans (by norm_num)),
        div_self (norm_ne_zero_iff.mpr hu0), one_smul]
  · simp only [h12, ↓reduceIte]
    have hunz : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    simp only [hunz, ↓reduceIte]
    rw [childA_tIso_eq_half hu]
    have hnorm : ‖((1 / 2 : ℝ) / ‖u‖) • rotAngle2D (φ + Real.pi) u‖ = 1 / 2 := by
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hunz
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_rotAngle2D, div_mul_cancel₀ _ hpos.ne']
    rw [swarmPuncDiskDiffeo2D_eq_id_of_norm_le hnorm.le, smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hunz]

lemma childA_H2D_eq_rot_of_le_9_16 {r_near c_Lam φ : ℝ} {u : Euc 2}
    (hu : ‖u‖ ≤ 9 / 16) :
    childA_H2D r_near c_Lam φ u = rotAngle2D (φ + Real.pi) u := by
  rw [childA_H2D_eq_rot_of_le_25_32 (hu.trans (by norm_num))]
  by_cases hu0 : u = 0
  · subst hu0; simp only [↓reduceIte]; ext i; fin_cases i <;> simp [rotAngle2D]
  · simp only [hu0, ↓reduceIte]
    rw [childA_rhoRad_eq_id hu, div_self (norm_ne_zero_iff.mpr hu0), one_smul]

lemma childA_H2D_eq_puncDiffeo_on_collar {r_near c_Lam φ : ℝ}
    (_hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2) {u : Euc 2}
    (hu0 : 27 / 32 ≤ ‖u‖) (hu1 : ‖u‖ ≤ 59 / 64) :
    childA_H2D r_near c_Lam φ u =
      swarmPuncDiskDiffeo2D.toEquiv
        (childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) := by
  unfold childA_H2D
  have hgt : ¬ ‖u‖ ≤ 1 / 2 := by linarith
  simp only [hgt, ↓reduceIte]
  rw [childA_rhoRad_eq_lam hu0 hu1, childA_tIso_eq_lam hu0 hu1]
  have hlam_pos : 0 < childA_lam c_Lam ‖u‖ := by
    rw [childA_lam_linear hu1]; nlinarith
  rw [div_self hlam_pos.ne', one_smul]
  congr 1
  rw [childA_05a2a_rotAngle2D_pi_add, ← smul_neg, childA_05a2a_rotAngle2D_smul,
    smul_smul, div_eq_mul_inv]

lemma norm_childA_H2D {r_near c_Lam φ : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near)
    {u : Euc 2} (hu : ‖u‖ ≤ 61 / 64) :
    ‖childA_H2D r_near c_Lam φ u‖ = childA_rhoRad r_near c_Lam ‖u‖ := by
  have hc_half : c_Lam ≤ 1 / 2 := by linarith
  unfold childA_H2D
  by_cases h12 : ‖u‖ ≤ 1 / 2
  · simp only [h12, ↓reduceIte]
    rw [norm_rotAngle2D, childA_rhoRad_eq_id (h12.trans (by norm_num))]
  · simp only [h12, ↓reduceIte]
    have hup : 0 < ‖u‖ := by linarith
    have ht_b := childA_tIso_bounds hc0 hc_half hup.le hu
    have ht_pos : 0 < childA_tIso c_Lam ‖u‖ := by linarith
    have hρ_pos : 0 < childA_rhoRad r_near c_Lam ‖u‖ := childA_rhoRad_pos hrn0 hrn1 hc0 hc_le hup
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le ht_pos.le),
      norm_swarmPuncDiskDiffeo2D, norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hup.le),
      norm_rotAngle2D]
    field_simp [ht_pos.ne', hup.ne']

lemma contDiffOn_childA_H2D {r_near c_Lam φ : ℝ}
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (childA_H2D r_near c_Lam φ) {u : Euc 2 | ‖u‖ < 61 / 64} := by
  intro u hu
  by_cases h9 : ‖u‖ < 9 / 16
  · have hopen : IsOpen {v : Euc 2 | ‖v‖ < 9 / 16} := isOpen_lt continuous_norm continuous_const
    have hev : childA_H2D r_near c_Lam φ =ᶠ[𝓝 u] fun v => rotAngle2D (φ + Real.pi) v := by
      filter_upwards [hopen.mem_nhds h9] with v hv
      exact childA_H2D_eq_rot_of_le_9_16 hv.le
    exact ((childA_05a2a_rotAngle2D_const_contDiff (φ + Real.pi)).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · push Not at h9
    let U : Set (Euc 2) := {v : Euc 2 | 1 / 2 < ‖v‖ ∧ ‖v‖ < 61 / 64}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huU : u ∈ U := ⟨by linarith, hu⟩
    have hnorm : ContDiffOn ℝ ∞ (fun v : Euc 2 => ‖v‖) U := fun v hv =>
      (childA_05a2a_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp (by linarith [hv.1]))).contDiffWithinAt
    have hρ : ContDiffOn ℝ ∞ (fun v : Euc 2 => childA_rhoRad r_near c_Lam ‖v‖) U :=
      (contDiff_childA_rhoRad r_near c_Lam).comp_contDiffOn hnorm
    have ht : ContDiffOn ℝ ∞ (fun v : Euc 2 => childA_tIso c_Lam ‖v‖) U :=
      (contDiff_childA_tIso c_Lam).comp_contDiffOn hnorm
    have ht_nz : ∀ v ∈ U, childA_tIso c_Lam ‖v‖ ≠ 0 := fun v hv => by
      have := (childA_tIso_bounds hc0 hc_le (by linarith [hv.1]) hv.2.le).1; linarith
    have hv_nz : ∀ v ∈ U, ‖v‖ ≠ 0 := fun v hv => by linarith [hv.1]
    have hrot : ContDiffOn ℝ ∞ (fun v : Euc 2 => rotAngle2D (φ + Real.pi) v) U :=
      (childA_05a2a_rotAngle2D_const_contDiff (φ + Real.pi)).contDiffOn
    have harg : ContDiffOn ℝ ∞ (fun v : Euc 2 => (childA_tIso c_Lam ‖v‖ / ‖v‖) • rotAngle2D (φ + Real.pi) v) U :=
      (ht.div hnorm hv_nz).smul hrot
    have hphi : ContDiffOn ℝ ∞ (fun v : Euc 2 =>
        swarmPuncDiskDiffeo2D.toEquiv ((childA_tIso c_Lam ‖v‖ / ‖v‖) • rotAngle2D (φ + Real.pi) v)) U :=
      swarmPuncDiskDiffeo2D.contDiff_toFun.comp_contDiffOn harg
    have hfull : ContDiffOn ℝ ∞ (fun v : Euc 2 =>
        (childA_rhoRad r_near c_Lam ‖v‖ / childA_tIso c_Lam ‖v‖) •
          swarmPuncDiskDiffeo2D.toEquiv ((childA_tIso c_Lam ‖v‖ / ‖v‖) • rotAngle2D (φ + Real.pi) v)) U :=
      (hρ.div ht ht_nz).smul hphi
    have hev : childA_H2D r_near c_Lam φ =ᶠ[𝓝 u] fun v =>
        (childA_rhoRad r_near c_Lam ‖v‖ / childA_tIso c_Lam ‖v‖) •
          swarmPuncDiskDiffeo2D.toEquiv ((childA_tIso c_Lam ‖v‖ / ‖v‖) • rotAngle2D (φ + Real.pi) v) := by
      filter_upwards [hU_open.mem_nhds huU] with v hv
      have hgt : ¬ ‖v‖ ≤ 1 / 2 := by linarith [hv.1]
      unfold childA_H2D; simp only [hgt, ↓reduceIte]
    exact ((hfull.contDiffAt (hU_open.mem_nhds huU)).congr_of_eventuallyEq hev).contDiffWithinAt

lemma childA_H2D_bijective_fderiv {r_near c_Lam φ : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near)
    {u : Euc 2} (hu : ‖u‖ < 61 / 64) :
    Function.Bijective (fderiv ℝ (childA_H2D r_near c_Lam φ) u) := by
  have hc_half : c_Lam ≤ 1 / 2 := by linarith
  by_cases h9 : ‖u‖ < 9 / 16
  · have hopen : IsOpen {v : Euc 2 | ‖v‖ < 9 / 16} := isOpen_lt continuous_norm continuous_const
    have hev : childA_H2D r_near c_Lam φ =ᶠ[𝓝 u] fun v => rotAngle2D (φ + Real.pi) v := by
      filter_upwards [hopen.mem_nhds h9] with v hv
      exact childA_H2D_eq_rot_of_le_9_16 hv.le
    rw [hev.fderiv_eq]
    -- `rotAngle2D (φ + π)` is a linear isometry equiv, so its `fderiv` equals itself and is bijective!
    let R : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
      { toFun := rotAngle2D (φ + Real.pi)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring }
    have hR : (fun v => rotAngle2D (φ + Real.pi) v) = R := rfl
    rw [hR, R.fderiv]
    have hinj : Function.Injective R := childA_05a2a_rotAngle2D_inj (φ + Real.pi)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · push Not at h9
    set r : ℝ := ‖u‖
    have hr_pos : 0 < r := by linarith
    set H := childA_H2D r_near c_Lam φ
    have hU_open : IsOpen {v : Euc 2 | ‖v‖ < 61 / 64} := isOpen_lt continuous_norm continuous_const
    have hH_diff : DifferentiableAt ℝ H u :=
      ((contDiffOn_childA_H2D hc0 hc_half).contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by simp)
    set L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ H u
    -- Radial curve `γ_r(s) = (1 + s) • u` (tangent `u` at `s = 0`).
    let γ_r : ℝ → Euc 2 := fun s => (1 + s) • u
    have hγr0 : γ_r 0 = u := by simp [γ_r]
    have hγrd : HasDerivAt γ_r u 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const u
      convert this using 1
      · funext s; rfl
      · simp
    have hHr_d : HasDerivAt (H ∘ γ_r) (L u) 0 := by
      have hfd : HasFDerivAt H L (γ_r 0) := by rw [hγr0]; exact hH_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγrd
    have hnorm_sq_r : (fun s => ‖H (γ_r s)‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)]
        fun s => (childA_rhoRad r_near c_Lam ((1 + s) * r)) ^ 2 := by
      have hopen_s : IsOpen {s : ℝ | 0 < 1 + s ∧ (1 + s) * r < 61 / 64} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt ((continuous_const.add continuous_id).mul continuous_const) continuous_const)
      filter_upwards [hopen_s.mem_nhds ⟨by norm_num, by linarith⟩] with s ⟨hs0, hs1⟩
      have hn : ‖γ_r s‖ = (1 + s) * r := by
        dsimp only [γ_r, r]; rw [norm_smul, Real.norm_of_nonneg hs0.le]
      rw [norm_childA_H2D hrn0 hrn1 hc0 hc_le (by rw [hn]; exact hs1.le), hn]
    have hd_lhs_r : HasDerivAt (fun s => ‖H (γ_r s)‖ ^ 2) (2 * inner ℝ (H u) (L u)) 0 := by
      have hsq : (fun s => ‖H (γ_r s)‖ ^ 2) = fun s => inner ℝ ((H ∘ γ_r) s) ((H ∘ γ_r) s) := by
        funext s; simp only [Function.comp_apply, real_inner_self_eq_norm_sq]
      rw [hsq]
      have h1 := hHr_d.inner ℝ hHr_d
      rw [Function.comp_apply, hγr0, real_inner_comm (H u) (L u)] at h1
      rw [show 2 * inner ℝ (H u) (L u) = inner ℝ (H u) (L u) + inner ℝ (H u) (L u) by ring]
      exact h1
    have hd_rhs_r : HasDerivAt (fun s => (childA_rhoRad r_near c_Lam ((1 + s) * r)) ^ 2)
        (2 * childA_rhoRad r_near c_Lam r * (deriv (childA_rhoRad r_near c_Lam) r * r)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => (1 + s) * r) r 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const r
        convert this using 1
        · funext s; rfl
        · ring
      have hb0 := ((contDiff_childA_rhoRad r_near c_Lam).differentiable (by simp) r).hasDerivAt
      have hb : HasDerivAt (childA_rhoRad r_near c_Lam) (deriv (childA_rhoRad r_near c_Lam) r) ((1 + (0 : ℝ)) * r) := by
        simpa only [add_zero, one_mul] using hb0
      have hc := hb.comp (0 : ℝ) ha
      have hd := hc.pow 2
      convert hd using 1
      · funext s; rfl
      · simp only [Function.comp_apply, add_zero, one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc]
    have hinner_r : inner ℝ (H u) (L u) =
        childA_rhoRad r_near c_Lam r * (deriv (childA_rhoRad r_near c_Lam) r * r) := by
      have heq := (hd_lhs_r.congr_of_eventuallyEq hnorm_sq_r.symm).unique hd_rhs_r
      linarith
    have hinner_r_pos : 0 < inner ℝ (H u) (L u) := by
      rw [hinner_r]
      have h1 := childA_rhoRad_pos hrn0 hrn1 hc0 hc_le hr_pos
      have h2 := lt_of_lt_of_le hc0 (deriv_childA_rhoRad_ge hrn0 hrn1 hc0 hc_le (r := r))
      positivity
    -- Angular curve `γ_θ(s) = rotAngle2D s u` (tangent `u_perp := (-u 1, u 0)` at `s = 0`).
    let γ_θ : ℝ → Euc 2 := fun s => rotAngle2D s u
    set u_perp : Euc 2 := WithLp.toLp 2 ![-u 1, u 0]
    have hγθ0 : γ_θ 0 = u := childA_05a2a_rotAngle2D_zero u
    have hγθd : HasDerivAt γ_θ u_perp 0 := childA_05a2a_hasDerivAt_rotAngle2D u
    have hHθ_d : HasDerivAt (H ∘ γ_θ) (L u_perp) 0 := by
      have hfd : HasFDerivAt H L (γ_θ 0) := by rw [hγθ0]; exact hH_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγθd
    -- (a) `inner (H u) (L u_perp) = 0` since `‖H (γ_θ s)‖ = ρ_rad r` is constant!
    have hnorm_sq_θ : (fun s => ‖H (γ_θ s)‖ ^ 2) = fun _ => (childA_rhoRad r_near c_Lam r) ^ 2 := by
      funext s
      have hn : ‖γ_θ s‖ = r := norm_rotAngle2D s u
      rw [norm_childA_H2D hrn0 hrn1 hc0 hc_le (by rw [hn]; exact hu.le), hn]
    have hd_lhs_θ : HasDerivAt (fun s => ‖H (γ_θ s)‖ ^ 2) (2 * inner ℝ (H u) (L u_perp)) 0 := by
      have hsq : (fun s => ‖H (γ_θ s)‖ ^ 2) = fun s => inner ℝ ((H ∘ γ_θ) s) ((H ∘ γ_θ) s) := by
        funext s; simp only [Function.comp_apply, real_inner_self_eq_norm_sq]
      rw [hsq]
      have h1 := hHθ_d.inner ℝ hHθ_d
      rw [Function.comp_apply, hγθ0, real_inner_comm (H u) (L u_perp)] at h1
      rw [show 2 * inner ℝ (H u) (L u_perp) = inner ℝ (H u) (L u_perp) + inner ℝ (H u) (L u_perp) by ring]
      exact h1
    have hinner_θ : inner ℝ (H u) (L u_perp) = 0 := by
      have hconst : HasDerivAt (fun s => ‖H (γ_θ s)‖ ^ 2) 0 0 := by
        rw [hnorm_sq_θ]; exact hasDerivAt_const 0 _
      have := hd_lhs_θ.unique hconst
      linarith
    -- (b) `L u_perp ≠ 0` since `H ∘ γ_θ = c_scale • (swarmPuncDiskDiffeo2D ∘ rotAngle2D · w₀)`.
    set t_r : ℝ := childA_tIso c_Lam r
    set ρ_r : ℝ := childA_rhoRad r_near c_Lam r
    have htr_pos : 0 < t_r := by linarith [(childA_tIso_bounds hc0 hc_half hr_pos.le hu.le).1]
    have hρr_pos : 0 < ρ_r := childA_rhoRad_pos hrn0 hrn1 hc0 hc_le hr_pos
    set w₀ : Euc 2 := (t_r / r) • rotAngle2D (φ + Real.pi) u
    have hw₀_norm : ‖w₀‖ = t_r := by
      dsimp only [w₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_rotAngle2D]
      exact div_mul_cancel₀ t_r hr_pos.ne'
    have hcomp_θ : (H ∘ γ_θ) = fun s => (ρ_r / t_r) • swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D s w₀) := by
      funext s
      have hn : ‖γ_θ s‖ = r := norm_rotAngle2D s u
      have hgt : ¬ r ≤ 1 / 2 := by linarith
      change childA_H2D r_near c_Lam φ (γ_θ s) = _
      unfold childA_H2D
      rw [hn]
      simp only [hgt, ↓reduceIte]
      congr 2
      dsimp only [γ_θ, w₀]
      rw [childA_05a2a_rotAngle2D_smul, childA_05a2a_rotAngle2D_add, childA_05a2a_rotAngle2D_add, add_comm]
    have hΦ_diff : DifferentiableAt ℝ swarmPuncDiskDiffeo2D.toEquiv w₀ :=
      swarmPuncDiskDiffeo2D.contDiff_toFun.differentiable (by simp) w₀
    set w₀_perp : Euc 2 := WithLp.toLp 2 ![-w₀ 1, w₀ 0]
    have hcomp_d : HasDerivAt (H ∘ γ_θ)
        ((ρ_r / t_r) • (fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv w₀ w₀_perp)) 0 := by
      rw [hcomp_θ]
      have hfd : HasFDerivAt swarmPuncDiskDiffeo2D.toEquiv (fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv w₀)
          (rotAngle2D 0 w₀) := by rw [childA_05a2a_rotAngle2D_zero]; exact hΦ_diff.hasFDerivAt
      have h1 := hfd.comp_hasDerivAt 0 (childA_05a2a_hasDerivAt_rotAngle2D w₀)
      exact h1.const_smul (ρ_r / t_r)
    have hLu_perp_eq : L u_perp = (ρ_r / t_r) • (fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv w₀ w₀_perp) :=
      hHθ_d.unique hcomp_d
    have hLu_perp_ne : L u_perp ≠ 0 := by
      rw [hLu_perp_eq]
      intro h0
      have hscale_ne : ρ_r / t_r ≠ 0 := (div_pos hρr_pos htr_pos).ne'
      have hf0 : fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv w₀ w₀_perp = 0 :=
        (smul_eq_zero.mp h0).resolve_left hscale_ne
      have hΦinv_diff : DifferentiableAt ℝ swarmPuncDiskDiffeo2D.toEquiv.symm
          (swarmPuncDiskDiffeo2D.toEquiv w₀) :=
        swarmPuncDiskDiffeo2D.contDiff_invFun.differentiable (by simp) _
      have hid : (fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv.symm (swarmPuncDiskDiffeo2D.toEquiv w₀)).comp
          (fderiv ℝ swarmPuncDiskDiffeo2D.toEquiv w₀) = ContinuousLinearMap.id ℝ (Euc 2) := by
        rw [← fderiv_comp w₀ hΦinv_diff hΦ_diff]
        have hEq : swarmPuncDiskDiffeo2D.toEquiv.symm ∘ swarmPuncDiskDiffeo2D.toEquiv = id := by
          funext x; exact swarmPuncDiskDiffeo2D.toEquiv.symm_apply_apply x
        rw [hEq, fderiv_id]
      have hw0_eq : w₀_perp = 0 := by
        have := congrArg (fun (f : Euc 2 →L[ℝ] Euc 2) => f w₀_perp) hid
        simpa only [ContinuousLinearMap.comp_apply, hf0, map_zero, ContinuousLinearMap.id_apply] using this.symm
      have hwn : ‖w₀_perp‖ ^ 2 = ‖w₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [w₀_perp, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        ring
      rw [hw0_eq, norm_zero, zero_pow two_ne_zero, hw₀_norm] at hwn
      nlinarith
    -- (c) Conclude `L` is injective (hence bijective on finite-dimensional `Euc 2`).
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_decomp : v = (inner ℝ v u / r ^ 2) • u + (inner ℝ v u_perp / r ^ 2) • u_perp := by
        have hr2 : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          dsimp only [r]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs]
        have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
        have hiu : inner ℝ v u = v 0 * u 0 + v 1 * u 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
        have hiup : inner ℝ v u_perp = v 0 * (-u 1) + v 1 * u 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u_perp, mul_comm]
        have hup0 : u_perp 0 = -u 1 := rfl
        have hup1 : u_perp 1 = u 0 := rfl
        ext i; fin_cases i
        · change v 0 = (inner ℝ v u / r ^ 2) * u 0 + (inner ℝ v u_perp / r ^ 2) * u_perp 0
          rw [hiu, hiup, hup0]; field_simp [hr2_ne]; rw [hr2]; ring
        · change v 1 = (inner ℝ v u / r ^ 2) * u 1 + (inner ℝ v u_perp / r ^ 2) * u_perp 1
          rw [hiu, hiup, hup1]; field_simp [hr2_ne]; rw [hr2]; ring
      set a := inner ℝ v u / r ^ 2
      set b := inner ℝ v u_perp / r ^ 2
      have hcomb : a • L u + b • L u_perp = 0 := by
        rw [← map_smul, ← map_smul, ← map_add, ← hv_decomp]; exact hv
      have ha0 : a = 0 := by
        have h0 : inner ℝ (H u) (a • L u + b • L u_perp) = 0 := by rw [hcomb, inner_zero_right]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hinner_θ, mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hinner_r_pos.ne'
      have hb0 : b = 0 := by
        rw [ha0, zero_smul, zero_add] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right hLu_perp_ne
      rw [hv_decomp, ha0, hb0, zero_smul, zero_smul, add_zero]
    exact ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩

lemma childA_H2D_injOn {r_near c_Lam φ : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near) :
    Set.InjOn (childA_H2D r_near c_Lam φ) {u : Euc 2 | ‖u‖ ≤ 61 / 64} := by
  have hc_half : c_Lam ≤ 1 / 2 := by linarith
  intro u₁ hu₁ u₂ hu₂ hEq
  have hnorm_eq : childA_rhoRad r_near c_Lam ‖u₁‖ = childA_rhoRad r_near c_Lam ‖u₂‖ := by
    rw [← norm_childA_H2D hrn0 hrn1 hc0 hc_le hu₁, ← norm_childA_H2D hrn0 hrn1 hc0 hc_le hu₂, hEq]
  have hr_eq : ‖u₁‖ = ‖u₂‖ := (childA_rhoRad_strictMono hrn0 hrn1 hc0 hc_le).injective hnorm_eq
  by_cases h12 : ‖u₁‖ ≤ 1 / 2
  · have h12' : ‖u₂‖ ≤ 1 / 2 := hr_eq ▸ h12
    unfold childA_H2D at hEq
    simp only [h12, h12', ↓reduceIte] at hEq
    exact childA_05a2a_rotAngle2D_inj (φ + Real.pi) hEq
  · have h12' : ¬ ‖u₂‖ ≤ 1 / 2 := hr_eq ▸ h12
    unfold childA_H2D at hEq
    simp only [hr_eq, h12', ↓reduceIte] at hEq
    have hup : 0 < ‖u₂‖ := by linarith
    have ht_pos : 0 < childA_tIso c_Lam ‖u₂‖ := by
      linarith [(childA_tIso_bounds hc0 hc_half hup.le hu₂).1]
    have hρ_pos : 0 < childA_rhoRad r_near c_Lam ‖u₂‖ := childA_rhoRad_pos hrn0 hrn1 hc0 hc_le hup
    have hscale_ne : childA_rhoRad r_near c_Lam ‖u₂‖ / childA_tIso c_Lam ‖u₂‖ ≠ 0 :=
      (div_pos hρ_pos ht_pos).ne'
    have hphi_eq : swarmPuncDiskDiffeo2D.toEquiv
        ((childA_tIso c_Lam ‖u₂‖ / ‖u₂‖) • rotAngle2D (φ + Real.pi) u₁) =
        swarmPuncDiskDiffeo2D.toEquiv
        ((childA_tIso c_Lam ‖u₂‖ / ‖u₂‖) • rotAngle2D (φ + Real.pi) u₂) :=
      smul_right_injective (Euc 2) hscale_ne hEq
    have harg_eq := swarmPuncDiskDiffeo2D.toEquiv.injective hphi_eq
    have hrot_eq := smul_right_injective (Euc 2) (div_pos ht_pos hup).ne' harg_eq
    exact childA_05a2a_rotAngle2D_inj (φ + Real.pi) hrot_eq

end ChildAH2D

/-! ## Section 3: Exact `C^∞` 3-Leg `C`-Curve Path, Fiber Scale & `A_par` -/

section ChildACCurveAndAPar

/-- `0`-coordinate of the smooth 3-leg `C`-curve path on `[19/32, 25/32]`:
constant `0` on `(-∞, 41/64]`, moves `0 → c₀` on `[41/64, 44/64]`, stays `c₀` on `[44/64, 47/64]`,
moves `c₀ → v0_s` on `[47/64, 50/64]`, and stays `v0_s` on `[25/32, ∞)`. -/
def childA_cCurve0 (v0_s c₀ r : ℝ) : ℝ :=
  c₀ * Real.smoothTransition ((64 / 3 : ℝ) * (r - 41 / 64)) +
    (v0_s - c₀) * Real.smoothTransition ((64 / 3 : ℝ) * (r - 47 / 64))

/-- `1`-coordinate of the smooth 3-leg `C`-curve path on `[19/32, 25/32]`:
constant `v_cent 1` on `(-∞, 19/32]`, moves `0 → δ_t` (Case B) on `[38/64, 41/64]`, stays `v1_end`
on `[41/64, 44/64]`, moves `v1_end → v1_s` on `[44/64, 47/64]`, and stays `v1_s` on `[47/64, ∞)`. -/
def childA_cCurve1 (isB : Bool) (v1_s δ_t r : ℝ) : ℝ :=
  (if isB then 0 else -δ_t) +
    (if isB then δ_t else 0) * Real.smoothTransition ((64 / 3 : ℝ) * (r - 19 / 32)) +
    (v1_s - (if isB then δ_t else -δ_t)) * Real.smoothTransition ((64 / 3 : ℝ) * (r - 44 / 64))

/-- Smooth 3-leg `C`-curve path `γ_C : ℝ → Euc 2` from `r2bChildACentralVec isB δ_t` (for `r ≤ 19/32`)
to `(v0_s, v1_s)` (for `r ≥ 25/32`), lying LITERALLY inside `r2bChildACCurve2D isB v0_s v1_s c₀ δ_t`! -/
def childA_cCurvePath (isB : Bool) (v0_s v1_s c₀ δ_t r : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![childA_cCurve0 v0_s c₀ r, childA_cCurve1 isB v1_s δ_t r]

lemma contDiff_childA_cCurvePath (isB : Bool) (v0_s v1_s c₀ δ_t : ℝ) :
    ContDiff ℝ ∞ (childA_cCurvePath isB v0_s v1_s c₀ δ_t) := by
  have h0 : ContDiff ℝ ∞ (childA_cCurve0 v0_s c₀) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have h1 : ContDiff ℝ ∞ (childA_cCurve1 isB v1_s δ_t) :=
    (contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hEq : childA_cCurvePath isB v0_s v1_s c₀ δ_t = fun r =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => childA_cCurve0 v0_s c₀ r
        | ⟨1, _⟩ => childA_cCurve1 isB v1_s δ_t r) := by
    funext r; ext i; fin_cases i <;> simp [childA_cCurvePath]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

lemma childA_cCurvePath_eq_cent (isB : Bool) (v0_s v1_s c₀ δ_t : ℝ) {r : ℝ} (hr : r ≤ 19 / 32) :
    childA_cCurvePath isB v0_s v1_s c₀ δ_t r = r2bChildACentralVec isB δ_t := by
  unfold childA_cCurvePath childA_cCurve0 childA_cCurve1 r2bChildACentralVec
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 41 / 64) ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 47 / 64) ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 19 / 32) ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 44 / 64) ≤ 0)]
  cases isB <;> ext i <;> fin_cases i <;> simp

lemma childA_cCurvePath_eq_start (isB : Bool) (v0_s v1_s c₀ δ_t : ℝ) {r : ℝ} (hr : 25 / 32 ≤ r) :
    childA_cCurvePath isB v0_s v1_s c₀ δ_t r = WithLp.toLp 2 ![v0_s, v1_s] := by
  unfold childA_cCurvePath childA_cCurve0 childA_cCurve1
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 41 / 64)),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 47 / 64)),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 19 / 32)),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 44 / 64))]
  cases isB <;> ext i <;> fin_cases i <;> simp

lemma childA_cCurvePath_mem_curve (isB : Bool) {v0_s v1_s c₀ δ_t : ℝ}
    (hc0 : 0 < c₀) (hv0_le : v0_s ≤ c₀) (hδ0 : 0 < δ_t) (r : ℝ) :
    childA_cCurvePath isB v0_s v1_s c₀ δ_t r ∈ r2bChildACCurve2D isB v0_s v1_s c₀ δ_t := by
  unfold r2bChildACCurve2D childA_cCurvePath childA_cCurve0 childA_cCurve1
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h1 : r ≤ 41 / 64
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 41 / 64) ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 47 / 64) ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 44 / 64) ≤ 0)]
    have ht0 := Real.smoothTransition.nonneg ((64 / 3 : ℝ) * (r - 19 / 32))
    have ht1 := Real.smoothTransition.le_one ((64 / 3 : ℝ) * (r - 19 / 32))
    cases isB
    · right; right; left
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_mul]
      exact ⟨⟨le_rfl, hc0.le⟩, trivial⟩
    · right; right; right
      simp only [↓reduceIte, mul_zero, add_zero, zero_add]
      exact ⟨trivial, trivial, ⟨by nlinarith, by nlinarith⟩⟩
  · push Not at h1
    rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 19 / 32))]
    by_cases h2 : r ≤ 44 / 64
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 44 / 64) ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 47 / 64) ≤ 0)]
      have ht0 := Real.smoothTransition.nonneg ((64 / 3 : ℝ) * (r - 41 / 64))
      have ht1 := Real.smoothTransition.le_one ((64 / 3 : ℝ) * (r - 41 / 64))
      right; right; left
      constructor
      · simp only [mul_zero, add_zero]; exact ⟨by nlinarith, by nlinarith⟩
      · cases isB <;> simp
    · push Not at h2
      rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 41 / 64))]
      by_cases h3 : r ≤ 47 / 64
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (64 / 3 : ℝ) * (r - 47 / 64) ≤ 0)]
        have ht0 := Real.smoothTransition.nonneg ((64 / 3 : ℝ) * (r - 44 / 64))
        have ht1 := Real.smoothTransition.le_one ((64 / 3 : ℝ) * (r - 44 / 64))
        right; left
        constructor
        · ring
        · set v1_end : ℝ := if isB then δ_t else -δ_t
          have hval : (if isB then 0 else -δ_t) + (if isB then δ_t else 0) * 1 +
              (v1_s - v1_end) * Real.smoothTransition ((64 / 3 : ℝ) * (r - 44 / 64)) =
              v1_end + (v1_s - v1_end) * Real.smoothTransition ((64 / 3 : ℝ) * (r - 44 / 64)) := by
            dsimp only [v1_end]; cases isB <;> simp
          rw [hval]
          constructor
          · rcases le_total v1_s v1_end with hle | hle
            · rw [min_eq_left hle]; nlinarith
            · rw [min_eq_right hle]; nlinarith
          · rcases le_total v1_s v1_end with hle | hle
            · rw [max_eq_right hle]; nlinarith
            · rw [max_eq_left hle]; nlinarith
      · push Not at h3
        rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (64 / 3 : ℝ) * (r - 44 / 64))]
        have ht0 := Real.smoothTransition.nonneg ((64 / 3 : ℝ) * (r - 47 / 64))
        have ht1 := Real.smoothTransition.le_one ((64 / 3 : ℝ) * (r - 47 / 64))
        left
        constructor
        · constructor <;> nlinarith
        · cases isB <;> simp

lemma childA_cCurvePath_snd_neg_of_false {v0_s v1_s c₀ δ_t : ℝ}
    (_hv1_neg : v1_s < 0) (_hδ0 : 0 < δ_t) (r : ℝ) :
    (childA_cCurvePath false v0_s v1_s c₀ δ_t r) 1 ≤ max v1_s (-δ_t) := by
  unfold childA_cCurvePath childA_cCurve1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
  have ht0 := Real.smoothTransition.nonneg ((64 / 3 : ℝ) * (r - 44 / 64))
  have ht1 := Real.smoothTransition.le_one ((64 / 3 : ℝ) * (r - 44 / 64))
  rcases le_total v1_s (-δ_t) with hle | hle
  · rw [max_eq_right hle]; nlinarith
  · rw [max_eq_left hle]; nlinarith

lemma childA_cCurvePath_norm_sq_le (isB : Bool) {v0_s v1_s c₀ δ_t : ℝ}
    (hc0 : 0 < c₀) (hv0_nn : 0 ≤ v0_s) (hv0_le : v0_s ≤ c₀) (hδ0 : 0 < δ_t) (r : ℝ) :
    ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t r‖ ^ 2 ≤ c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := by
  have hmem := childA_cCurvePath_mem_curve isB (v1_s := v1_s) hc0 hv0_le hδ0 r
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  set p := childA_cCurvePath isB v0_s v1_s c₀ δ_t r
  have hle_max : ∀ a b t : ℝ, min a b ≤ t → t ≤ max a b → t ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    intro a b t hlo hhi
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at hlo; rw [max_eq_right hab] at hhi
      by_cases ht : 0 ≤ t
      · exact (sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact hhi.trans (le_abs_self b))).trans (le_max_right _ _)
      · exact (sq_le_sq.mpr (by rw [abs_of_nonpos (le_of_not_ge ht)]; linarith [neg_abs_le a])).trans (le_max_left _ _)
    · rw [min_eq_right hab] at hlo; rw [max_eq_left hab] at hhi
      by_cases ht : 0 ≤ t
      · exact (sq_le_sq.mpr (by rw [abs_of_nonneg ht]; exact hhi.trans (le_abs_self a))).trans (le_max_left _ _)
      · exact (sq_le_sq.mpr (by rw [abs_of_nonpos (le_of_not_ge ht)]; linarith [neg_abs_le b])).trans (le_max_right _ _)
  have hv1_end_sq : (if isB then δ_t else -δ_t) ^ 2 = δ_t ^ 2 := by cases isB <;> simp
  rcases hmem with ⟨⟨h0a, h0b⟩, h1⟩ | ⟨h0, ⟨h1a, h1b⟩⟩ | ⟨⟨h0a, h0b⟩, h1⟩ | ⟨_, h0, ⟨h1a, h1b⟩⟩
  · have h0sq : p 0 ^ 2 ≤ c₀ ^ 2 := by nlinarith
    have h1sq : p 1 ^ 2 ≤ max (v1_s ^ 2) (δ_t ^ 2) := by rw [h1]; exact le_max_left _ _
    linarith
  · have h0sq : p 0 ^ 2 ≤ c₀ ^ 2 := by rw [h0]
    have h1sq := hle_max v1_s (if isB then δ_t else -δ_t) (p 1) h1a h1b
    rw [hv1_end_sq] at h1sq; linarith
  · have h0sq : p 0 ^ 2 ≤ c₀ ^ 2 := by nlinarith
    have h1sq : p 1 ^ 2 ≤ max (v1_s ^ 2) (δ_t ^ 2) := by
      rw [h1, hv1_end_sq]; exact le_max_right _ _
    linarith
  · have h0sq : p 0 ^ 2 ≤ c₀ ^ 2 := by rw [h0, zero_pow two_ne_zero]; exact sq_nonneg c₀
    have h1sq : p 1 ^ 2 ≤ max (v1_s ^ 2) (δ_t ^ 2) :=
      (by nlinarith : p 1 ^ 2 ≤ δ_t ^ 2).trans (le_max_right _ _)
    linarith

/-- Smooth positive normal-fiber scale `σ_v : ℝ → ℝ` transitioning from `σ_tiny` on `(-∞, 25/32]`
to `σ_hi` on `[27/32, ∞)`. -/
def childA_sigmaProf (σ_tiny σ_hi r : ℝ) : ℝ :=
  σ_tiny + (σ_hi - σ_tiny) * Real.smoothTransition (16 * (r - 25 / 32))

lemma contDiff_childA_sigmaProf (σ_tiny σ_hi : ℝ) :
    ContDiff ℝ ∞ (childA_sigmaProf σ_tiny σ_hi) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma childA_sigmaProf_eq_tiny {σ_tiny σ_hi r : ℝ} (hr : r ≤ 25 / 32) :
    childA_sigmaProf σ_tiny σ_hi r = σ_tiny := by
  unfold childA_sigmaProf
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (r - 25 / 32) ≤ 0), mul_zero, add_zero]

lemma childA_sigmaProf_eq_hi {σ_tiny σ_hi r : ℝ} (hr : 27 / 32 ≤ r) :
    childA_sigmaProf σ_tiny σ_hi r = σ_hi := by
  unfold childA_sigmaProf
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * (r - 25 / 32))]; ring

lemma childA_sigmaProf_bounds {σ_tiny σ_hi : ℝ} (_h0 : 0 < σ_tiny) (hle : σ_tiny ≤ σ_hi) (r : ℝ) :
    σ_tiny ≤ childA_sigmaProf σ_tiny σ_hi r ∧ childA_sigmaProf σ_tiny σ_hi r ≤ σ_hi := by
  unfold childA_sigmaProf
  have ht0 := Real.smoothTransition.nonneg (16 * (r - 25 / 32))
  have ht1 := Real.smoothTransition.le_one (16 * (r - 25 / 32))
  constructor <;> nlinarith

/-- Global `C^∞` parallel-copy coordinate diffeomorphism `A_par : Euc4 → Euc4` from `C_opp`
handle coordinates to `M_opp` handle coordinates (matching `SmoothCap4D.swarmParSubCap`). -/
def childA_A_par (sgn_y : Bool) (o_y ρ_y : ℝ) (q : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q),
     WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1])

/-- Exact global inverse of `childA_A_par`. -/
def childA_A_parInv (sgn_y : Bool) (o_y ρ_y : ℝ) (q : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (swarmPuncDiskDiffeo2D.toEquiv.symm (euc4FstCLM q),
     WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0, (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)])

lemma contDiff_childA_A_par (sgn_y : Bool) (o_y ρ_y : ℝ) :
    ContDiff ℝ ∞ (childA_A_par sgn_y o_y ρ_y) := by
  have h1 : ContDiff ℝ ∞ (fun q : Euc4 => swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q)) :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.comp euc4FstCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun q : Euc4 =>
      WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1]) := by
    have hEq : (fun q : Euc4 =>
        WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1]) =
        fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => ρ_y * (euc4SndCLM q) 0
          | ⟨1, _⟩ => o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1) := by
      funext q; ext i; fin_cases i <;> simp
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    · exact contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))
  exact contDiff_euc2ProdToEuc4.comp (h1.prodMk h2)

lemma contDiff_childA_A_parInv (sgn_y : Bool) (o_y ρ_y : ℝ) :
    ContDiff ℝ ∞ (childA_A_parInv sgn_y o_y ρ_y) := by
  have h1 : ContDiff ℝ ∞ (fun q : Euc4 => swarmPuncDiskDiffeo2D.toEquiv.symm (euc4FstCLM q)) :=
    swarmPuncDiskDiffeo2D.contDiff_invFun.comp euc4FstCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun q : Euc4 =>
      WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0, (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)]) := by
    have hEq : (fun q : Euc4 =>
        WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0, (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)]) =
        fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          match i with
          | ⟨0, _⟩ => ρ_y⁻¹ * (euc4SndCLM q) 0
          | ⟨1, _⟩ => (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)) := by
      funext q; ext i; fin_cases i <;> simp
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    · exact contDiff_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).sub contDiff_const)
  exact contDiff_euc2ProdToEuc4.comp (h1.prodMk h2)

lemma childA_A_par_leftInv (sgn_y : Bool) (o_y : ℝ) {ρ_y : ℝ} (hρ : ρ_y ≠ 0) (q : Euc4) :
    childA_A_parInv sgn_y o_y ρ_y (childA_A_par sgn_y o_y ρ_y q) = q := by
  unfold childA_A_parInv childA_A_par
  have hf : euc4FstCLM (euc2ProdToEuc4
      (swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q),
       WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1])) =
      swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q) := by
    ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
  have hs : euc4SndCLM (euc2ProdToEuc4
      (swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q),
       WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1])) =
      WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0, o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1] := by
    ext i; fin_cases i <;> simp [euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
  rw [hf, hs, swarmPuncDiskDiffeo2D.toEquiv.symm_apply_apply]
  have hv : WithLp.toLp 2 ![ρ_y⁻¹ * (ρ_y * (euc4SndCLM q) 0),
      (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * (o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1 - o_y)] =
      euc4SndCLM q := by
    cases sgn_y <;> ext i <;> fin_cases i <;> simp [inv_mul_cancel_left₀ hρ]
  change euc2ProdToEuc4 (euc4FstCLM q, _) = q
  rw [show (WithLp.toLp 2 ![ρ_y⁻¹ * (WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0,
      o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1]) 0,
      (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) *
        ((WithLp.toLp 2 ![ρ_y * (euc4SndCLM q) 0,
          o_y + (if sgn_y then -ρ_y else ρ_y) * (euc4SndCLM q) 1]) 1 - o_y)] : Euc 2) = euc4SndCLM q by
    simpa only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] using hv]
  exact euc2ProdToEuc4_euc4ToEuc2Prod q

lemma childA_A_par_rightInv (sgn_y : Bool) (o_y : ℝ) {ρ_y : ℝ} (hρ : ρ_y ≠ 0) (q : Euc4) :
    childA_A_par sgn_y o_y ρ_y (childA_A_parInv sgn_y o_y ρ_y q) = q := by
  unfold childA_A_par childA_A_parInv
  have hf : euc4FstCLM (euc2ProdToEuc4
      (swarmPuncDiskDiffeo2D.toEquiv.symm (euc4FstCLM q),
       WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0,
         (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)])) =
      swarmPuncDiskDiffeo2D.toEquiv.symm (euc4FstCLM q) := by
    ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
  have hs : euc4SndCLM (euc2ProdToEuc4
      (swarmPuncDiskDiffeo2D.toEquiv.symm (euc4FstCLM q),
       WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0,
         (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)])) =
      WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0,
        (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)] := by
    ext i; fin_cases i <;> simp [euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
  rw [hf, hs, swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
  have hv : WithLp.toLp 2 ![ρ_y * (ρ_y⁻¹ * (euc4SndCLM q) 0),
      o_y + (if sgn_y then -ρ_y else ρ_y) * ((if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y))] =
      euc4SndCLM q := by
    cases sgn_y <;> ext i <;> fin_cases i <;> simp [mul_inv_cancel_left₀ hρ]
  change euc2ProdToEuc4 (euc4FstCLM q, _) = q
  rw [show (WithLp.toLp 2 ![ρ_y * (WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0,
      (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)]) 0,
      o_y + (if sgn_y then -ρ_y else ρ_y) * (WithLp.toLp 2 ![ρ_y⁻¹ * (euc4SndCLM q) 0,
        (if sgn_y then -ρ_y⁻¹ else ρ_y⁻¹) * ((euc4SndCLM q) 1 - o_y)]) 1] : Euc 2) = euc4SndCLM q by
    simpa only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] using hv]
  exact euc2ProdToEuc4_euc4ToEuc2Prod q

lemma childA_A_par_injective (sgn_y : Bool) (o_y : ℝ) {ρ_y : ℝ} (hρ : ρ_y ≠ 0) :
    Function.Injective (childA_A_par sgn_y o_y ρ_y) :=
  Function.LeftInverse.injective (childA_A_par_leftInv sgn_y o_y hρ)

lemma childA_A_par_bijective_fderiv (sgn_y : Bool) (o_y : ℝ) {ρ_y : ℝ} (hρ : ρ_y ≠ 0) (q : Euc4) :
    Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y) q) := by
  have hd1 := (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) q
  have hd2 := (contDiff_childA_A_parInv sgn_y o_y ρ_y).differentiable (by simp) (childA_A_par sgn_y o_y ρ_y q)
  have hcomp : (fderiv ℝ (childA_A_parInv sgn_y o_y ρ_y) (childA_A_par sgn_y o_y ρ_y q)).comp
      (fderiv ℝ (childA_A_par sgn_y o_y ρ_y) q) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp q hd2 hd1]
    have hEq : childA_A_parInv sgn_y o_y ρ_y ∘ childA_A_par sgn_y o_y ρ_y = id :=
      funext (childA_A_par_leftInv sgn_y o_y hρ)
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y) q) := fun v₁ v₂ h => by
    have := congrArg (fun (f : Euc4 →L[ℝ] Euc4) => f v₁) hcomp
    have := congrArg (fun (f : Euc4 →L[ℝ] Euc4) => f v₂) hcomp
    have h1 := congrArg (fderiv ℝ (childA_A_parInv sgn_y o_y ρ_y) (childA_A_par sgn_y o_y ρ_y q)) h
    have hL : ∀ v, fderiv ℝ (childA_A_parInv sgn_y o_y ρ_y) (childA_A_par sgn_y o_y ρ_y q)
        (fderiv ℝ (childA_A_par sgn_y o_y ρ_y) q v) = v := fun v => by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun (f : Euc4 →L[ℝ] Euc4) => f v) hcomp
    rwa [hL v₁, hL v₂] at h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma childA_A_par_fst_norm (sgn_y : Bool) (o_y ρ_y : ℝ) (q : Euc4) :
    ‖euc4FstCLM (childA_A_par sgn_y o_y ρ_y q)‖ = ‖euc4FstCLM q‖ := by
  have hf : euc4FstCLM (childA_A_par sgn_y o_y ρ_y q) = swarmPuncDiskDiffeo2D.toEquiv (euc4FstCLM q) := by
    unfold childA_A_par
    ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
  rw [hf, norm_swarmPuncDiskDiffeo2D]

end ChildACCurveAndAPar

#print axioms childA_rhoRad_strictMono
#print axioms contDiffOn_childA_H2D
#print axioms childA_H2D_bijective_fderiv
#print axioms childA_H2D_injOn
#print axioms childA_cCurvePath_mem_curve
#print axioms childA_A_par_bijective_fderiv

end Poincare4DModern.Core
