import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Shifted Twisted Clifford Torus Model & `v4` Clause 1 Puncture Regularity

Post-composes A4's universal twisted Clifford torus model (`BKKPR15_16_A4_CliffordModel4D`) with
an explicit `C^∞` norm-preserving angular shift diffeomorphism `swarmPsiShift` on
`a4TorusAnnulusDom`:
- `swarmShiftAngle θ = θ + 1/16 - (7/8) * sin θ` (`deriv ≥ 1/8 > 0`, `2π`-equivariant),
- `swarmAngleShift2D z = rotAngle2D (1/16 - (7/8) * (z 1 / ‖z‖)) z` on `Euc 2 \ {0}`,
- `swarmDiskShift2D u` smoothly blending `id` (on `‖u‖ ≤ 1/2`) to `swarmAngleShift2D` (on `‖u‖ ≥ √2/2`).

Key geometric properties obtained simultaneously:
1. `swarmModelStage` is a `SmoothModelSurfaceStage4D` (`genus = 1`) whose core is
   `CliffordTorus 1 \ openPuncture` and meets `ModelWhitneyQuarter` uniquely at
   `cliffordParam 1 (0, 0) = (1, 0, 1, 0)`.
2. `swarmModelPuncture` is an embedded regular `SmoothCap4D` (`bij_fderiv`, globally injective,
   open interior disjoint from `body.thickening`) lying in `{z 0 < 0 ∧ z 2 < 0}`, gluing smoothly
   with `swarmModelStage.baseMap` via radial inversion `(‖u‖^2)⁻¹ • u` on `1/2 < ‖u‖ ≤ 1`
   (matching `P1APreparedStage3Output_v4` Clause 1 verbatim!).
3. `swarmModelMeridianA` and `swarmModelMeridianB` have exact flat cores
   `{‖z₁‖ ≤ 65/64 ∧ z₂ = swarmMeridianNormalA}` and `{z₁ = swarmMeridianNormalB ∧ ‖z₂‖ ≤ 63/64}`
   satisfying `meridian_radius_near` (`< 1/8`) and `meridian_normal_near` (`< 1/8`), are mutually
   disjoint, are pure affine embeddings on `‖u‖ ≤ 1/2`, AND satisfy
   `z 3 > 0` on ALL of `swarmModelMeridianA.framing` and `z 1 > 0` on ALL of
   `swarmModelMeridianB.framing` — hence BOTH entire meridian framings are **100% disjoint** from
   `ModelWhitneyQuarter` AND from `swarmModelPuncture.framing`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary `C^∞` Angular Shift `swarmShiftAngle` & `swarmAngleShift2D` -/

section AngleShift

/-- Explicit `C^∞` `2π`-equivariant circle diffeomorphism shifting `[-1/8, 1/8]` into `(1/32, 1/12)`. -/
def swarmShiftAngle (θ : ℝ) : ℝ :=
  θ + 1 / 16 - (7 / 8 : ℝ) * Real.sin θ

lemma contDiff_swarmShiftAngle : ContDiff ℝ ∞ swarmShiftAngle := by
  unfold swarmShiftAngle
  exact (contDiff_id.add contDiff_const).sub (contDiff_const.mul Real.contDiff_sin)

lemma hasDerivAt_swarmShiftAngle (θ : ℝ) :
    HasDerivAt swarmShiftAngle (1 - (7 / 8 : ℝ) * Real.cos θ) θ := by
  unfold swarmShiftAngle
  have h1 : HasDerivAt (fun t : ℝ => t + 1 / 16) 1 θ := by
    simpa using (hasDerivAt_id θ).add_const (1 / 16 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => (7 / 8 : ℝ) * Real.sin t) ((7 / 8 : ℝ) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (7 / 8 : ℝ)
  exact h1.sub h2

lemma deriv_swarmShiftAngle_ge (θ : ℝ) : (1 / 8 : ℝ) ≤ deriv swarmShiftAngle θ := by
  rw [(hasDerivAt_swarmShiftAngle θ).deriv]
  have hc := (abs_le.mp (Real.abs_cos_le_one θ)).2
  linarith

lemma strictMono_swarmShiftAngle : StrictMono swarmShiftAngle :=
  strictMono_of_deriv_pos fun θ => lt_of_lt_of_le (by norm_num) (deriv_swarmShiftAngle_ge θ)

lemma swarmShiftAngle_add_two_pi (θ : ℝ) :
    swarmShiftAngle (θ + 2 * Real.pi) = swarmShiftAngle θ + 2 * Real.pi := by
  unfold swarmShiftAngle
  rw [Real.sin_add_two_pi]; ring

lemma swarmShiftAngle_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    swarmShiftAngle (θ + k * (2 * Real.pi)) = swarmShiftAngle θ + k * (2 * Real.pi) := by
  unfold swarmShiftAngle
  rw [Real.sin_add_int_mul_two_pi]; ring

lemma swarmShiftAngle_surjective : Function.Surjective swarmShiftAngle := by
  intro y
  have hcont : Continuous swarmShiftAngle := contDiff_swarmShiftAngle.continuous
  have hlo : swarmShiftAngle (y - 2) ≤ y := by
    unfold swarmShiftAngle
    have hs := (abs_le.mp (Real.abs_sin_le_one (y - 2))).1
    linarith
  have hhi : y ≤ swarmShiftAngle (y + 2) := by
    unfold swarmShiftAngle
    have hs := (abs_le.mp (Real.abs_sin_le_one (y + 2))).2
    linarith
  have hmem : y ∈ Set.Icc (swarmShiftAngle (y - 2)) (swarmShiftAngle (y + 2)) := ⟨hlo, hhi⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2) hcont.continuousOn hmem
  exact ⟨θ, hθ⟩

lemma swarmShiftAngle_zero : swarmShiftAngle 0 = 1 / 16 := by
  simp [swarmShiftAngle]

lemma swarmShiftAngle_bounds_on_eighth {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    (1 / 32 : ℝ) < swarmShiftAngle θ ∧ swarmShiftAngle θ < 1 / 12 := by
  have h1 := strictMono_swarmShiftAngle.monotone (abs_le.mp hθ).1
  have h2 := strictMono_swarmShiftAngle.monotone (abs_le.mp hθ).2
  have hsin : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
    Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 8)
  have hlo : (1 / 32 : ℝ) < swarmShiftAngle (-(1 / 8)) := by
    unfold swarmShiftAngle
    rw [Real.sin_neg]
    linarith
  have hhi : swarmShiftAngle (1 / 8) < 1 / 12 := by
    unfold swarmShiftAngle
    linarith
  exact ⟨lt_of_lt_of_le hlo h1, lt_of_le_of_lt h2 hhi⟩

lemma sin_swarmShiftAngle_pos_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    0 < Real.sin (swarmShiftAngle θ) := by
  obtain ⟨hlo, hhi⟩ := swarmShiftAngle_bounds_on_eighth hθ
  have hpi := Real.two_le_pi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma cos_swarmShiftAngle_pos_of_abs_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    0 < Real.cos (swarmShiftAngle θ) := by
  obtain ⟨hlo, hhi⟩ := swarmShiftAngle_bounds_on_eighth hθ
  have hpi := Real.two_le_pi
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- Coordinatewise `C^∞` angular shift on `Euc 2 \ {0}` without `arctan` or branch cuts:
`z = r (cos θ, sin θ) ↦ r (cos (f θ), sin (f θ))` where `f θ = θ + 1/16 - (7/8) sin θ`. -/
def swarmAngleShift2D (z : Euc 2) : Euc 2 :=
  rotAngle2D (1 / 16 - (7 / 8 : ℝ) * (z 1 / ‖z‖)) z

lemma norm_swarmAngleShift2D (z : Euc 2) : ‖swarmAngleShift2D z‖ = ‖z‖ :=
  norm_rotAngle2D _ z

lemma swarmAngleShift2D_smul_pos {r : ℝ} (hr : 0 < r) (u : Euc 2) :
    swarmAngleShift2D (r • u) = r • swarmAngleShift2D u := by
  unfold swarmAngleShift2D
  have hdiv : (r • u) 1 / ‖r • u‖ = u 1 / ‖u‖ := by
    rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le,
      mul_div_mul_left _ _ hr.ne']
  rw [hdiv]
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

lemma swarmAngleShift2D_rotBase (θ : ℝ) :
    swarmAngleShift2D (rotAngle2D θ torusBaseE0) =
      rotAngle2D (swarmShiftAngle θ) torusBaseE0 := by
  unfold swarmAngleShift2D swarmShiftAngle
  have hnorm : ‖rotAngle2D θ torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have h1 : (rotAngle2D θ torusBaseE0) 1 = Real.sin θ := by
    simp [rotAngle2D, torusBaseE0]
  rw [hnorm, h1, div_one, ← rotAngle2D_add]
  congr 1; ring

lemma swarmAngleShift2D_smul_rotBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    swarmAngleShift2D (r • rotAngle2D θ torusBaseE0) =
      r • rotAngle2D (swarmShiftAngle θ) torusBaseE0 := by
  rw [swarmAngleShift2D_smul_pos hr, swarmAngleShift2D_rotBase]

lemma euc2_polar_repr {z : Euc 2} (hz : z ≠ 0) :
    ∃ θ : ℝ, z = ‖z‖ • rotAngle2D θ torusBaseE0 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let w : ℂ := ⟨z 0, z 1⟩
  have hwn : ‖w‖ = ‖z‖ := by
    have h1 := EuclideanSpace.norm_sq_eq z
    rw [Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have h2 : ‖w‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
    nlinarith [norm_nonneg w, norm_nonneg z]
  have hwne : w ≠ 0 := by intro h; rw [h, norm_zero] at hwn; linarith
  refine ⟨w.arg, ?_⟩
  ext i; fin_cases i
  · simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    rw [← hwn, Complex.cos_arg hwne]; change z 0 = ‖w‖ * (z 0 / ‖w‖)
    field_simp [show ‖w‖ ≠ 0 by linarith]
  · simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    rw [← hwn, Complex.sin_arg]; change z 1 = ‖w‖ * (z 1 / ‖w‖)
    field_simp [show ‖w‖ ≠ 0 by linarith]

lemma rotAngle2D_baseE0_eq_iff (a b : ℝ) :
    rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0 ↔
      ∃ k : ℤ, a = b + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hc : Real.cos a = Real.cos b := by
      simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 0) h
    have hs : Real.sin a = Real.sin b := by
      simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) h
    have hexp : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    refine ⟨k, ?_⟩
    have hre := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at hre
    linarith
  · rintro ⟨k, rfl⟩
    ext i; fin_cases i
    · simp [rotAngle2D, torusBaseE0, Real.cos_add_int_mul_two_pi]
    · simp [rotAngle2D, torusBaseE0, Real.sin_add_int_mul_two_pi]

lemma swarmAngleShift2D_injOn : Set.InjOn swarmAngleShift2D {z : Euc 2 | z ≠ 0} := by
  intro z hz w hw hEq
  obtain ⟨θ₁, hθ₁⟩ := euc2_polar_repr hz
  obtain ⟨θ₂, hθ₂⟩ := euc2_polar_repr hw
  have hnorm : ‖z‖ = ‖w‖ := by
    have h := congrArg norm hEq
    rwa [norm_swarmAngleShift2D, norm_swarmAngleShift2D] at h
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [hθ₁, hθ₂, hnorm, swarmAngleShift2D_smul_rotBase (hnorm ▸ hpos),
    swarmAngleShift2D_smul_rotBase (hnorm ▸ hpos)] at hEq
  have hrot := smul_right_injective Euc2 (hnorm ▸ hpos).ne' hEq
  obtain ⟨k, hk⟩ := (rotAngle2D_baseE0_eq_iff _ _).mp hrot
  rw [← swarmShiftAngle_add_int_mul_two_pi] at hk
  have hθ_eq := strictMono_swarmShiftAngle.injective hk
  rw [hθ₁, hθ₂, hnorm, (rotAngle2D_baseE0_eq_iff θ₁ θ₂).mpr ⟨k, hθ_eq⟩]

lemma swarmAngleShift2D_surjOn :
    Set.SurjOn swarmAngleShift2D {z : Euc 2 | z ≠ 0} {w : Euc 2 | w ≠ 0} := by
  intro w hw
  obtain ⟨φ, hφ⟩ := euc2_polar_repr hw
  obtain ⟨θ, hθ⟩ := swarmShiftAngle_surjective φ
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let z : Euc 2 := ‖w‖ • rotAngle2D θ torusBaseE0
  have hz : z ≠ 0 := by
    intro h0
    have hrot1 : ‖rotAngle2D θ torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hn : ‖z‖ = ‖w‖ := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hrot1, mul_one]
    rw [h0, norm_zero] at hn; linarith
  refine ⟨z, hz, ?_⟩
  rw [swarmAngleShift2D_smul_rotBase hpos, hθ, ← hφ]

lemma contDiffOn_swarmAngleShift2D :
    ContDiffOn ℝ ∞ swarmAngleShift2D {z : Euc 2 | z ≠ 0} := by
  intro z hz
  have hnorm : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) z := contDiffAt_norm ℝ hz
  have hu1 : ContDiffAt ℝ ∞ (fun u : Euc 2 => u 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hα : ContDiffAt ℝ ∞ (fun u : Euc 2 => 1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖)) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (hu1.div hnorm (norm_ne_zero_iff.mpr hz)))
  have hcos : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.cos (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖))) z :=
    Real.contDiff_cos.contDiffAt.comp z hα
  have hsin : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.sin (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖))) z :=
    Real.contDiff_sin.contDiffAt.comp z hα
  have hu0 : ContDiffAt ℝ ∞ (fun u : Euc 2 => u 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hEq : swarmAngleShift2D = fun u => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![Real.cos (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖)) * u 0 -
          Real.sin (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖)) * u 1,
        Real.sin (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖)) * u 0 +
          Real.cos (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖)) * u 1] := by
    funext u; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
  fin_cases i
  · exact (hcos.mul hu0).sub (hsin.mul hu1)
  · exact (hsin.mul hu0).add (hcos.mul hu1)

/-- Polar parametrization `(r, θ) ↦ r • (cos θ, sin θ)` on `Euc 2`. -/
private def swarmPolar2D (p : Euc 2) : Euc 2 :=
  p 0 • rotAngle2D (p 1) torusBaseE0

private lemma contDiff_swarmPolar2D : ContDiff ℝ ∞ swarmPolar2D := by
  have hEq : swarmPolar2D = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)] := by
    funext p; ext i; fin_cases i <;> simp [swarmPolar2D, rotAngle2D, torusBaseE0]
  rw [hEq]
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp0.mul (Real.contDiff_cos.comp hp1)
  · exact hp0.mul (Real.contDiff_sin.comp hp1)

private lemma swarmPolar2D_bijective_fderiv {p : Euc 2} (hr : 0 < p 0) :
    Function.Bijective (fderiv ℝ swarmPolar2D p) := by
  have hdiff := contDiff_swarmPolar2D.differentiable (by simp) p
  have hline (k : Fin 2) (val : Euc 2)
      (hd : HasDerivAt (fun t : ℝ => swarmPolar2D (p + t • EuclideanSpace.single k 1)) val 0) :
      fderiv ℝ swarmPolar2D p (EuclideanSpace.single k 1) = val := by
    have hg : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add p
    have h0 : p + (0 : ℝ) • EuclideanSpace.single k 1 = p := by simp
    have hdiff0 : HasFDerivAt swarmPolar2D (fderiv ℝ swarmPolar2D p)
        (p + (0 : ℝ) • EuclideanSpace.single k 1) := by
      rw [h0]; exact hdiff.hasFDerivAt
    have hd' : HasDerivAt (swarmPolar2D ∘ fun t : ℝ => p + t • EuclideanSpace.single k 1) val 0 := hd
    exact (hdiff0.comp_hasDerivAt (0 : ℝ) hg).unique hd'
  have he0 : fderiv ℝ swarmPolar2D p (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![Real.cos (p 1), Real.sin (p 1)] := by
    apply hline 0
    have hcoord (i : Fin 2) : HasDerivAt
        (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 0 1)) i)
        (![Real.cos (p 1), Real.sin (p 1)] i) 0 := by
      fin_cases i
      · change HasDerivAt (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 0 1)) 0)
          (Real.cos (p 1)) 0
        have hEq : (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 0 1)) 0) =
            fun t => (p 0 + t) * Real.cos (p 1) := by
          funext t; simp [swarmPolar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
        rw [hEq]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.cos (p 1))
      · change HasDerivAt (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 0 1)) 1)
          (Real.sin (p 1)) 0
        have hEq : (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 0 1)) 1) =
            fun t => (p 0 + t) * Real.sin (p 1) := by
          funext t; simp [swarmPolar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
        rw [hEq]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).mul_const (Real.sin (p 1))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr hcoord)
  have he1 : fderiv ℝ swarmPolar2D p (EuclideanSpace.single 1 1) =
      WithLp.toLp 2 ![-(p 0 * Real.sin (p 1)), p 0 * Real.cos (p 1)] := by
    apply hline 1
    have hcoord (i : Fin 2) : HasDerivAt
        (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 1 1)) i)
        (![-(p 0 * Real.sin (p 1)), p 0 * Real.cos (p 1)] i) 0 := by
      fin_cases i
      · change HasDerivAt (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 1 1)) 0)
          (-(p 0 * Real.sin (p 1))) 0
        have hEq : (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 1 1)) 0) =
            fun t => p 0 * Real.cos (p 1 + t) := by
          funext t; simp [swarmPolar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
        rw [hEq]
        have hd := (Real.hasDerivAt_cos (p 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
        simpa [mul_neg] using hd.const_mul (p 0)
      · change HasDerivAt (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 1 1)) 1)
          (p 0 * Real.cos (p 1)) 0
        have hEq : (fun t : ℝ => (swarmPolar2D (p + t • EuclideanSpace.single 1 1)) 1) =
            fun t => p 0 * Real.sin (p 1 + t) := by
          funext t; simp [swarmPolar2D, rotAngle2D, torusBaseE0, EuclideanSpace.single]
        rw [hEq]
        have hd := (Real.hasDerivAt_sin (p 1 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
        simpa using hd.const_mul (p 0)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr hcoord)
  have hinj : Function.Injective (fderiv ℝ swarmPolar2D p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
    have h0 : v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1)) = 0 := by
      simpa using congrArg (fun u : Euc 2 => u 0) hv
    have h1 : v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1)) = 0 := by
      simpa using congrArg (fun u : Euc 2 => u 1) hv
    have hcs := Real.cos_sq_add_sin_sq (p 1)
    have hv0 : v 0 = 0 := by
      have : v 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) = 0 := by
        calc v 0 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2)
            = Real.cos (p 1) * (v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1))) +
              Real.sin (p 1) * (v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1))) := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [hcs, mul_one] at this; exact this
    have hv1 : v 1 = 0 := by
      have : p 0 * v 1 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2) = 0 := by
        calc p 0 * v 1 * (Real.cos (p 1) ^ 2 + Real.sin (p 1) ^ 2)
            = -Real.sin (p 1) * (v 0 * Real.cos (p 1) + v 1 * -(p 0 * Real.sin (p 1))) +
              Real.cos (p 1) * (v 0 * Real.sin (p 1) + v 1 * (p 0 * Real.cos (p 1))) := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [hcs, mul_one] at this
      exact (mul_eq_zero.mp this).resolve_left hr.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swarmAngleShift2D_bijective_fderiv {z : Euc 2} (hz : z ≠ 0) :
    Function.Bijective (fderiv ℝ swarmAngleShift2D z) := by
  obtain ⟨θ, hθ⟩ := euc2_polar_repr hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let p : Euc 2 := WithLp.toLp 2 ![‖z‖, θ]
  let G : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![q 0, swarmShiftAngle (q 1)]
  have hp0 : p 0 = ‖z‖ := rfl
  have hp1 : p 1 = θ := rfl
  have hpol_p : swarmPolar2D p = z := by
    rw [swarmPolar2D, hp0, hp1, ← hθ]
  have hG_cd : ContDiff ℝ ∞ G := by
    have hp0_cd : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1_cd : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hp0_cd
    · exact contDiff_swarmShiftAngle.comp hp1_cd
  have hG_bij : Function.Bijective (fderiv ℝ G p) := by
    have hdiff := hG_cd.differentiable (by simp) p
    have hline (k : Fin 2) (val : Euc 2)
        (hd : HasDerivAt (fun t : ℝ => G (p + t • EuclideanSpace.single k 1)) val 0) :
        fderiv ℝ G p (EuclideanSpace.single k 1) = val := by
      have hg : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add p
      have h0 : p + (0 : ℝ) • EuclideanSpace.single k 1 = p := by simp
      have hdiff0 : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • EuclideanSpace.single k 1) := by
        rw [h0]; exact hdiff.hasFDerivAt
      have hd' : HasDerivAt (G ∘ fun t : ℝ => p + t • EuclideanSpace.single k 1) val 0 := hd
      exact (hdiff0.comp_hasDerivAt (0 : ℝ) hg).unique hd'
    have he0 : fderiv ℝ G p (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      apply hline 0
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 0 1)) 0) 1 0
        have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 0 1)) 0) = fun t => p 0 + t := by
          funext t; simp [G, EuclideanSpace.single]
        rw [hEq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 0 1)) 1) 0 0
        have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 0 1)) 1) =
            fun _ => swarmShiftAngle (p 1) := by
          funext t; simp [G, EuclideanSpace.single]
        rw [hEq]; exact hasDerivAt_const 0 _
    have he1 : fderiv ℝ G p (EuclideanSpace.single 1 1) =
        WithLp.toLp 2 ![(0 : ℝ), 1 - (7 / 8 : ℝ) * Real.cos (p 1)] := by
      apply hline 1
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 0) 0 0
        have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 0) = fun _ => p 0 := by
          funext t; simp [G, EuclideanSpace.single]
        rw [hEq]; exact hasDerivAt_const 0 _
      · change HasDerivAt (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 1)
          (1 - (7 / 8 : ℝ) * Real.cos (p 1)) 0
        have hEq : (fun t : ℝ => (G (p + t • EuclideanSpace.single 1 1)) 1) =
            swarmShiftAngle ∘ fun t => p 1 + t := by
          funext t; simp [G, EuclideanSpace.single]
        rw [hEq]
        have hd := (hasDerivAt_swarmShiftAngle (p 1 + 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
        simpa [add_zero, mul_one] using hd
    have hpos : 0 < 1 - (7 / 8 : ℝ) * Real.cos (p 1) := by
      have hc := (abs_le.mp (Real.abs_cos_le_one (p 1))).2; linarith
    have hinj : Function.Injective (fderiv ℝ G p) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv_dec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv_dec, map_add, map_smul, map_smul, he0, he1] at hv
      have h0 : v 0 = 0 := by simpa using congrArg (fun u : Euc 2 => u 0) hv
      have h1 : v 1 * (1 - (7 / 8 : ℝ) * Real.cos (p 1)) = 0 := by
        simpa using congrArg (fun u : Euc 2 => u 1) hv
      have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev : (swarmAngleShift2D ∘ swarmPolar2D) =ᶠ[𝓝 p] (swarmPolar2D ∘ G) := by
    have hopen : IsOpen {q : Euc 2 | 0 < q 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < p 0 by rwa [hp0])] with q hq
    change swarmAngleShift2D (q 0 • rotAngle2D (q 1) torusBaseE0) =
      q 0 • rotAngle2D (swarmShiftAngle (q 1)) torusBaseE0
    exact swarmAngleShift2D_smul_rotBase hq (q 1)
  have hf_diff : DifferentiableAt ℝ swarmAngleShift2D z :=
    (contDiffOn_swarmAngleShift2D.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hcomp_eq : (fderiv ℝ swarmAngleShift2D z).comp (fderiv ℝ swarmPolar2D p) =
      (fderiv ℝ swarmPolar2D (G p)).comp (fderiv ℝ G p) := by
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p (by rwa [hpol_p]) (contDiff_swarmPolar2D.differentiable (by simp) p),
      fderiv_comp p (contDiff_swarmPolar2D.differentiable (by simp) (G p))
        (hG_cd.differentiable (by simp) p), hpol_p] at h1
    exact h1
  have hRHS_bij : Function.Bijective ((fderiv ℝ swarmPolar2D (G p)).comp (fderiv ℝ G p)) :=
    (swarmPolar2D_bijective_fderiv (show 0 < (G p) 0 by simpa [G, hp0] using hr)).comp hG_bij
  have hL_bij : Function.Bijective (fderiv ℝ swarmPolar2D p) :=
    swarmPolar2D_bijective_fderiv (by rwa [hp0])
  rw [← hcomp_eq] at hRHS_bij
  constructor
  · intro u v huv
    obtain ⟨u', rfl⟩ := hL_bij.2 u
    obtain ⟨v', rfl⟩ := hL_bij.2 v
    exact congrArg (fderiv ℝ swarmPolar2D p) (hRHS_bij.1 huv)
  · intro y
    obtain ⟨x, hx⟩ := hRHS_bij.2 y
    exact ⟨fderiv ℝ swarmPolar2D p x, hx⟩

/-! ## Section 2: Global `C^∞` Norm-Preserving Disc Diffeomorphism `swarmDiskShift2D` -/

/-- Smooth radial cutoff equal to `0` on `‖u‖ ≤ 1/2` and `1` on `‖u‖ ≥ √2/2`. -/
def swarmDiskCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * (r - 1 / 4))

lemma swarmDiskCutoff_zero_of_le {r : ℝ} (hr : r ≤ 1 / 4) : swarmDiskCutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma swarmDiskCutoff_one_of_ge {r : ℝ} (hr : 1 / 2 ≤ r) : swarmDiskCutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma swarmDiskCutoff_mem_Icc (r : ℝ) : 0 ≤ swarmDiskCutoff r ∧ swarmDiskCutoff r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Global `C^∞` norm-preserving diffeomorphism of `Euc 2` equal to `id` on `‖u‖ ≤ 1/2`
and agreeing with `swarmAngleShift2D` on `‖u‖ ≥ √2/2` (in particular on `S¹`). -/
def swarmDiskShift2D (u : Euc 2) : Euc 2 :=
  if u = 0 then 0 else
    rotAngle2D (swarmDiskCutoff (‖u‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (u 1 / ‖u‖))) u

lemma norm_swarmDiskShift2D (u : Euc 2) : ‖swarmDiskShift2D u‖ = ‖u‖ := by
  unfold swarmDiskShift2D
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte, norm_rotAngle2D]

lemma swarmDiskShift2D_eq_self {u : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    swarmDiskShift2D u = u := by
  unfold swarmDiskShift2D
  by_cases h0 : u = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [swarmDiskCutoff_zero_of_le (by nlinarith [norm_nonneg u]), zero_mul]
    ext i; fin_cases i <;> simp [rotAngle2D]

lemma swarmDiskShift2D_eq_angleShift {u : Euc 2} (hu : 1 / 2 ≤ ‖u‖ ^ 2) :
    swarmDiskShift2D u = swarmAngleShift2D u := by
  have h0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  unfold swarmDiskShift2D swarmAngleShift2D
  simp only [h0, ↓reduceIte, swarmDiskCutoff_one_of_ge hu, one_mul]

lemma swarmDiskShift2D_on_sphere {u : Euc 2} (hu : ‖u‖ = 1) :
    swarmDiskShift2D u = swarmAngleShift2D u :=
  swarmDiskShift2D_eq_angleShift (by rw [hu]; norm_num)

lemma contDiff_swarmDiskShift2D : ContDiff ℝ ∞ swarmDiskShift2D := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmDiskShift2D =ᶠ[𝓝 u] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with w hw
      exact swarmDiskShift2D_eq_self hw.le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · push Not at hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    let F : Euc 2 → Euc 2 := fun w =>
      rotAngle2D (swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) w
    have hev : swarmDiskShift2D =ᶠ[𝓝 u] F := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [swarmDiskShift2D, F, hw]
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖) u := contDiffAt_norm ℝ hne
    have hsq : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) u := hnorm.pow 2
    have hcut : ContDiffAt ℝ ∞ (fun w : Euc 2 => swarmDiskCutoff (‖w‖ ^ 2)) u :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt.comp u hsq
    have hu0 : ContDiffAt ℝ ∞ (fun w : Euc 2 => w 0) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
    have hu1 : ContDiffAt ℝ ∞ (fun w : Euc 2 => w 1) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
    have hα : ContDiffAt ℝ ∞
        (fun w : Euc 2 => swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) u :=
      hcut.mul (contDiffAt_const.sub (contDiffAt_const.mul (hu1.div hnorm (norm_ne_zero_iff.mpr hne))))
    have hcos := Real.contDiff_cos.contDiffAt.comp u hα
    have hsin := Real.contDiff_sin.contDiffAt.comp u hα
    have hFEq : F = fun w => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) * w 0 -
            Real.sin (swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) * w 1,
          Real.sin (swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) * w 0 +
            Real.cos (swarmDiskCutoff (‖w‖ ^ 2) * (1 / 16 - (7 / 8 : ℝ) * (w 1 / ‖w‖))) * w 1] := by
      funext w; ext i; fin_cases i <;> rfl
    have hF : ContDiffAt ℝ ∞ F u := by
      rw [hFEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hcos.mul hu0).sub (hsin.mul hu1)
      · exact (hsin.mul hu0).add (hcos.mul hu1)
    exact hF.congr_of_eventuallyEq hev

private def swarmDiskAngle (r θ : ℝ) : ℝ :=
  θ + swarmDiskCutoff (r ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin θ)

private lemma strictMono_swarmDiskAngle (r : ℝ) : StrictMono (swarmDiskAngle r) := by
  refine strictMono_of_deriv_pos fun θ => ?_
  have hd : HasDerivAt (swarmDiskAngle r)
      (1 + swarmDiskCutoff (r ^ 2) * (-(7 / 8 : ℝ) * Real.cos θ)) θ := by
    unfold swarmDiskAngle
    have h1 := hasDerivAt_id θ
    have h2 : HasDerivAt (fun t : ℝ => 1 / 16 - (7 / 8 : ℝ) * Real.sin t)
        (-(7 / 8 : ℝ) * Real.cos θ) θ := by
      have hsub := (hasDerivAt_const θ (1 / 16 : ℝ)).fun_sub
        ((Real.hasDerivAt_sin θ).const_mul (7 / 8 : ℝ))
      exact hsub.congr_deriv (by ring)
    exact h1.fun_add (h2.const_mul _)
  rw [hd.deriv]
  obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc (r ^ 2)
  have hcos := abs_le.mp (Real.abs_cos_le_one θ)
  nlinarith

private lemma swarmDiskAngle_surjective (r : ℝ) : Function.Surjective (swarmDiskAngle r) := by
  intro y
  have hcont : Continuous (swarmDiskAngle r) := by
    unfold swarmDiskAngle
    exact continuous_id.add (continuous_const.mul (continuous_const.sub (continuous_const.mul Real.continuous_sin)))
  obtain ⟨hc0, hc1⟩ := swarmDiskCutoff_mem_Icc (r ^ 2)
  have hlo : swarmDiskAngle r (y - 2) ≤ y := by
    unfold swarmDiskAngle
    have hs := abs_le.mp (Real.abs_sin_le_one (y - 2))
    nlinarith
  have hhi : y ≤ swarmDiskAngle r (y + 2) := by
    unfold swarmDiskAngle
    have hs := abs_le.mp (Real.abs_sin_le_one (y + 2))
    nlinarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2) hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨θ, hθ⟩

lemma swarmDiskShift2D_smul_rotBase {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    swarmDiskShift2D (r • rotAngle2D θ torusBaseE0) =
      r • rotAngle2D (swarmDiskAngle r θ) torusBaseE0 := by
  have hrot1 : ‖rotAngle2D θ torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hn : ‖r • rotAngle2D θ torusBaseE0‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hrot1, mul_one]
  have hne : r • rotAngle2D θ torusBaseE0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; linarith
  have h1 : (r • rotAngle2D θ torusBaseE0) 1 / ‖r • rotAngle2D θ torusBaseE0‖ = Real.sin θ := by
    rw [hn, PiLp.smul_apply, smul_eq_mul, show (rotAngle2D θ torusBaseE0) 1 = Real.sin θ by
      simp [rotAngle2D, torusBaseE0], mul_div_cancel_left₀ _ hr.ne']
  unfold swarmDiskShift2D swarmDiskAngle
  simp only [hne, ↓reduceIte]
  rw [h1, hn]
  have hsmul (a : ℝ) (v : Euc 2) : rotAngle2D a (r • v) = r • rotAngle2D a v := by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  rw [hsmul, ← rotAngle2D_add]
  congr 2; ring

lemma swarmDiskShift2D_bijective : Function.Bijective swarmDiskShift2D := by
  constructor
  · intro u v hEq
    have hn : ‖u‖ = ‖v‖ := by
      have h := congrArg norm hEq
      rwa [norm_swarmDiskShift2D, norm_swarmDiskShift2D] at h
    by_cases hu : u = 0
    · have hv : v = 0 := norm_eq_zero.mp (by rw [← hn, hu, norm_zero])
      rw [hu, hv]
    · have hv : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; exact hu (norm_eq_zero.mp hn)
      have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      obtain ⟨θ₁, hθ₁⟩ := euc2_polar_repr hu
      obtain ⟨θ₂, hθ₂⟩ := euc2_polar_repr hv
      rw [hθ₁, hθ₂, ← hn, swarmDiskShift2D_smul_rotBase hpos,
        swarmDiskShift2D_smul_rotBase hpos] at hEq
      have hrot := smul_right_injective Euc2 hpos.ne' hEq
      obtain ⟨k, hk⟩ := (rotAngle2D_baseE0_eq_iff _ _).mp hrot
      have hper : swarmDiskAngle ‖u‖ (θ₂ + k * (2 * Real.pi)) =
          swarmDiskAngle ‖u‖ θ₂ + k * (2 * Real.pi) := by
        unfold swarmDiskAngle; rw [Real.sin_add_int_mul_two_pi]; ring
      rw [← hper] at hk
      have hθ_eq := (strictMono_swarmDiskAngle ‖u‖).injective hk
      rw [hθ₁, hθ₂, ← hn, (rotAngle2D_baseE0_eq_iff θ₁ θ₂).mpr ⟨k, hθ_eq⟩]
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [swarmDiskShift2D, hw]⟩
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      obtain ⟨φ, hφ⟩ := euc2_polar_repr hw
      obtain ⟨θ, hθ⟩ := swarmDiskAngle_surjective ‖w‖ φ
      refine ⟨‖w‖ • rotAngle2D θ torusBaseE0, ?_⟩
      rw [swarmDiskShift2D_smul_rotBase hpos, hθ, ← hφ]

/-! ## Section 3: 4D Angular-Shift Chart `swarmPsiShift` & Shifted Clifford Model -/

private lemma euc4FstCLM_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4FstCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]

private lemma euc4SndCLM_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]

private lemma a4TorusAnnulusDom_of_mem_tubNhd {z : Euc4} (hz : z ∈ DiffTop.cliffordTubularNhd 1) :
    z ∈ a4TorusAnnulusDom := by
  have h1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) = ‖euc4FstCLM z‖ := by
    rw [← euc4FstCLM_norm_sq z, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) = ‖euc4SndCLM z‖ := by
    rw [← euc4SndCLM_norm_sq z, Real.sqrt_sq (norm_nonneg _)]
  have hlt : (‖euc4FstCLM z‖ - 1) ^ 2 + (‖euc4SndCLM z‖ - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    simpa [DiffTop.cliffordTubularNhd, h1, h2] using hz
  exact ⟨by nlinarith [sq_nonneg (‖euc4SndCLM z‖ - 1)],
    by nlinarith [sq_nonneg (‖euc4SndCLM z‖ - 1)],
    by nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1)],
    by nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1)]⟩

/-- Coordinatewise 4D angular shift `(z₁, z₂) ↦ (swarmAngleShift2D z₁, swarmAngleShift2D z₂)`. -/
def swarmPsiShift (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (swarmAngleShift2D (euc4FstCLM z), swarmAngleShift2D (euc4SndCLM z))

lemma swarmPsiShift_norms (z : Euc4) :
    ‖euc4FstCLM (swarmPsiShift z)‖ = ‖euc4FstCLM z‖ ∧
    ‖euc4SndCLM (swarmPsiShift z)‖ = ‖euc4SndCLM z‖ := by
  change ‖(euc4ToEuc2Prod (swarmPsiShift z)).1‖ = _ ∧ ‖(euc4ToEuc2Prod (swarmPsiShift z)).2‖ = _
  simp [swarmPsiShift, norm_swarmAngleShift2D]

lemma swarmPsiShift_mem_a4Dom {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    swarmPsiShift z ∈ a4TorusAnnulusDom := by
  obtain ⟨h1, h2⟩ := swarmPsiShift_norms z
  exact ⟨h1.symm ▸ hz.1, h1.symm ▸ hz.2.1, h2.symm ▸ hz.2.2.1, h2.symm ▸ hz.2.2.2⟩

lemma swarmPsiShift_mem_tubNhd {z : Euc4} (hz : z ∈ DiffTop.cliffordTubularNhd 1) :
    swarmPsiShift z ∈ DiffTop.cliffordTubularNhd 1 := by
  have hsq1 : (swarmPsiShift z 0) ^ 2 + (swarmPsiShift z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    rw [← euc4FstCLM_norm_sq, ← euc4FstCLM_norm_sq, (swarmPsiShift_norms z).1]
  have hsq2 : (swarmPsiShift z 2) ^ 2 + (swarmPsiShift z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
    rw [← euc4SndCLM_norm_sq, ← euc4SndCLM_norm_sq, (swarmPsiShift_norms z).2]
  change (Real.sqrt ((swarmPsiShift z 0) ^ 2 + (swarmPsiShift z 1) ^ 2) - 1) ^ 2 +
    (Real.sqrt ((swarmPsiShift z 2) ^ 2 + (swarmPsiShift z 3) ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2
  rw [hsq1, hsq2]; exact hz

lemma norm_swarmPsiShift (z : Euc4) : ‖swarmPsiShift z‖ = ‖z‖ := by
  have hsq : ‖swarmPsiShift z‖ ^ 2 = ‖z‖ ^ 2 := by
    obtain ⟨h1, h2⟩ := swarmPsiShift_norms z
    have hA : ‖swarmPsiShift z‖ ^ 2 =
        ‖euc4FstCLM (swarmPsiShift z)‖ ^ 2 + ‖euc4SndCLM (swarmPsiShift z)‖ ^ 2 := by
      rw [euc4FstCLM_norm_sq, euc4SndCLM_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]; ring
    have hB : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [euc4FstCLM_norm_sq, euc4SndCLM_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]; ring
    rw [hA, hB, h1, h2]
  nlinarith [norm_nonneg (swarmPsiShift z), norm_nonneg z]

lemma swarmPsiShift_mem_ball2 {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    swarmPsiShift z ∈ Metric.ball (0 : Euc4) 2 := by
  simpa [Metric.mem_ball, dist_zero_right, norm_swarmPsiShift] using hz

lemma swarmPsiShift_image_cliffordTorus :
    swarmPsiShift '' DiffTop.CliffordTorus 1 = DiffTop.CliffordTorus 1 := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    have hsq1 : (swarmPsiShift z 0) ^ 2 + (swarmPsiShift z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      rw [← euc4FstCLM_norm_sq, ← euc4FstCLM_norm_sq, (swarmPsiShift_norms z).1]
    have hsq2 : (swarmPsiShift z 2) ^ 2 + (swarmPsiShift z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [← euc4SndCLM_norm_sq, ← euc4SndCLM_norm_sq, (swarmPsiShift_norms z).2]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro hw
    have hn1 : ‖euc4FstCLM w‖ = 1 := by
      have hsq : ‖euc4FstCLM w‖ ^ 2 = 1 := by rw [euc4FstCLM_norm_sq]; linarith [hw.1]
      nlinarith [norm_nonneg (euc4FstCLM w)]
    have hn2 : ‖euc4SndCLM w‖ = 1 := by
      have hsq : ‖euc4SndCLM w‖ ^ 2 = 1 := by rw [euc4SndCLM_norm_sq]; linarith [hw.2]
      nlinarith [norm_nonneg (euc4SndCLM w)]
    obtain ⟨u₁, _, hu₁⟩ := swarmAngleShift2D_surjOn (norm_pos_iff.mp (by linarith : 0 < ‖euc4FstCLM w‖))
    obtain ⟨u₂, _, hu₂⟩ := swarmAngleShift2D_surjOn (norm_pos_iff.mp (by linarith : 0 < ‖euc4SndCLM w‖))
    let z := euc2ProdToEuc4 (u₁, u₂)
    have hzu1 : ‖u₁‖ = 1 := by rw [← norm_swarmAngleShift2D u₁, hu₁, hn1]
    have hzu2 : ‖u₂‖ = 1 := by rw [← norm_swarmAngleShift2D u₂, hu₂, hn2]
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · have h := EuclideanSpace.norm_sq_eq u₁
      rw [Fin.sum_univ_two, hzu1] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      change u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 ^ 2; linarith
    · have h := EuclideanSpace.norm_sq_eq u₂
      rw [Fin.sum_univ_two, hzu2] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      change u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 ^ 2; linarith
    · unfold swarmPsiShift
      change euc2ProdToEuc4 (swarmAngleShift2D (euc4ToEuc2Prod z).1,
        swarmAngleShift2D (euc4ToEuc2Prod z).2) = w
      rw [show (euc4ToEuc2Prod z).1 = u₁ by simp [z], show (euc4ToEuc2Prod z).2 = u₂ by simp [z],
        hu₁, hu₂]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w

lemma swarmPsiShift_smooth : ContDiffOn ℝ ∞ swarmPsiShift a4TorusAnnulusDom := by
  unfold swarmPsiShift
  have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => swarmAngleShift2D (euc4FstCLM z)) a4TorusAnnulusDom :=
    contDiffOn_swarmAngleShift2D.comp euc4FstCLM.contDiff.contDiffOn fun z hz =>
      norm_pos_iff.mp (by linarith [hz.1])
  have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => swarmAngleShift2D (euc4SndCLM z)) a4TorusAnnulusDom :=
    contDiffOn_swarmAngleShift2D.comp euc4SndCLM.contDiff.contDiffOn fun z hz =>
      norm_pos_iff.mp (by linarith [hz.2.2.1])
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)

lemma swarmPsiShift_injOn : Set.InjOn swarmPsiShift a4TorusAnnulusDom := by
  intro x hx y hy hEq
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [swarmPsiShift, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  have hu1 := swarmAngleShift2D_injOn (norm_pos_iff.mp (by linarith [hx.1]))
    (norm_pos_iff.mp (by linarith [hy.1])) h1
  have hu2 := swarmAngleShift2D_injOn (norm_pos_iff.mp (by linarith [hx.2.2.1]))
    (norm_pos_iff.mp (by linarith [hy.2.2.1])) h2
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
  exact congrArg euc2ProdToEuc4 (Prod.ext hu1 hu2)

lemma swarmPsiShift_bijective_fderiv {z : Euc4} (hz : z ∈ a4TorusAnnulusDom) :
    Function.Bijective (fderiv ℝ swarmPsiShift z) := by
  have hz1 : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
  have hz2 : euc4SndCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.2.1])
  have hd1 : DifferentiableAt ℝ swarmAngleShift2D (euc4FstCLM z) :=
    (contDiffOn_swarmAngleShift2D.contDiffAt (isOpen_ne.mem_nhds hz1)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ swarmAngleShift2D (euc4SndCLM z) :=
    (contDiffOn_swarmAngleShift2D.contDiffAt (isOpen_ne.mem_nhds hz2)).differentiableAt (by simp)
  have hBij1 := swarmAngleShift2D_bijective_fderiv hz1
  have hBij2 := swarmAngleShift2D_bijective_fderiv hz2
  have hfderiv : HasFDerivAt swarmPsiShift
      (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ swarmAngleShift2D (euc4FstCLM z)).comp euc4FstCLM).prod
         ((fderiv ℝ swarmAngleShift2D (euc4SndCLM z)).comp euc4SndCLM))) z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z
      ((hd1.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).prodMk
       (hd2.hasFDerivAt.comp z euc4SndCLM.hasFDerivAt))
  rw [hfderiv.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
      (((fderiv ℝ swarmAngleShift2D (euc4FstCLM z)).comp euc4FstCLM).prod
       ((fderiv ℝ swarmAngleShift2D (euc4SndCLM z)).comp euc4SndCLM))) := by
    intro u v hEq
    have ha := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have hb := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4] at ha hb
    have h1 := hBij1.1 ha
    have h2 := hBij2.1 hb
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod u, ← euc2ProdToEuc4_euc4ToEuc2Prod v]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Open 4D chart `swarmPsiShift` on `a4TorusAnnulusDom`. -/
def swarmPsiShiftChart : OpenChart4D_A4 Euc4 where
  map := swarmPsiShift
  dom := a4TorusAnnulusDom
  isOpen_dom := isOpen_a4TorusAnnulusDom
  smooth_on := swarmPsiShift_smooth.contMDiffOn
  regular := fun _ hz => by simpa [chartAt_self_eq] using swarmPsiShift_bijective_fderiv hz
  injective := swarmPsiShift_injOn

private lemma a4ModelStage_thickening_subset_a4Dom :
    a4ModelStage.toThickened.thickening ⊆ a4TorusAnnulusDom :=
  fun _ hz => a4TorusAnnulusDom_of_mem_tubNhd (a4ModelStage_thickening_subset_tubNhd hz)

/-- Shifted Euclidean Clifford boundary `S¹ × D² → Euc4`. -/
def swarmModelBoundary : FramedDiskBoundary Euc4 ∅ :=
  swarmPsiShiftChart.boundary a4ModelBoundary
    (a4ModelStage.toThickened.bdry_subset.trans a4ModelStage_thickening_subset_a4Dom)
    (disjoint_empty _)

/-- Shifted Euclidean genus-1 smooth punctured Clifford torus model stage. -/
def swarmModelStage : SmoothModelSurfaceStage4D swarmModelBoundary :=
  swarmPsiShiftChart.stage a4ModelStage a4ModelStage_thickening_subset_a4Dom
    (disjoint_empty _) (fun _ => rfl)

@[simp] lemma swarmModelStage_genus : swarmModelStage.toThickened.genus = 1 := rfl

abbrev swarmModelIdx0 : Fin swarmModelStage.toThickened.genus :=
  (0 : Fin 1).cast swarmModelStage_genus.symm

lemma swarmModelStage_thickening_subset_tubNhd :
    swarmModelStage.toThickened.thickening ⊆ DiffTop.cliffordTubularNhd 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact swarmPsiShift_mem_tubNhd (a4ModelStage_thickening_subset_tubNhd hz)

lemma swarmModelStage_thickening_subset_ball2 :
    swarmModelStage.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨z, hz, rfl⟩
  exact swarmPsiShift_mem_ball2 (a4ModelStage_thickening_subset_ball2 hz)

/-! ## Section 4: Shifted Regular Embedded Puncture Cap (`SmoothCap4D`) & Radial Seam -/

/-- Smooth 2D radial clamp equal to `id` on `‖u‖ ≤ √2` and norm `< √3` everywhere. -/
private def swarmPuncClampU (u : Euc 2) : Euc 2 :=
  Real.smoothTransition (3 - ‖u‖ ^ 2) • u

/-- Smooth 2D radial clamp equal to `id` on `‖v‖ ≤ √3` and norm `< 2` everywhere. -/
private def swarmPuncClampV (v : Euc 2) : Euc 2 :=
  Real.smoothTransition (4 - ‖v‖ ^ 2) • v

private lemma contDiff_euc2_norm_sq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
  have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
    funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

private lemma contDiff_swarmPuncClampU : ContDiff ℝ ∞ swarmPuncClampU :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_euc2_norm_sq)).smul contDiff_id

private lemma contDiff_swarmPuncClampV : ContDiff ℝ ∞ swarmPuncClampV :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_euc2_norm_sq)).smul contDiff_id

private lemma swarmPuncClampU_eq_self {u : Euc 2} (hu : ‖u‖ ^ 2 ≤ 2) :
    swarmPuncClampU u = u := by
  simp [swarmPuncClampU, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 3 - ‖u‖ ^ 2)]

private lemma swarmPuncClampV_eq_self {v : Euc 2} (hv : ‖v‖ ^ 2 ≤ 3) :
    swarmPuncClampV v = v := by
  simp [swarmPuncClampV, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 - ‖v‖ ^ 2)]

private lemma swarmPuncClampU_norm_lt (u : Euc 2) : ‖swarmPuncClampU u‖ < 2 := by
  by_cases h : ‖u‖ ^ 2 < 3
  · rw [swarmPuncClampU, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have h1 := Real.smoothTransition.le_one (3 - ‖u‖ ^ 2)
    nlinarith [norm_nonneg u]
  · push Not at h
    rw [swarmPuncClampU, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]
    norm_num

private lemma swarmPuncClampV_norm_lt (v : Euc 2) : ‖swarmPuncClampV v‖ < 2 := by
  by_cases h : ‖v‖ ^ 2 < 4
  · rw [swarmPuncClampV, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have h1 := Real.smoothTransition.le_one (4 - ‖v‖ ^ 2)
    nlinarith [norm_nonneg v]
  · push Not at h
    rw [swarmPuncClampV, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]
    norm_num

/-- Unshifted raw puncture map clamped strictly outside `StandardHandle` (`‖u‖ < √2, ‖v‖ < √3`),
mapping ALL of `Euc4` smoothly into `a4TorusAnnulusDom ∩ Metric.ball 0 2`. -/
def swarmRawPunctureExt (z : Euc4) : Euc4 :=
  let q := (1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)
  let v := swarmPuncClampV (euc4SndCLM z)
  euc2ProdToEuc4
    ((1 + (v 0 + v 1) / 64) • (-(chordS1 (q 0))),
     (1 + (v 0 - v 1) / 64) • (-(chordS1 (q 1))))

/-- Global `C^∞` extension map for the shifted puncture disc, mapping all of `Euc4` into `ball 0 2`. -/
def swarmModelPunctureExt (z : Euc4) : Euc4 :=
  swarmPsiShift (swarmRawPunctureExt z)

private lemma swarmRawPunctureExt_mem_dom_and_ball2 (z : Euc4) :
    swarmRawPunctureExt z ∈ a4TorusAnnulusDom ∧
    swarmRawPunctureExt z ∈ Metric.ball (0 : Euc4) 2 := by
  let q := (1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)
  let v := swarmPuncClampV (euc4SndCLM z)
  have hqi (i : Fin 2) : |q i| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)] at h
    linarith [swarmPuncClampU_norm_lt (euc4FstCLM z)]
  have hvi (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (swarmPuncClampV_norm_lt (euc4SndCLM z))
  have hv0 := abs_lt.mp (hvi 0)
  have hv1 := abs_lt.mp (hvi 1)
  have hr1p : 0 < 1 + (v 0 + v 1) / 64 := by linarith
  have hr2p : 0 < 1 + (v 0 - v 1) / 64 := by linarith
  have hn1 : ‖euc4FstCLM (swarmRawPunctureExt z)‖ = 1 + (v 0 + v 1) / 64 := by
    change ‖(euc4ToEuc2Prod (swarmRawPunctureExt z)).1‖ = _
    simp only [swarmRawPunctureExt, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg]
    rw [show ‖chordS1 (((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) 0)‖ = 1 from norm_chordS1 (hqi 0),
      mul_one]
    exact Real.norm_of_nonneg hr1p.le
  have hn2 : ‖euc4SndCLM (swarmRawPunctureExt z)‖ = 1 + (v 0 - v 1) / 64 := by
    change ‖(euc4ToEuc2Prod (swarmRawPunctureExt z)).2‖ = _
    simp only [swarmRawPunctureExt, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg]
    rw [show ‖chordS1 (((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) 1)‖ = 1 from norm_chordS1 (hqi 1),
      mul_one]
    exact Real.norm_of_nonneg hr2p.le
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖swarmRawPunctureExt z‖ ^ 2 =
      ‖euc4FstCLM (swarmRawPunctureExt z)‖ ^ 2 + ‖euc4SndCLM (swarmRawPunctureExt z)‖ ^ 2 := by
    rw [euc4FstCLM_norm_sq, euc4SndCLM_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]; ring
  rw [hn1, hn2] at hsq
  nlinarith [norm_nonneg (swarmRawPunctureExt z)]

private lemma contDiff_swarmRawPunctureExt : ContDiff ℝ ∞ swarmRawPunctureExt := by
  have hq : ContDiff ℝ ∞ (fun z : Euc4 => (1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) :=
    (contDiff_swarmPuncClampU.comp euc4FstCLM.contDiff).const_smul (1 / 64 : ℝ)
  have hv : ContDiff ℝ ∞ (fun z : Euc4 => swarmPuncClampV (euc4SndCLM z)) :=
    contDiff_swarmPuncClampV.comp euc4SndCLM.contDiff
  have hchord (i : Fin 2) : ContDiff ℝ ∞
      (fun z : Euc4 => chordS1 (((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) i)) := by
    rw [contDiff_iff_contDiffAt]; intro z
    have hlt : |((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) i| < 2 := by
      have h := PiLp.norm_apply_le ((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM z)) i
      rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)] at h
      linarith [swarmPuncClampU_norm_lt (euc4FstCLM z)]
    exact ContDiffAt.comp (g := chordS1)
      (f := fun w : Euc4 => ((1 / 64 : ℝ) • swarmPuncClampU (euc4FstCLM w)) i) z
      (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hlt)))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hq).contDiffAt
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => swarmPuncClampV (euc4SndCLM z) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => swarmPuncClampV (euc4SndCLM z) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (swarmPuncClampV (euc4SndCLM z) 0 + swarmPuncClampV (euc4SndCLM z) 1) / 64) :=
    contDiff_const.add ((hv0.add hv1).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (swarmPuncClampV (euc4SndCLM z) 0 - swarmPuncClampV (euc4SndCLM z) 1) / 64) :=
    contDiff_const.add ((hv0.sub hv1).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp ((hr1.smul (hchord 0).neg).prodMk (hr2.smul (hchord 1).neg))

lemma contDiff_swarmModelPunctureExt : ContDiff ℝ ∞ swarmModelPunctureExt :=
  swarmPsiShift_smooth.comp_contDiff contDiff_swarmRawPunctureExt
    fun z => (swarmRawPunctureExt_mem_dom_and_ball2 z).1

lemma swarmModelPunctureExt_mem_ball2 (z : Euc4) :
    swarmModelPunctureExt z ∈ Metric.ball (0 : Euc4) 2 :=
  swarmPsiShift_mem_ball2 (swarmRawPunctureExt_mem_dom_and_ball2 z).2

lemma swarmRawPunctureExt_eq_a4 {u v : Euc 2} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    swarmRawPunctureExt (euc2ProdToEuc4 (u, v)) =
      a4ModelPuncture.framing (⟨u, mem_closedBall_zero_iff.mpr hu⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩) := by
  have hu2 : ‖u‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg v]
  have h1 : swarmRawPunctureExt (euc2ProdToEuc4 (u, v)) =
      a4CliffordTwist (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • u, v))) := by
    have hq0 : |(1 / 64 : ℝ) * u 0| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hq1 : |(1 / 64 : ℝ) * u 1| ≤ 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (by linarith)
    have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (by linarith)
    unfold swarmRawPunctureExt torusChordMap
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, swarmPuncClampU_eq_self hu2,
      swarmPuncClampV_eq_self hv2, PiLp.smul_apply, smul_eq_mul]
    rw [a4CliffordTwist_torusThickMap (norm_chordS1 hq0) (norm_chordS1 hq1) hv0 hv1]
  rw [h1]
  exact (a4ModelPunctureExt_eq_twist (⟨u, mem_closedBall_zero_iff.mpr hu⟩,
    ⟨v, mem_closedBall_zero_iff.mpr hv⟩)).symm

lemma swarmModelPunctureExt_eq_a4 (p : StandardHandle) :
    swarmModelPunctureExt (handleToEuc4 p) = swarmPsiShift (a4ModelPuncture.framing p) := by
  unfold swarmModelPunctureExt handleToEuc4
  rw [swarmRawPunctureExt_eq_a4 (mem_closedBall_zero_iff.mp p.1.2)
    (mem_closedBall_zero_iff.mp p.2.2)]

private lemma a4RawBaseMap_apply (w v : Euc 2) :
    a4RawBaseMap (euc2ProdToEuc4 (w, v)) =
      torusChordMap (euc2ProdToEuc4 (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) w, v)) := by
  have hfst : euc4FstCLM (euc2ProdToEuc4 (w, v)) = w := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).1 = w; simp
  have hsnd : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).2 = v; simp
  have hdef : a4RawBaseMap (euc2ProdToEuc4 (w, v)) =
      torusChordMap (euc2ProdToEuc4
        (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (euc2ProdToEuc4 (w, v))),
         euc4SndCLM (euc2ProdToEuc4 (w, v)))) := rfl
  rw [hdef, hfst, hsnd]

private lemma a4ModelStage_baseMap_apply (w v : Euc 2) :
    a4ModelStage.baseMap (euc2ProdToEuc4 (w, v)) =
      a4CliffordTwist (a4RawBaseMap (euc2ProdToEuc4 (w, v))) := rfl

private lemma swarmModelStage_baseMap_apply (w v : Euc 2) :
    swarmModelStage.baseMap (euc2ProdToEuc4 (w, v)) =
      swarmPsiShift (a4ModelStage.baseMap (euc2ProdToEuc4 (w, v))) := rfl

set_option maxHeartbeats 400000 in
set_option cleanup.letToHave false in
/-- Radial-inversion seam matching `swarmModelPunctureExt (u, v)` with `swarmModelStage.baseMap`
on the collar `1/2 < ‖u‖ ≤ 1, ‖v‖ ≤ 1`! -/
lemma swarmModelPunctureExt_seam_eq {u v : Euc 2}
    (hu_lo : (1 / 2 : ℝ) < ‖u‖) (hu_hi : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ swarmModelStage.baseOpenDom ∧
    swarmModelPunctureExt (euc2ProdToEuc4 (u, v)) =
      swarmModelStage.baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v)) := by
  have hu_pos : 0 < ‖u‖ := by linarith
  let w : Euc 2 := (‖u‖ ^ 2)⁻¹ • u
  have hw_norm : ‖w‖ = ‖u‖⁻¹ := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    field_simp [hu_pos.ne']
  have hw_inv : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) w = (1 / 64 : ℝ) • u := by
    rw [EuclideanGeometry.inversion, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      dist_zero_right, hw_norm]
    dsimp only [w]
    rw [smul_smul]
    congr 1
    field_simp [hu_pos.ne']
    norm_num
  have hz_raw : a4RawBaseMap (euc2ProdToEuc4 (w, v)) =
      torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • u, v)) := by
    rw [a4RawBaseMap_apply, hw_inv]
  have hq0 : |(1 / 64 : ℝ) * u 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu_hi
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * u 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu_hi
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
  have hraw_dom : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • u, v)) ∈ a4TorusAnnulusDom := by
    have hn1 : ‖euc4FstCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • u, v)))‖ =
        1 + (1 / 4 : ℝ) * v 0 := by
      change ‖(euc4ToEuc2Prod (torusChordMap _)).1‖ = _
      unfold torusChordMap torusThickMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv0.1]), norm_chordS1 hq0, mul_one]
    have hn2 : ‖euc4SndCLM (torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • u, v)))‖ =
        1 + (1 / 4 : ℝ) * v 1 := by
      change ‖(euc4ToEuc2Prod (torusChordMap _)).2‖ = _
      unfold torusChordMap torusThickMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hv1.1]), norm_chordS1 hq1, mul_one]
    exact ⟨by linarith [hv0.1], by linarith [hv0.2], by linarith [hv1.1], by linarith [hv1.2]⟩
  have hdom1 : (1 / 32 : ℝ) < ‖w‖ := by
    rw [hw_norm]
    have h1 : (1 : ℝ) ≤ ‖u‖⁻¹ := (one_le_inv₀ hu_pos).mpr hu_hi
    linarith
  have hdom2 : ‖v‖ < 3 / 2 := by linarith
  have hmem_a4 : euc2ProdToEuc4 (w, v) ∈ a4ModelStage.baseOpenDom := by
    refine Set.mem_inter (And.intro ?_ ?_) ?_
    · have hf : euc4FstCLM (euc2ProdToEuc4 (w, v)) = w := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).1 = w; simp
      rwa [hf]
    · have hs : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).2 = v; simp
      rwa [hs]
    · change a4RawBaseMap (euc2ProdToEuc4 (w, v)) ∈ a4TorusAnnulusDom
      rw [hz_raw]; exact hraw_dom
  have hmem_sw : euc2ProdToEuc4 (w, v) ∈ swarmModelStage.baseOpenDom := by
    refine Set.mem_inter hmem_a4 ?_
    show a4ModelStage.baseMap (euc2ProdToEuc4 (w, v)) ∈ a4TorusAnnulusDom
    rw [a4ModelStage_baseMap_apply, hz_raw]
    exact a4TorusAnnulusDom_of_mem_tubNhd (a4CliffordTwist_mem_tubNhd hraw_dom)
  -- Write the point in one way only: comparing two spellings would unfold the whole model.
  have hw_def : (‖u‖ ^ 2)⁻¹ • u = w := rfl
  rw [hw_def]
  refine ⟨hmem_sw, ?_⟩
  unfold swarmModelPunctureExt
  rw [swarmRawPunctureExt_eq_a4 hu_hi hv, swarmModelStage_baseMap_apply, a4ModelStage_baseMap_apply,
    hz_raw]
  exact congrArg swarmPsiShift (a4ModelPunctureExt_eq_twist (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩,
    ⟨v, mem_closedBall_zero_iff.mpr hv⟩))

/-- Regularity (`bijective fderiv`) of `swarmModelPunctureExt` at every `handleToEuc4 p`. -/
lemma swarmModelPunctureExt_bijective_fderiv (p : StandardHandle) :
    Function.Bijective (fderiv ℝ swarmModelPunctureExt (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  let U : Set Euc4 := {z | ‖euc4FstCLM z‖ ^ 2 < 2 ∧ ‖euc4SndCLM z‖ ^ 2 < 3}
  have hU_open : IsOpen U :=
    (isOpen_lt (euc4FstCLM.continuous.norm.pow 2) continuous_const).inter
      (isOpen_lt (euc4SndCLM.continuous.norm.pow 2) continuous_const)
  have hz₀_U : z₀ ∈ U := by
    have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hfst : euc4FstCLM z₀ = p.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 = p.1.1; simp
    have hsnd : euc4SndCLM z₀ = p.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2 = p.2.1; simp
    exact ⟨by rw [hfst]; nlinarith [norm_nonneg (p.1 : Euc 2)],
      by rw [hsnd]; nlinarith [norm_nonneg (p.2 : Euc 2)]⟩
  -- Explicitly compute `fderiv` of the unclamped raw puncture map `F_raw` on `U`!
  let F_raw : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4
      ((1 + (euc4SndCLM z 0 + euc4SndCLM z 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * euc4FstCLM z 0))),
       (1 + (euc4SndCLM z 0 - euc4SndCLM z 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * euc4FstCLM z 1))))
  have hev : swarmRawPunctureExt =ᶠ[𝓝 z₀] F_raw := by
    filter_upwards [hU_open.mem_nhds hz₀_U] with z hz
    unfold swarmRawPunctureExt F_raw
    rw [swarmPuncClampU_eq_self hz.1.le, swarmPuncClampV_eq_self hz.2.le]
    simp [PiLp.smul_apply, smul_eq_mul]
  -- Build a local `C^∞` left inverse to `F_raw` directly on `U` via `chordInv`!
  let F_inv : Euc4 → Euc4 := fun w =>
    let r1 := ‖euc4FstCLM w‖
    let r2 := ‖euc4SndCLM w‖
    let θ := -(r1⁻¹ • euc4FstCLM w)
    let φ := -(r2⁻¹ • euc4SndCLM w)
    let u := WithLp.toLp 2 ![64 * chordInv θ, 64 * chordInv φ]
    let v := WithLp.toLp 2 ![32 * ((r1 - 1) + (r2 - 1)), 32 * ((r1 - 1) - (r2 - 1))]
    euc2ProdToEuc4 (u, v)
  have hF_raw_eq (z : Euc4) (hz : z ∈ U) :
      F_inv (F_raw z) = z := by
    have hu1 : ‖euc4FstCLM z‖ < 2 := by nlinarith [hz.1, norm_nonneg (euc4FstCLM z)]
    have hv1 : ‖euc4SndCLM z‖ < 2 := by nlinarith [hz.2, norm_nonneg (euc4SndCLM z)]
    have hq0 : |(1 / 64 : ℝ) * euc4FstCLM z 0| < 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) 0).trans_lt hu1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hq1 : |(1 / 64 : ℝ) * euc4FstCLM z 1| < 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4FstCLM z) 1).trans_lt hu1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hv0a := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans_lt hv1)
    have hv1a := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans_lt hv1)
    have hr1p : 0 < 1 + (euc4SndCLM z 0 + euc4SndCLM z 1) / 64 := by linarith
    have hr2p : 0 < 1 + (euc4SndCLM z 0 - euc4SndCLM z 1) / 64 := by linarith
    have hn1 : ‖euc4FstCLM (F_raw z)‖ = 1 + (euc4SndCLM z 0 + euc4SndCLM z 1) / 64 := by
      change ‖(euc4ToEuc2Prod (F_raw z)).1‖ = _
      simp only [F_raw, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg,
        Real.norm_of_nonneg hr1p.le, norm_chordS1 hq0.le, mul_one]
    have hn2 : ‖euc4SndCLM (F_raw z)‖ = 1 + (euc4SndCLM z 0 - euc4SndCLM z 1) / 64 := by
      change ‖(euc4ToEuc2Prod (F_raw z)).2‖ = _
      simp only [F_raw, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg,
        Real.norm_of_nonneg hr2p.le, norm_chordS1 hq1.le, mul_one]
    have hθ : -(‖euc4FstCLM (F_raw z)‖⁻¹ • euc4FstCLM (F_raw z)) =
        chordS1 ((1 / 64 : ℝ) * euc4FstCLM z 0) := by
      rw [hn1]
      change -((1 + (euc4SndCLM z 0 + euc4SndCLM z 1) / 64)⁻¹ • (euc4ToEuc2Prod (F_raw z)).1) = _
      simp only [F_raw, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr1p.ne',
        one_smul, neg_neg]
    have hφ : -(‖euc4SndCLM (F_raw z)‖⁻¹ • euc4SndCLM (F_raw z)) =
        chordS1 ((1 / 64 : ℝ) * euc4FstCLM z 1) := by
      rw [hn2]
      change -((1 + (euc4SndCLM z 0 - euc4SndCLM z 1) / 64)⁻¹ • (euc4ToEuc2Prod (F_raw z)).2) = _
      simp only [F_raw, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr2p.ne',
        one_smul, neg_neg]
    unfold F_inv
    dsimp only
    rw [hθ, hφ, hn1, hn2, chordInv_chordS1 hq0, chordInv_chordS1 hq1]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod] <;> ring
  have hF_inv_cd : ContDiffAt ℝ ∞ F_inv (swarmRawPunctureExt z₀) := by
    have hdom := (swarmRawPunctureExt_mem_dom_and_ball2 z₀).1
    have hneg : (swarmRawPunctureExt z₀) 0 < 0 ∧ (swarmRawPunctureExt z₀) 2 < 0 := by
      have hEq : swarmRawPunctureExt z₀ = a4ModelPuncture.framing p := by
        change swarmRawPunctureExt (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
        exact swarmRawPunctureExt_eq_a4 (mem_closedBall_zero_iff.mp p.1.2)
          (mem_closedBall_zero_iff.mp p.2.2)
      rw [hEq]; exact a4ModelPuncture_framing_neg p
    have hw1 : euc4FstCLM (swarmRawPunctureExt z₀) ≠ 0 := norm_pos_iff.mp (by linarith [hdom.1])
    have hw2 : euc4SndCLM (swarmRawPunctureExt z₀) ≠ 0 := norm_pos_iff.mp (by linarith [hdom.2.2.1])
    have hr1 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) (swarmRawPunctureExt z₀) :=
      (contDiffAt_norm ℝ hw1).comp _ euc4FstCLM.contDiff.contDiffAt
    have hr2 : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4SndCLM w‖) (swarmRawPunctureExt z₀) :=
      (contDiffAt_norm ℝ hw2).comp _ euc4SndCLM.contDiff.contDiffAt
    have hθ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => -(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))
        (swarmRawPunctureExt z₀) :=
      ((hr1.inv (norm_ne_zero_iff.mpr hw1)).smul euc4FstCLM.contDiff.contDiffAt).neg
    have hφ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => -(‖euc4SndCLM w‖⁻¹ • euc4SndCLM w))
        (swarmRawPunctureExt z₀) :=
      ((hr2.inv (norm_ne_zero_iff.mpr hw2)).smul euc4SndCLM.contDiff.contDiffAt).neg
    have hθ0_pos : -1 < (-(‖euc4FstCLM (swarmRawPunctureExt z₀)‖⁻¹ •
        euc4FstCLM (swarmRawPunctureExt z₀))) 0 := by
      have hpos : 0 < ‖euc4FstCLM (swarmRawPunctureExt z₀)‖ := norm_pos_iff.mpr hw1
      have h0 : (-(‖euc4FstCLM (swarmRawPunctureExt z₀)‖⁻¹ •
          euc4FstCLM (swarmRawPunctureExt z₀))) 0 =
          -(‖euc4FstCLM (swarmRawPunctureExt z₀)‖⁻¹ * (swarmRawPunctureExt z₀) 0) := rfl
      rw [h0]; have : 0 < -(‖euc4FstCLM (swarmRawPunctureExt z₀)‖⁻¹ * (swarmRawPunctureExt z₀) 0) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hneg.1)
      linarith
    have hφ0_pos : -1 < (-(‖euc4SndCLM (swarmRawPunctureExt z₀)‖⁻¹ •
        euc4SndCLM (swarmRawPunctureExt z₀))) 0 := by
      have hpos : 0 < ‖euc4SndCLM (swarmRawPunctureExt z₀)‖ := norm_pos_iff.mpr hw2
      have h0 : (-(‖euc4SndCLM (swarmRawPunctureExt z₀)‖⁻¹ •
          euc4SndCLM (swarmRawPunctureExt z₀))) 0 =
          -(‖euc4SndCLM (swarmRawPunctureExt z₀)‖⁻¹ * (swarmRawPunctureExt z₀) 2) := rfl
      rw [h0]; have : 0 < -(‖euc4SndCLM (swarmRawPunctureExt z₀)‖⁻¹ * (swarmRawPunctureExt z₀) 2) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hneg.2)
      linarith
    have hc1 : ContDiffAt ℝ ∞
        (fun w : Euc4 => chordInv (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))) (swarmRawPunctureExt z₀) :=
      ContDiffAt.comp (g := chordInv) (f := fun w : Euc4 => -(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w)) _
        (contDiffOn_chordInv.contDiffAt
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
            hθ0_pos)) hθ_cd
    have hc2 : ContDiffAt ℝ ∞
        (fun w : Euc4 => chordInv (-(‖euc4SndCLM w‖⁻¹ • euc4SndCLM w))) (swarmRawPunctureExt z₀) :=
      ContDiffAt.comp (g := chordInv) (f := fun w : Euc4 => -(‖euc4SndCLM w‖⁻¹ • euc4SndCLM w)) _
        (contDiffOn_chordInv.contDiffAt
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
            hφ0_pos)) hφ_cd
    have hu_cd : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        WithLp.toLp 2 ![64 * chordInv (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w)),
          64 * chordInv (-(‖euc4SndCLM w‖⁻¹ • euc4SndCLM w))]) (swarmRawPunctureExt z₀) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffAt_const.mul hc1
      · exact contDiffAt_const.mul hc2
    have hv_cd : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        WithLp.toLp 2 ![32 * ((‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1)),
          32 * ((‖euc4FstCLM w‖ - 1) - (‖euc4SndCLM w‖ - 1))]) (swarmRawPunctureExt z₀) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffAt_const.mul ((hr1.sub contDiffAt_const).add (hr2.sub contDiffAt_const))
      · exact contDiffAt_const.mul ((hr1.sub contDiffAt_const).sub (hr2.sub contDiffAt_const))
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hu_cd.prodMk hv_cd)
  have hleft : (F_inv ∘ swarmRawPunctureExt) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hev, hU_open.mem_nhds hz₀_U] with z hze hzU
    change F_inv (swarmRawPunctureExt z) = z
    rw [hze]; exact hF_raw_eq z hzU
  have hRaw_diff : DifferentiableAt ℝ swarmRawPunctureExt z₀ :=
    contDiff_swarmRawPunctureExt.differentiable (by simp) z₀
  have hRaw_bij : Function.Bijective (fderiv ℝ swarmRawPunctureExt z₀) := by
    have hcomp := hleft.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z₀ (hF_inv_cd.differentiableAt (by simp)) hRaw_diff, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ swarmRawPunctureExt z₀) := fun u v huv => by
      have ha (w : Euc4) : fderiv ℝ F_inv (swarmRawPunctureExt z₀)
          (fderiv ℝ swarmRawPunctureExt z₀ w) = w :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hcomp
      rw [← ha u, ← ha v, huv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hPsi_diff : DifferentiableAt ℝ swarmPsiShift (swarmRawPunctureExt z₀) :=
    (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds
      (swarmRawPunctureExt_mem_dom_and_ball2 z₀).1)).differentiableAt (by simp)
  unfold swarmModelPunctureExt
  change Function.Bijective (fderiv ℝ (swarmPsiShift ∘ swarmRawPunctureExt) z₀)
  rw [fderiv_comp z₀ hPsi_diff hRaw_diff]
  exact (swarmPsiShift_bijective_fderiv (swarmRawPunctureExt_mem_dom_and_ball2 z₀).1).comp hRaw_bij

lemma swarmModelPuncture_handle_injective :
    Function.Injective (fun p : StandardHandle => swarmModelPunctureExt (handleToEuc4 p)) := by
  intro p q hEq
  dsimp only at hEq
  rw [swarmModelPunctureExt_eq_a4, swarmModelPunctureExt_eq_a4] at hEq
  have hdom (x : StandardHandle) : a4ModelPuncture.framing x ∈ a4TorusAnnulusDom :=
    a4TorusAnnulusDom_of_mem_tubNhd (a4ModelPuncture_framing_subset_tubNhd ⟨x, rfl⟩)
  have ha4 := swarmPsiShift_injOn (hdom p) (hdom q) hEq
  have hraw : swarmRawPunctureExt (handleToEuc4 p) = swarmRawPunctureExt (handleToEuc4 q) := by
    change swarmRawPunctureExt (euc2ProdToEuc4 (p.1.1, p.2.1)) =
      swarmRawPunctureExt (euc2ProdToEuc4 (q.1.1, q.2.1))
    rw [swarmRawPunctureExt_eq_a4 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2),
      swarmRawPunctureExt_eq_a4 (mem_closedBall_zero_iff.mp q.1.2) (mem_closedBall_zero_iff.mp q.2.2)]
    exact ha4
  -- Recover `(u, v)` from `swarmRawPunctureExt`:
  have hrec (x : StandardHandle) :
      let z := swarmRawPunctureExt (handleToEuc4 x)
      let r1 := ‖euc4FstCLM z‖
      let r2 := ‖euc4SndCLM z‖
      (x.1 : Euc 2) = WithLp.toLp 2
        ![64 * chordInv (-(r1⁻¹ • euc4FstCLM z)), 64 * chordInv (-(r2⁻¹ • euc4SndCLM z))] ∧
      (x.2 : Euc 2) = WithLp.toLp 2
        ![32 * ((r1 - 1) + (r2 - 1)), 32 * ((r1 - 1) - (r2 - 1))] := by
    have hu := mem_closedBall_zero_iff.mp x.1.2
    have hv := mem_closedBall_zero_iff.mp x.2.2
    have hu2 : ‖(x.1 : Euc 2)‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg (x.1 : Euc 2)]
    have hv2 : ‖(x.2 : Euc 2)‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg (x.2 : Euc 2)]
    have hq0 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 0| < 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 0).trans hu
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hq1 : |(1 / 64 : ℝ) * (x.1 : Euc 2) 1| < 2 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.1 : Euc 2) 1).trans hu
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
    have hv0a := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 0).trans hv)
    have hv1a := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) 1).trans hv)
    have hr1p : 0 < 1 + ((x.2 : Euc 2) 0 + (x.2 : Euc 2) 1) / 64 := by linarith
    have hr2p : 0 < 1 + ((x.2 : Euc 2) 0 - (x.2 : Euc 2) 1) / 64 := by linarith
    have hzeq : swarmRawPunctureExt (handleToEuc4 x) = euc2ProdToEuc4
        ((1 + ((x.2 : Euc 2) 0 + (x.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (x.1 : Euc 2) 0))),
         (1 + ((x.2 : Euc 2) 0 - (x.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (x.1 : Euc 2) 1)))) := by
      unfold swarmRawPunctureExt handleToEuc4
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, swarmPuncClampU_eq_self hu2,
        swarmPuncClampV_eq_self hv2, PiLp.smul_apply, smul_eq_mul]
    have hn1 : ‖euc4FstCLM (swarmRawPunctureExt (handleToEuc4 x))‖ =
        1 + ((x.2 : Euc 2) 0 + (x.2 : Euc 2) 1) / 64 := by
      rw [hzeq]; change ‖(euc4ToEuc2Prod _).1‖ = _
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hr1p.le,
        norm_chordS1 hq0.le, mul_one]
    have hn2 : ‖euc4SndCLM (swarmRawPunctureExt (handleToEuc4 x))‖ =
        1 + ((x.2 : Euc 2) 0 - (x.2 : Euc 2) 1) / 64 := by
      rw [hzeq]; change ‖(euc4ToEuc2Prod _).2‖ = _
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hr2p.le,
        norm_chordS1 hq1.le, mul_one]
    have hθ : -(‖euc4FstCLM (swarmRawPunctureExt (handleToEuc4 x))‖⁻¹ •
        euc4FstCLM (swarmRawPunctureExt (handleToEuc4 x))) =
        chordS1 ((1 / 64 : ℝ) * (x.1 : Euc 2) 0) := by
      rw [hn1, hzeq]; change -(_ • (euc4ToEuc2Prod _).1) = _
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr1p.ne', one_smul, neg_neg]
    have hφ : -(‖euc4SndCLM (swarmRawPunctureExt (handleToEuc4 x))‖⁻¹ •
        euc4SndCLM (swarmRawPunctureExt (handleToEuc4 x))) =
        chordS1 ((1 / 64 : ℝ) * (x.1 : Euc 2) 1) := by
      rw [hn2, hzeq]; change -(_ • (euc4ToEuc2Prod _).2) = _
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr2p.ne', one_smul, neg_neg]
    dsimp only
    rw [hθ, hφ, hn1, hn2, chordInv_chordS1 hq0, chordInv_chordS1 hq1]
    constructor <;> (ext i; fin_cases i <;> simp <;> ring)
  have hp := hrec p
  have hq := hrec q
  rw [hraw] at hp
  exact Prod.ext (Subtype.ext (hp.1.trans hq.1.symm)) (Subtype.ext (hp.2.trans hq.2.symm))

/-- Complementary shifted puncture `CInfFramedDisc swarmModelBoundary`. -/
def swarmModelPuncture : CInfFramedDisc swarmModelBoundary where
  framing := ⟨fun p => swarmModelPunctureExt (handleToEuc4 p),
    contDiff_swarmModelPunctureExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change swarmModelPunctureExt (handleToEuc4 p.1) = swarmPsiShift (a4ModelBoundary.map p)
    rw [swarmModelPunctureExt_eq_a4, a4ModelPuncture.agrees_boundary p]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    swarmModelPuncture_handle_injective h⟩
  extMap := swarmModelPunctureExt
  contMDiff_extMap := contDiff_swarmModelPunctureExt.contMDiff
  extMap_eq := fun _ => rfl

private def swarmProjT (w : Euc4) : Euc4 :=
  euc2ProdToEuc4 (‖euc4FstCLM w‖⁻¹ • euc4FstCLM w, ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w)

private lemma swarmProjT_smul_unit {a b : Euc 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2) :
    swarmProjT (euc2ProdToEuc4 (r1 • a, r2 • b)) = euc2ProdToEuc4 (a, b) := by
  have hfst : euc4FstCLM (euc2ProdToEuc4 (r1 • a, r2 • b)) = r1 • a := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (r1 • a, r2 • b))).1 = _; simp
  have hsnd : euc4SndCLM (euc2ProdToEuc4 (r1 • a, r2 • b)) = r2 • b := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (r1 • a, r2 • b))).2 = _; simp
  unfold swarmProjT
  rw [hfst, hsnd, norm_smul, norm_smul, Real.norm_of_nonneg hr1.le, Real.norm_of_nonneg hr2.le,
    ha, hb, mul_one, mul_one, smul_smul, smul_smul, inv_mul_cancel₀ hr1.ne',
    inv_mul_cancel₀ hr2.ne', one_smul, one_smul]

private lemma a4ModelPuncture_swarmProjT (p : StandardHandle) :
    swarmProjT (a4ModelPuncture.framing p) = a4ModelPuncture.core p.1 := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hu2 : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 2 := by nlinarith [hu, norm_nonneg (p.1 : Euc 2)]
  have hv2 : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 3 := by nlinarith [hv, norm_nonneg (p.2 : Euc 2)]
  have hfp : a4ModelPuncture.framing p = euc2ProdToEuc4
      ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
       (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
    rw [← swarmRawPunctureExt_eq_a4 hu hv]
    unfold swarmRawPunctureExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4,
      swarmPuncClampU_eq_self hu2, swarmPuncClampV_eq_self hv2, PiLp.smul_apply, smul_eq_mul]
  rw [hfp, a4ModelPuncture_core_apply]
  exact swarmProjT_smul_unit (by rw [norm_neg]; exact norm_chordS1 hq0)
    (by rw [norm_neg]; exact norm_chordS1 hq1)
    (by linarith [hv0.1, hv1.1]) (by linarith [hv0.1, hv1.2])

private lemma a4ModelStage_swarmProjT_mem_core {z : Euc4}
    (hz : z ∈ a4ModelStage.toThickened.thickening) :
    swarmProjT z ∈ a4ModelStage.toThickened.coreSurface := by
  rw [a4ModelStage.thickening_eq] at hz
  rw [a4ModelStage.coreSurface_eq]
  rcases hz with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · left
    let q0 : StandardHandle := (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hq0_mem : q0 ∈ puncturedDiscBase 1 (by omega) ∩ {r : StandardHandle | (r.2 : Euc 2) = 0} :=
      ⟨fun j => by simpa [q0] using hq j, rfl⟩
    refine ⟨handleToEuc4 q0, ⟨q0, hq0_mem, rfl⟩, ?_⟩
    have hq1_le : ‖(q.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
      simpa [hc, hr] using h0
    have hv := mem_closedBall_zero_iff.mp q.2.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 1).trans hv)
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hbm (v : Euc 2) (hv0' : |v 0| < 2) (hv1' : |v 1| < 2) :
        a4ModelStage.baseMap (euc2ProdToEuc4 (q.1.1, v)) =
          euc2ProdToEuc4
            ((1 + (v 0 + v 1) / 64) • (-(chordS1 (invq 0))),
             (1 + (v 0 - v 1) / 64) • (-(chordS1 (invq 1)))) := by
      rw [a4ModelStage_baseMap_apply, a4RawBaseMap_apply]
      unfold torusChordMap
      exact a4CliffordTwist_torusThickMap (norm_chordS1 hi0) (norm_chordS1 hi1) hv0' hv1'
    have hbm_q := hbm q.2.1 (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
      (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
    have hbm_0 := hbm 0 (by simp) (by simp)
    change a4ModelStage.baseMap (euc2ProdToEuc4 (q.1.1, 0)) =
      swarmProjT (a4ModelStage.baseMap (euc2ProdToEuc4 (q.1.1, q.2.1)))
    rw [hbm_0, hbm_q, swarmProjT_smul_unit (by rw [norm_neg]; exact norm_chordS1 hi0)
      (by rw [norm_neg]; exact norm_chordS1 hi1)
      (by linarith [hv0.1, hv1.1]) (by linarith [hv0.1, hv1.2])]
    simp
  · right
    rcases mem_iUnion.mp hU with ⟨j, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq_tor, _⟩, rfl⟩, rfl⟩
    refine mem_iUnion.mpr ⟨j, torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hq_tor, rfl⟩, ?_⟩
    have hv := mem_closedBall_zero_iff.mp v.2
    have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans hv)
    have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans hv)
    have hθ1 : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ1 : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    change a4CliffordTwist (torusThickMap θ.1 φ.1 0) =
      swarmProjT (a4CliffordTwist (torusThickMap θ.1 φ.1 v.1))
    rw [a4CliffordTwist_torusThickMap hθ1 hφ1 (by simp) (by simp),
      a4CliffordTwist_torusThickMap hθ1 hφ1
        (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
        (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩),
      swarmProjT_smul_unit (by rw [norm_neg]; exact hθ1) (by rw [norm_neg]; exact hφ1)
        (by linarith [hv0.1, hv1.1]) (by linarith [hv0.1, hv1.2])]
    simp

/-- Open puncture interior is disjoint from `swarmModelStage.toThickened.thickening`! -/
lemma swarmModelPuncture_open_disj_body :
    Disjoint (swarmModelPuncture.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      swarmModelStage.toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp_open, rfl⟩ ⟨z, hz_stage, hEq⟩
  have hpu_lt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_open
  have hEq' : swarmPsiShift z = swarmPsiShift (a4ModelPuncture.framing p) :=
    hEq.trans (swarmModelPunctureExt_eq_a4 p)
  have hp_dom : a4ModelPuncture.framing p ∈ a4TorusAnnulusDom :=
    a4TorusAnnulusDom_of_mem_tubNhd (a4ModelPuncture_framing_subset_tubNhd ⟨p, rfl⟩)
  have hz_eq : a4ModelPuncture.framing p = z :=
    (swarmPsiShift_injOn (a4ModelStage_thickening_subset_a4Dom hz_stage) hp_dom hEq').symm
  rw [← hz_eq] at hz_stage
  have hcore := a4ModelStage_swarmProjT_mem_core hz_stage
  rw [a4ModelPuncture_swarmProjT, a4ModelStage_coreSurface_eq] at hcore
  exact hcore.2 ⟨p.1, hpu_lt, rfl⟩

/-- Embedded regular `SmoothCap4D` structure on `swarmModelPuncture`. -/
def swarmModelPunctureCap : SmoothCap4D swarmModelBoundary where
  disc := swarmModelPuncture
  bij_fderiv := fun p => by
    change Function.Bijective
      (fderiv ℝ (chartAt Euc4 (swarmModelPunctureExt (handleToEuc4 p)) ∘ swarmModelPunctureExt)
        (handleToEuc4 p))
    simpa [chartAt_self_eq, Function.comp_def] using swarmModelPunctureExt_bijective_fderiv p
  open_disj_bdy := swarmModelPuncture_open_disj_body.mono_right swarmModelStage.toThickened.bdry_subset

private lemma swarmAngleShift2D_neg_chordS1_zero_lt {t r : ℝ} (ht : |t| ≤ 1 / 64) (hr : 0 < r) :
    (swarmAngleShift2D (r • (-(chordS1 t)))) 0 < 0 := by
  rw [swarmAngleShift2D_smul_pos hr]
  have hn : ‖-(chordS1 t)‖ = 1 := by rw [norm_neg]; exact norm_chordS1 (by linarith)
  have ht2 : t ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  have hx0 : (-(chordS1 t)) 0 ≤ -(1 - (1 / 64 : ℝ) ^ 2 / 2) := by
    change -(1 - t ^ 2 / 2) ≤ _; linarith
  have hx1 : |(-(chordS1 t)) 1| ≤ 1 / 64 := by
    change |-(t * Real.sqrt (1 - t ^ 2 / 4))| ≤ 1 / 64
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (1 - t ^ 2 / 4) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg t]
    nlinarith [ht, abs_nonneg t]
  let α := 1 / 16 - (7 / 8 : ℝ) * ((-(chordS1 t)) 1 / ‖-(chordS1 t)‖)
  have hα : |α| ≤ 1 / 8 := by
    dsimp only [α]; rw [hn, div_one]
    have h1 := abs_le.mp hx1
    rw [abs_le]; constructor <;> linarith
  have hcos : 1 - (1 / 8 : ℝ) ^ 2 / 2 ≤ Real.cos α := by
    have h := Real.one_sub_sq_div_two_le_cos (x := α)
    have hα2 : α ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hα, abs_nonneg α]
    linarith
  have hsin : |Real.sin α| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hα
  have hrot0 : (swarmAngleShift2D (-(chordS1 t))) 0 =
      Real.cos α * (-(chordS1 t)) 0 - Real.sin α * (-(chordS1 t)) 1 := rfl
  have hneg0 : (swarmAngleShift2D (-(chordS1 t))) 0 < 0 := by
    rw [hrot0]
    have hprod : |Real.sin α * (-(chordS1 t)) 1| ≤ (1 / 8 : ℝ) * (1 / 64) := by
      rw [abs_mul]; nlinarith [hsin, hx1, abs_nonneg (Real.sin α), abs_nonneg ((-(chordS1 t)) 1)]
    have hprod_ge := (abs_le.mp hprod).1
    nlinarith
  change r * (swarmAngleShift2D (-(chordS1 t))) 0 < 0
  exact mul_neg_of_pos_of_neg hr hneg0

lemma swarmModelPuncture_framing_neg (p : StandardHandle) :
    (swarmModelPuncture.framing p) 0 < 0 ∧ (swarmModelPuncture.framing p) 2 < 0 := by
  change (swarmModelPunctureExt (handleToEuc4 p)) 0 < 0 ∧
    (swarmModelPunctureExt (handleToEuc4 p)) 2 < 0
  rw [swarmModelPunctureExt_eq_a4]
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
  have hq0 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 0| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hq1 : |(1 / 64 : ℝ) * (p.1 : Euc 2) 1| ≤ 1 / 64 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hu
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]; linarith
  have hfp : a4ModelPuncture.framing p = euc2ProdToEuc4
      ((1 + ((p.2 : Euc 2) 0 + (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 0))),
       (1 + ((p.2 : Euc 2) 0 - (p.2 : Euc 2) 1) / 64) • (-(chordS1 ((1 / 64 : ℝ) * (p.1 : Euc 2) 1)))) := by
    have hu2 : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 2 := by nlinarith [hu, norm_nonneg (p.1 : Euc 2)]
    have hv2 : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 3 := by nlinarith [hv, norm_nonneg (p.2 : Euc 2)]
    rw [← swarmRawPunctureExt_eq_a4 hu hv]
    unfold swarmRawPunctureExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4,
      swarmPuncClampU_eq_self hu2, swarmPuncClampV_eq_self hv2, PiLp.smul_apply, smul_eq_mul]
  rw [hfp]; unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨swarmAngleShift2D_neg_chordS1_zero_lt hq0 (by linarith [hv0.1, hv1.1]),
    swarmAngleShift2D_neg_chordS1_zero_lt hq1 (by linarith [hv0.1, hv1.2])⟩

lemma swarmModelPuncture_disjoint_whitneyQuarter :
    Disjoint (Set.range swarmModelPuncture.framing) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hW
  linarith [(swarmModelPuncture_framing_neg p).1, hW.1]

lemma swarmModelPuncture_core_eq_a4 (x : ClosedD2) :
    swarmModelPuncture.core x = swarmPsiShift (a4ModelPuncture.core x) :=
  swarmModelPunctureExt_eq_a4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)

lemma swarmModelPuncture_framing_subset_tubNhd :
    Set.range swarmModelPuncture.framing ⊆ DiffTop.cliffordTubularNhd 1 := by
  rintro _ ⟨p, rfl⟩
  change swarmModelPunctureExt (handleToEuc4 p) ∈ _
  rw [swarmModelPunctureExt_eq_a4]
  exact swarmPsiShift_mem_tubNhd (a4ModelPuncture_framing_subset_tubNhd ⟨p, rfl⟩)

lemma swarmModelPuncture_core_subset_torus :
    Set.range swarmModelPuncture.core ⊆ DiffTop.CliffordTorus 1 := by
  rintro _ ⟨x, rfl⟩
  rw [swarmModelPuncture_core_eq_a4, ← swarmPsiShift_image_cliffordTorus]
  exact ⟨a4ModelPuncture.core x, a4ModelPuncture_core_subset_torus ⟨x, rfl⟩, rfl⟩

lemma swarmModelPuncture_framing_range_eq :
    Set.range swarmModelPuncture.framing = swarmPsiShift '' Set.range a4ModelPuncture.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩
    exact ⟨a4ModelPuncture.framing p, ⟨p, rfl⟩, (swarmModelPunctureExt_eq_a4 p).symm⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, swarmModelPunctureExt_eq_a4 p⟩

lemma swarmModelPuncture_disjoint_basisA :
    Disjoint (Set.range swarmModelPuncture.framing)
      (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map) := by
  have hEq : Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map =
      swarmPsiShift '' Set.range (a4ModelStage.toThickened.basisA a4ModelIdx0).map := by
    change Set.range (swarmPsiShift ∘ (a4ModelStage.toThickened.basisA a4ModelIdx0).map) = _
    rw [Set.range_comp]
  rw [hEq, swarmModelPuncture_framing_range_eq]
  exact swarmPsiShiftChart.image_disjoint
    (fun _ ⟨p, hp⟩ => hp ▸ a4TorusAnnulusDom_of_mem_tubNhd (a4ModelPuncture_framing_subset_tubNhd ⟨p, rfl⟩))
    ((a4ModelStage.toThickened.basisA_subset a4ModelIdx0).trans a4ModelStage_thickening_subset_a4Dom)
    a4ModelPuncture_disjoint_basisA

lemma swarmModelPuncture_disjoint_basisB :
    Disjoint (Set.range swarmModelPuncture.framing)
      (Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
  have hEq : Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map =
      swarmPsiShift '' Set.range (a4ModelStage.toThickened.basisB a4ModelIdx0).map := by
    change Set.range (swarmPsiShift ∘ (a4ModelStage.toThickened.basisB a4ModelIdx0).map) = _
    rw [Set.range_comp]
  rw [hEq, swarmModelPuncture_framing_range_eq]
  exact swarmPsiShiftChart.image_disjoint
    (fun _ ⟨p, hp⟩ => hp ▸ a4TorusAnnulusDom_of_mem_tubNhd (a4ModelPuncture_framing_subset_tubNhd ⟨p, rfl⟩))
    ((a4ModelStage.toThickened.basisB_subset a4ModelIdx0).trans a4ModelStage_thickening_subset_a4Dom)
    a4ModelPuncture_disjoint_basisB

lemma swarmModelStage_coreSurface_eq :
    swarmModelStage.toThickened.coreSurface =
      DiffTop.CliffordTorus 1 \
        (swarmModelPuncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) := by
  change swarmPsiShift '' a4ModelStage.toThickened.coreSurface = _
  rw [a4ModelStage_coreSurface_eq]
  have hSub : a4ModelPuncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} ⊆ DiffTop.CliffordTorus 1 :=
    (Set.image_subset_range _ _).trans a4ModelPuncture_core_subset_torus
  rw [(swarmPsiShift_injOn.mono cliffordTorus_one_subset_a4Dom).image_sdiff,
    Set.inter_eq_right.mpr hSub, swarmPsiShift_image_cliffordTorus, ← Set.image_comp]
  congr 1; ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, swarmModelPuncture_core_eq_a4 x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (swarmModelPuncture_core_eq_a4 x).symm⟩

lemma swarmModelStage_coreSurface_inter_whitneyQuarter :
    swarmModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter =
      {DiffTop.cliffordParam 1 (0, 0)} := by
  rw [swarmModelStage_coreSurface_eq]
  have hT := DiffTop.cliffordTorus_inter_whitney_eq_singleton (r := 1) zero_lt_one
  ext z; constructor
  · rintro ⟨⟨hzT, _⟩, hzW⟩
    have hz : z ∈ DiffTop.CliffordTorus 1 ∩ DiffTop.ModelWhitneyQuarter := ⟨hzT, hzW⟩
    rw [hT] at hz; simpa [DiffTop.cliffordParam] using hz
  · rintro rfl
    have hz : DiffTop.cliffordParam 1 (0, 0) ∈ DiffTop.CliffordTorus 1 ∩ DiffTop.ModelWhitneyQuarter := by
      rw [hT]; simp [DiffTop.cliffordParam]
    refine ⟨⟨hz.1, ?_⟩, hz.2⟩
    rintro ⟨x, _, hEq⟩
    have hneg := (swarmModelPuncture_framing_neg (x, ⟨0, mem_closedBall_self zero_le_one⟩)).1
    change (swarmModelPuncture.core x) 0 < 0 at hneg
    rw [hEq] at hneg
    linarith [hz.2.1]

/-! ## Section 5: Shifted Flat-Core Meridians (`z 3 > 0` on A, `z 1 > 0` on B) -/

def swarmMeridianRadiusA : ℝ := 1 + 1 / 64
def swarmMeridianRadiusB : ℝ := 1 - 1 / 64
def swarmMeridianNormalA : Euc 2 := (1 + 1 / 64 : ℝ) • rotAngle2D (1 / 16) torusBaseE0
def swarmMeridianNormalB : Euc 2 := (1 - 1 / 64 : ℝ) • rotAngle2D (1 / 16) torusBaseE0

lemma swarmMeridianRadiusA_near : |swarmMeridianRadiusA - 1| < 1 / 8 := by
  unfold swarmMeridianRadiusA; norm_num

lemma swarmMeridianRadiusB_near : |swarmMeridianRadiusB - 1| < 1 / 8 := by
  unfold swarmMeridianRadiusB; norm_num

private lemma swarm_normal_near_aux {r : ℝ} (hr : |r - 1| ≤ 1 / 64) :
    ‖r • rotAngle2D (1 / 16) torusBaseE0 - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8 := by
  have hcos : 1 - (1 / 16 : ℝ) ^ 2 / 2 ≤ Real.cos (1 / 16) := Real.one_sub_sq_div_two_le_cos
  have hcs := Real.cos_sq_add_sin_sq (1 / 16)
  have hsq : ‖r • rotAngle2D (1 / 16) torusBaseE0 - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 =
      r ^ 2 - 2 * r * Real.cos (1 / 16) + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rotAngle2D, torusBaseE0,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
      add_zero, Real.norm_eq_abs, sq_abs]
    calc (r * Real.cos (1 / 16) - 1) ^ 2 + (r * Real.sin (1 / 16)) ^ 2
        = r ^ 2 * (Real.cos (1 / 16) ^ 2 + Real.sin (1 / 16) ^ 2) -
            2 * r * Real.cos (1 / 16) + 1 := by ring
      _ = r ^ 2 - 2 * r * Real.cos (1 / 16) + 1 := by rw [hcs, mul_one]
  have hr_bnd := abs_le.mp hr
  have hlt : r ^ 2 - 2 * r * Real.cos (1 / 16) + 1 < (1 / 8 : ℝ) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (r • rotAngle2D (1 / 16) torusBaseE0 - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2))]

lemma swarmMeridianNormalA_near :
    ‖swarmMeridianNormalA - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8 :=
  swarm_normal_near_aux (by norm_num)

lemma swarmMeridianNormalB_near :
    ‖swarmMeridianNormalB - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8 :=
  swarm_normal_near_aux (by norm_num)

/-- Global `C^∞` extension of shifted flat-core `A`-meridian disc (`z 3 > 0` on `StandardHandle`,
affine on `‖u‖ ≤ 1/2`). -/
def swarmMeridianAExt (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  euc2ProdToEuc4
    ((1 + (Real.cos (w 1 / 8) + Real.sin (w 1 / 8)) / 64) • swarmDiskShift2D (-u),
     (1 + (Real.cos (w 1 / 8) - Real.sin (w 1 / 8)) / 64) •
       rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0)

/-- Global `C^∞` extension of shifted flat-core `B`-meridian disc (`z 1 > 0` on `StandardHandle`,
affine on `‖u‖ ≤ 1/2`). -/
def swarmMeridianBExt (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  euc2ProdToEuc4
    ((1 - (Real.cos (w 1 / 8) + Real.sin (w 1 / 8)) / 64) •
       rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0,
     (1 - (Real.cos (w 1 / 8) - Real.sin (w 1 / 8)) / 64) • swarmDiskShift2D (-u))

private lemma contDiff_rotAngle2D_base : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
      fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin

lemma contDiff_swarmMeridianAExt : ContDiff ℝ ∞ swarmMeridianAExt := by
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.add (((Real.contDiff_cos.comp hw1).add (Real.contDiff_sin.comp hw1)).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.add (((Real.contDiff_cos.comp hw1).sub (Real.contDiff_sin.comp hw1)).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hr1.smul (contDiff_swarmDiskShift2D.comp euc4FstCLM.contDiff.neg)).prodMk
     (hr2.smul (contDiff_rotAngle2D_base.comp (contDiff_swarmShiftAngle.comp hw0))))

lemma contDiff_swarmMeridianBExt : ContDiff ℝ ∞ swarmMeridianBExt := by
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hr1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 - (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.sub (((Real.contDiff_cos.comp hw1).add (Real.contDiff_sin.comp hw1)).div_const 64)
  have hr2 : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 - (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64) :=
    contDiff_const.sub (((Real.contDiff_cos.comp hw1).sub (Real.contDiff_sin.comp hw1)).div_const 64)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hr1.smul (contDiff_rotAngle2D_base.comp (contDiff_swarmShiftAngle.comp hw0))).prodMk
     (hr2.smul (contDiff_swarmDiskShift2D.comp euc4FstCLM.contDiff.neg)))

private lemma cos_sub_sin_gt_half {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma cos_add_sin_gt_half {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t + Real.sin t := by
  have hsin := (abs_le.mp (Real.abs_sin_le_abs.trans ht)).1
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [ht, abs_nonneg t]
  linarith

private lemma strictAntiOn_cos_sub_sin_sw :
    StrictAntiOn (fun t : ℝ => Real.cos t - Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Real.continuous_cos.sub Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((Real.hasDerivAt_cos t).fun_sub (Real.hasDerivAt_sin t)).deriv]
  linarith [cos_add_sin_gt_half (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]

private lemma strictMonoOn_cos_add_sin_sw :
    StrictMonoOn (fun t : ℝ => Real.cos t + Real.sin t) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Real.continuous_cos.add Real.continuous_sin).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [((Real.hasDerivAt_cos t).fun_add (Real.hasDerivAt_sin t)).deriv]
  linarith [cos_sub_sin_gt_half (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]

private lemma rotAngle2D_shift_injOn {s t : ℝ} (hs : |s| ≤ 1 / 8) (ht : |t| ≤ 1 / 8)
    (hEq : rotAngle2D (swarmShiftAngle s) torusBaseE0 =
      rotAngle2D (swarmShiftAngle t) torusBaseE0) : s = t := by
  have hsin : Real.sin (swarmShiftAngle s) = Real.sin (swarmShiftAngle t) := by
    simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hEq
  have hpi := Real.two_le_pi
  have hmem (x : ℝ) (hx : |x| ≤ 1 / 8) :
      swarmShiftAngle x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := swarmShiftAngle_bounds_on_eighth hx
    exact ⟨by linarith, by linarith⟩
  exact strictMono_swarmShiftAngle.injective
    (Real.strictMonoOn_sin.injOn (hmem s hs) (hmem t ht) hsin)

lemma swarmMeridianA_handle_injective :
    Function.Injective (fun p : StandardHandle => swarmMeridianAExt (handleToEuc4 p)) := by
  intro p q hEq
  have hw (x : StandardHandle) (i : Fin 2) : |(x.2 : Euc 2) i / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) i).trans
      (mem_closedBall_zero_iff.mp x.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr2p (x : StandardHandle) :
      0 < 1 + (Real.cos ((x.2 : Euc 2) 1 / 8) - Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [cos_sub_sin_gt_half (hw x 1)]
  have hr1p (x : StandardHandle) :
      0 < 1 + (Real.cos ((x.2 : Euc 2) 1 / 8) + Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [cos_add_sin_gt_half (hw x 1)]
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [swarmMeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
  have hn2 := congrArg norm h2
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr2p p).le, Real.norm_of_nonneg (hr2p q).le,
    hrot1, hrot1, mul_one, mul_one] at hn2
  have hw1_div : (p.2 : Euc 2) 1 / 8 = (q.2 : Euc 2) 1 / 8 :=
    strictAntiOn_cos_sub_sin_sw.injOn (abs_le.mp (hw p 1)) (abs_le.mp (hw q 1)) (by linarith)
  have hw1 : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by linarith
  rw [hw1] at h2
  have hw0_div := rotAngle2D_shift_injOn (hw p 0) (hw q 0) (smul_right_injective Euc2 (hr2p q).ne' h2)
  have hw0 : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by linarith
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [swarmMeridianAExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] at h1
  have hu_eq := neg_inj.mp (swarmDiskShift2D_bijective.1 (smul_right_injective Euc2 (hr1p q).ne' h1))
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext (by ext i; fin_cases i <;> assumption))

lemma swarmMeridianB_handle_injective :
    Function.Injective (fun p : StandardHandle => swarmMeridianBExt (handleToEuc4 p)) := by
  intro p q hEq
  have hw (x : StandardHandle) (i : Fin 2) : |(x.2 : Euc 2) i / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x.2 : Euc 2) i).trans
      (mem_closedBall_zero_iff.mp x.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1p (x : StandardHandle) :
      0 < 1 - (Real.cos ((x.2 : Euc 2) 1 / 8) + Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((x.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((x.2 : Euc 2) 1 / 8))).2
    linarith
  have hr2p (x : StandardHandle) :
      0 < 1 - (Real.cos ((x.2 : Euc 2) 1 / 8) - Real.sin ((x.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((x.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((x.2 : Euc 2) 1 / 8))).1
    linarith
  have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
  simp only [swarmMeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hn1 := congrArg norm h1
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr1p p).le, Real.norm_of_nonneg (hr1p q).le,
    hrot1, hrot1, mul_one, mul_one] at hn1
  have hw1_div : (p.2 : Euc 2) 1 / 8 = (q.2 : Euc 2) 1 / 8 :=
    strictMonoOn_cos_add_sin_sw.injOn (abs_le.mp (hw p 1)) (abs_le.mp (hw q 1)) (by linarith)
  have hw1 : (p.2 : Euc 2) 1 = (q.2 : Euc 2) 1 := by linarith
  rw [hw1] at h1
  have hw0_div := rotAngle2D_shift_injOn (hw p 0) (hw q 0) (smul_right_injective Euc2 (hr1p q).ne' h1)
  have hw0 : (p.2 : Euc 2) 0 = (q.2 : Euc 2) 0 := by linarith
  have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
  simp only [swarmMeridianBExt, handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] at h2
  have hu_eq := neg_inj.mp (swarmDiskShift2D_bijective.1 (smul_right_injective Euc2 (hr2p q).ne' h2))
  exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext (by ext i; fin_cases i <;> assumption))

/-- Shifted flat-core `A`-meridian disc for `swarmModelStage`. -/
def swarmModelMeridianA : CInfFramedDisc (swarmModelStage.toThickened.basisA swarmModelIdx0) where
  framing := ⟨fun p => swarmMeridianAExt (handleToEuc4 p),
    contDiff_swarmMeridianAExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change swarmMeridianAExt (handleToEuc4 p.1) =
      swarmPsiShift (a4CliffordTwist (torusBasisAMap p))
    rw [a4CliffordTwist_basisA]
    have hnorm : ‖-(p.1.1 : Euc 2)‖ = 1 := by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp p.2
    have hw1 : |(p.1.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hr1p : 0 < 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
      linarith [cos_add_sin_gt_half hw1]
    have hr2p : 0 < 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
      linarith [cos_sub_sin_gt_half hw1]
    unfold swarmMeridianAExt swarmPsiShift
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmDiskShift2D_on_sphere hnorm, swarmAngleShift2D_smul_pos hr1p,
      swarmAngleShift2D_smul_rotBase hr2p]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    swarmMeridianA_handle_injective h⟩
  extMap := swarmMeridianAExt
  contMDiff_extMap := contDiff_swarmMeridianAExt.contMDiff
  extMap_eq := fun _ => rfl

/-- Shifted flat-core `B`-meridian disc for `swarmModelStage`. -/
def swarmModelMeridianB : CInfFramedDisc (swarmModelStage.toThickened.basisB swarmModelIdx0) where
  framing := ⟨fun p => swarmMeridianBExt (handleToEuc4 p),
    contDiff_swarmMeridianBExt.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun p => by
    change swarmMeridianBExt (handleToEuc4 p.1) =
      swarmPsiShift (a4CliffordTwist (torusBasisBMap p))
    rw [a4CliffordTwist_basisB]
    have hnorm : ‖-(p.1.1 : Euc 2)‖ = 1 := by
      rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp p.2
    have hr1p : 0 < 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
      have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2
      have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).2
      linarith
    have hr2p : 0 < 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
      have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2
      have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).1
      linarith
    unfold swarmMeridianBExt swarmPsiShift
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmDiskShift2D_on_sphere hnorm, swarmAngleShift2D_smul_rotBase hr1p,
      swarmAngleShift2D_smul_pos hr2p]
  disjoint_K := disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    swarmMeridianB_handle_injective h⟩
  extMap := swarmMeridianBExt
  contMDiff_extMap := contDiff_swarmMeridianBExt.contMDiff
  extMap_eq := fun _ => rfl

lemma swarmModelMeridianA_core_apply (x : ClosedD2) :
    swarmModelMeridianA.core x =
      euc2ProdToEuc4 (swarmMeridianRadiusA • swarmDiskShift2D (-(x : Euc 2)),
        swarmMeridianNormalA) := by
  change swarmMeridianAExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  unfold swarmMeridianAExt swarmMeridianRadiusA swarmMeridianNormalA
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, Real.cos_zero,
    Real.sin_zero, add_zero, sub_zero, swarmShiftAngle_zero]

lemma swarmModelMeridianB_core_apply (x : ClosedD2) :
    swarmModelMeridianB.core x =
      euc2ProdToEuc4 (swarmMeridianNormalB,
        swarmMeridianRadiusB • swarmDiskShift2D (-(x : Euc 2))) := by
  change swarmMeridianBExt (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
  unfold swarmMeridianBExt swarmMeridianRadiusB swarmMeridianNormalB
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, Real.cos_zero,
    Real.sin_zero, add_zero, sub_zero, swarmShiftAngle_zero]

lemma swarmModelMeridianA_core_range :
    Set.range swarmModelMeridianA.core =
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ swarmMeridianRadiusA ∧
        (euc4ToEuc2Prod z).2 = swarmMeridianNormalA} := by
  ext z; constructor
  · rintro ⟨x, rfl⟩
    rw [swarmModelMeridianA_core_apply, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨?_, rfl⟩
    rw [norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg (by norm_num [swarmMeridianRadiusA])]
    nlinarith [mem_closedBall_zero_iff.mp x.2,
      show (0 : ℝ) < swarmMeridianRadiusA by norm_num [swarmMeridianRadiusA]]
  · rintro ⟨h1, h2⟩
    have hr : 0 < swarmMeridianRadiusA := by norm_num [swarmMeridianRadiusA]
    obtain ⟨w, hw⟩ := swarmDiskShift2D_bijective.2 (swarmMeridianRadiusA⁻¹ • (euc4ToEuc2Prod z).1)
    have hwn : ‖w‖ ≤ 1 := by
      rw [← norm_swarmDiskShift2D w, hw, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]; linarith
    let x : ClosedD2 := ⟨-w, mem_closedBall_zero_iff.mpr (by rwa [norm_neg])⟩
    refine ⟨x, ?_⟩
    rw [swarmModelMeridianA_core_apply]
    change euc2ProdToEuc4 (swarmMeridianRadiusA • swarmDiskShift2D (-(-w)), swarmMeridianNormalA) = z
    rw [neg_neg, hw, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← h2]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma swarmModelMeridianB_core_range :
    Set.range swarmModelMeridianB.core =
      {z : Euc4 | (euc4ToEuc2Prod z).1 = swarmMeridianNormalB ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ swarmMeridianRadiusB} := by
  ext z; constructor
  · rintro ⟨x, rfl⟩
    rw [swarmModelMeridianB_core_apply, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨rfl, ?_⟩
    rw [norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg (by norm_num [swarmMeridianRadiusB])]
    nlinarith [mem_closedBall_zero_iff.mp x.2,
      show (0 : ℝ) < swarmMeridianRadiusB by norm_num [swarmMeridianRadiusB]]
  · rintro ⟨h1, h2⟩
    have hr : 0 < swarmMeridianRadiusB := by norm_num [swarmMeridianRadiusB]
    obtain ⟨w, hw⟩ := swarmDiskShift2D_bijective.2 (swarmMeridianRadiusB⁻¹ • (euc4ToEuc2Prod z).2)
    have hwn : ‖w‖ ≤ 1 := by
      rw [← norm_swarmDiskShift2D w, hw, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]; linarith
    let x : ClosedD2 := ⟨-w, mem_closedBall_zero_iff.mpr (by rwa [norm_neg])⟩
    refine ⟨x, ?_⟩
    rw [swarmModelMeridianB_core_apply]
    change euc2ProdToEuc4 (swarmMeridianNormalB, swarmMeridianRadiusB • swarmDiskShift2D (-(-w))) = z
    rw [neg_neg, hw, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← h1]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- Every point of `swarmModelMeridianA.framing` has `z 2 > 0` AND `z 3 > 0`! -/
lemma swarmModelMeridianA_framing_pos (p : StandardHandle) :
    0 < (swarmModelMeridianA.framing p) 2 ∧ 0 < (swarmModelMeridianA.framing p) 3 := by
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr2 : 0 < 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [cos_sub_sin_gt_half hw1]
  have hcos := cos_swarmShiftAngle_pos_of_abs_le hw0
  have hsin := sin_swarmShiftAngle_pos_of_abs_le hw0
  change 0 < (swarmMeridianAExt (handleToEuc4 p)) 2 ∧ 0 < (swarmMeridianAExt (handleToEuc4 p)) 3
  unfold swarmMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc2ProdToEuc4, rotAngle2D, torusBaseE0,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, sub_zero, add_zero]
  exact ⟨mul_pos hr2 hcos, mul_pos hr2 hsin⟩

/-- Every point of `swarmModelMeridianB.framing` has `z 0 > 0` AND `z 1 > 0`! -/
lemma swarmModelMeridianB_framing_pos (p : StandardHandle) :
    0 < (swarmModelMeridianB.framing p) 0 ∧ 0 < (swarmModelMeridianB.framing p) 1 := by
  have hw0 : |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hr1 : 0 < 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).2
    linarith
  have hcos := cos_swarmShiftAngle_pos_of_abs_le hw0
  have hsin := sin_swarmShiftAngle_pos_of_abs_le hw0
  change 0 < (swarmMeridianBExt (handleToEuc4 p)) 0 ∧ 0 < (swarmMeridianBExt (handleToEuc4 p)) 1
  unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc2ProdToEuc4, rotAngle2D, torusBaseE0,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, sub_zero, add_zero]
  exact ⟨mul_pos hr1 hcos, mul_pos hr1 hsin⟩

lemma swarmModelMeridianA_disjoint_whitneyQuarter :
    Disjoint (Set.range swarmModelMeridianA.framing) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hW
  linarith [(swarmModelMeridianA_framing_pos p).2, hW.2.2.2]

lemma swarmModelMeridianB_disjoint_whitneyQuarter :
    Disjoint (Set.range swarmModelMeridianB.framing) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hW
  linarith [(swarmModelMeridianB_framing_pos p).2, hW.2.1]

lemma swarmModelMeridianA_disjoint_puncture :
    Disjoint (Set.range swarmModelMeridianA.framing) (Set.range swarmModelPuncture.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have h1 := (swarmModelMeridianA_framing_pos p).1
  have h2 := (swarmModelPuncture_framing_neg q).2
  rw [hEq] at h2; linarith

lemma swarmModelMeridianB_disjoint_puncture :
    Disjoint (Set.range swarmModelMeridianB.framing) (Set.range swarmModelPuncture.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have h1 := (swarmModelMeridianB_framing_pos p).1
  have h2 := (swarmModelPuncture_framing_neg q).1
  rw [hEq] at h2; linarith

lemma swarmModelMeridianA_snd_norm_gt_one (p : StandardHandle) :
    1 < ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := cos_sub_sin_gt_half hw1
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  change 1 < ‖(euc4ToEuc2Prod (swarmMeridianAExt (handleToEuc4 p))).2‖
  unfold swarmMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg (by linarith)]
  linarith

lemma swarmModelMeridianB_snd_norm_lt_one (p : StandardHandle) :
    ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2‖ < 1 := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcs := cos_sub_sin_gt_half hw1
  have hrad_pos : 0 < 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).1
    linarith
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).2‖ < 1
  unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg hrad_pos.le]
  nlinarith

lemma swarmModelMeridians_disjoint :
    Disjoint (Set.range swarmModelMeridianA.framing) (Set.range swarmModelMeridianB.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have h1 := swarmModelMeridianA_snd_norm_gt_one p
  have h2 := swarmModelMeridianB_snd_norm_lt_one q
  rw [hEq] at h2; linarith

lemma swarmModelMeridianA_framing_subset_ball2 :
    Set.range swarmModelMeridianA.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1_le : ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (swarmMeridianAExt (handleToEuc4 p))).1‖ ≤ _
    unfold swarmMeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    rw [norm_smul, norm_swarmDiskShift2D, norm_neg, Real.norm_of_nonneg (by linarith)]
    nlinarith [mem_closedBall_zero_iff.mp p.1.2]
  have h2_le : ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (swarmMeridianAExt (handleToEuc4 p))).2‖ ≤ _
    unfold swarmMeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hsq : ‖swarmModelMeridianA.framing p‖ ^ 2 =
      ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (swarmModelMeridianA.framing p),
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).1,
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2]

lemma swarmModelMeridianB_framing_subset_ball2 :
    Set.range swarmModelMeridianB.framing ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1_le : ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1‖ ≤ 33 / 32 := by
    change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ ≤ _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hc := abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))
    have hs := abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))
    have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2_le := swarmModelMeridianB_snd_norm_lt_one p
  have hsq : ‖swarmModelMeridianB.framing p‖ ^ 2 =
      ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (swarmModelMeridianB.framing p),
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1,
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).2]

lemma swarmModelMeridianA_disjoint_planeA :
    Disjoint (Set.range swarmModelMeridianA.core) DiffTop.PlaneA := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hPA
  have hpos := (swarmModelMeridianA_framing_pos (x, ⟨0, mem_closedBall_self zero_le_one⟩)).1
  change (swarmModelMeridianA.core x) 2 > 0 at hpos
  linarith [hPA.1]

lemma swarmModelMeridianB_disjoint_planeB :
    Disjoint (Set.range swarmModelMeridianB.core) DiffTop.PlaneB := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hPB
  have hpos := (swarmModelMeridianB_framing_pos (x, ⟨0, mem_closedBall_self zero_le_one⟩)).1
  change (swarmModelMeridianB.core x) 0 > 0 at hpos
  linarith [hPB.1]

lemma swarmModelMeridianA_inter_planeB_eq :
    Set.range swarmModelMeridianA.core ∩ DiffTop.PlaneB =
      {euc2ProdToEuc4 (0, swarmMeridianNormalA)} := by
  ext z; constructor
  · rintro ⟨⟨x, rfl⟩, hPB⟩
    rw [swarmModelMeridianA_core_apply] at hPB ⊢
    have h0 : swarmMeridianRadiusA * (swarmDiskShift2D (-(x : Euc 2))) 0 = 0 := by
      simpa [euc2ProdToEuc4] using hPB.1
    have h1 : swarmMeridianRadiusA * (swarmDiskShift2D (-(x : Euc 2))) 1 = 0 := by
      simpa [euc2ProdToEuc4] using hPB.2
    have hr : swarmMeridianRadiusA ≠ 0 := by norm_num [swarmMeridianRadiusA]
    have hsh : swarmDiskShift2D (-(x : Euc 2)) = 0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hr
      · exact (mul_eq_zero.mp h1).resolve_left hr
    simp [hsh]
  · rintro rfl
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, ⟨rfl, rfl⟩⟩
    rw [swarmModelMeridianA_core_apply]; simp [swarmDiskShift2D]

lemma swarmModelMeridianB_inter_planeA_eq :
    Set.range swarmModelMeridianB.core ∩ DiffTop.PlaneA =
      {euc2ProdToEuc4 (swarmMeridianNormalB, 0)} := by
  ext z; constructor
  · rintro ⟨⟨x, rfl⟩, hPA⟩
    rw [swarmModelMeridianB_core_apply] at hPA ⊢
    have h2 : swarmMeridianRadiusB * (swarmDiskShift2D (-(x : Euc 2))) 0 = 0 := by
      simpa [euc2ProdToEuc4] using hPA.1
    have h3 : swarmMeridianRadiusB * (swarmDiskShift2D (-(x : Euc 2))) 1 = 0 := by
      simpa [euc2ProdToEuc4] using hPA.2
    have hr : swarmMeridianRadiusB ≠ 0 := by norm_num [swarmMeridianRadiusB]
    have hsh : swarmDiskShift2D (-(x : Euc 2)) = 0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h2).resolve_left hr
      · exact (mul_eq_zero.mp h3).resolve_left hr
    simp [hsh]
  · rintro rfl
    refine ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩, ⟨rfl, rfl⟩⟩
    rw [swarmModelMeridianB_core_apply]; simp [swarmDiskShift2D]

/-! ## Section 6: Universal Lift into Any `SmoothChart4D M K` (With All `v4` Clause 1 Fields) -/

section ChartLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Complete lifted shifted genus-1 Clifford torus model inside any `SmoothChart4D M K`
with `4 * C.scale < C.radius`, including ALL `P1APreparedStage3Output_v4` Clause 1 fields
(`punctureCap : SmoothCap4D`, global injectivity, interior disjointness from `body.thickening`,
and radial-inversion seam gluing at `r₀ = 1/2`), PLUS both meridian framings completely disjoint
from `ModelWhitneyQuarter` and from `puncture.framing`! -/
structure SwarmLiftedCliffordModel {K Obs : Set M} (C : SmoothChart4D M K) (hKObs : K ⊆ Obs) where
  b_Sigma : FramedDiskBoundary M Obs
  model : SmoothModelSurfaceStage4D b_Sigma
  genus_one : model.toThickened.genus = 1
  punctureCap : SmoothCap4D b_Sigma
  puncture_inj : Function.Injective punctureCap.disc.framing
  puncture_open_disj_body :
    Disjoint (punctureCap.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      model.toThickened.thickening
  puncture_seam_smooth :
    ∀ (u v : Euc 2), (1 / 2 : ℝ) < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ model.baseOpenDom ∧
      punctureCap.disc.extMap (euc2ProdToEuc4 (u, v)) =
        model.baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v))
  meridianA : CInfFramedDisc (preparedWeakenBoundary (model.toThickened.basisA
    ((0 : Fin 1).cast genus_one.symm)) hKObs)
  meridianB : CInfFramedDisc (preparedWeakenBoundary (model.toThickened.basisB
    ((0 : Fin 1).cast genus_one.symm)) hKObs)
  puncture_core_embedding : IsEmbedding punctureCap.disc.core
  puncture_core_in_torus : Set.range punctureCap.disc.core ⊆ C.scaledEmbed '' DiffTop.CliffordTorus 1
  body_eq : model.toThickened.coreSurface =
    (C.scaledEmbed '' DiffTop.CliffordTorus 1) \
      (punctureCap.disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
  puncture_avoids_basisA : Disjoint (Set.range punctureCap.disc.framing)
    (Set.range (model.toThickened.basisA ((0 : Fin 1).cast genus_one.symm)).map)
  puncture_avoids_basisB : Disjoint (Set.range punctureCap.disc.framing)
    (Set.range (model.toThickened.basisB ((0 : Fin 1).cast genus_one.symm)).map)
  body_in_tubNhd : model.toThickened.thickening ⊆ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
  puncture_in_tubNhd : Set.range punctureCap.disc.framing ⊆ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
  body_in_ball2 : model.toThickened.thickening ⊆ C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  puncture_in_ball2 : Set.range punctureCap.disc.framing ⊆ C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  meridianA_in_ball2 : Set.range meridianA.framing ⊆ C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  meridianB_in_ball2 : Set.range meridianB.framing ⊆ C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  meridianA_core_eq : Set.range meridianA.core =
    C.scaledEmbed '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ swarmMeridianRadiusA ∧
      (euc4ToEuc2Prod z).2 = swarmMeridianNormalA}
  meridianB_core_eq : Set.range meridianB.core =
    C.scaledEmbed '' {z : Euc4 | (euc4ToEuc2Prod z).1 = swarmMeridianNormalB ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ swarmMeridianRadiusB}
  meridians_disjoint : Disjoint (Set.range meridianA.framing) (Set.range meridianB.framing)
  meridianA_disjoint_puncture : Disjoint (Set.range meridianA.framing) (Set.range punctureCap.disc.framing)
  meridianB_disjoint_puncture : Disjoint (Set.range meridianB.framing) (Set.range punctureCap.disc.framing)
  meridianA_disjoint_whitney : Disjoint (Set.range meridianA.framing)
    (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
  meridianB_disjoint_whitney : Disjoint (Set.range meridianB.framing)
    (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
  body_core_inter_whitney :
    model.toThickened.coreSurface ∩
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) =
      {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))}
  puncture_disjoint_whitney :
    Disjoint (Set.range punctureCap.disc.framing)
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))

private lemma cliffordTorus_one_subset_closedBall4 :
    DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
  nlinarith [norm_nonneg z]

private lemma swarmLift_disjoint_whitney_aux {K : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) {S : Set Euc4} (hS2 : S ⊆ Metric.closedBall (0 : Euc4) 2)
    (hDisj : Disjoint S DiffTop.ModelWhitneyQuarter) :
    Disjoint (C.scaledEmbed '' S)
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) := by
  have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, ⟨hwQ, hw4⟩, hEq⟩
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hS2 hz)
  have hzw : z = w := hInj4 hz4 hw4 hEq.symm
  rw [← hzw] at hwQ
  exact Set.disjoint_left.mp hDisj hz hwQ

private lemma swarmLift_body_core_inter_whitney_aux {K : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) :
    (C.scaledEmbed '' swarmModelStage.toThickened.coreSurface) ∩
      (C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) =
      {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := by
  have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
  have hCore_sub : swarmModelStage.toThickened.coreSurface ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (swarmModelStage.toThickened.coreSurface_subset.trans
      (swarmModelStage_thickening_subset_ball2.trans (Metric.ball_subset_ball (by norm_num)))).trans
      Metric.ball_subset_closedBall
  ext y; constructor
  · rintro ⟨⟨z, hz, rfl⟩, ⟨w, ⟨hwQ, hw4⟩, hEq⟩⟩
    have hEq_zw : z = w := hInj4 (hCore_sub hz) hw4 hEq.symm
    rw [← hEq_zw] at hwQ
    have hmem : z ∈ swarmModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter := ⟨hz, hwQ⟩
    rw [swarmModelStage_coreSurface_inter_whitneyQuarter] at hmem
    simp [Set.mem_singleton_iff.mp hmem]
  · rintro rfl
    have hmem : DiffTop.cliffordParam 1 (0, 0) ∈
        swarmModelStage.toThickened.coreSurface ∩ DiffTop.ModelWhitneyQuarter := by
      rw [swarmModelStage_coreSurface_inter_whitneyQuarter]; rfl
    exact ⟨⟨_, hmem.1, rfl⟩, ⟨_, ⟨hmem.2, hCore_sub hmem.1⟩, rfl⟩⟩

private lemma swarmLift_body_eq_aux {K : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) :
    C.scaledEmbed '' swarmModelStage.toThickened.coreSurface =
      (C.scaledEmbed '' DiffTop.CliffordTorus 1) \
        ((C.scaledEmbed ∘ swarmModelPuncture.core) '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) := by
  have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
  rw [swarmModelStage_coreSurface_eq]
  have hsub : swarmModelPuncture.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1} ⊆ DiffTop.CliffordTorus 1 :=
    (Set.image_subset_range _ _).trans swarmModelPuncture_core_subset_torus
  rw [(hInj4.mono cliffordTorus_one_subset_closedBall4).image_sdiff, Set.inter_eq_right.mpr hsub]
  congr 1; exact (Set.image_comp C.scaledEmbed swarmModelPuncture.core _).symm

set_option maxHeartbeats 400000 in
set_option cleanup.letToHave false in
/-- Universal lift of the shifted twisted Clifford model into any `SmoothChart4D M K`
with `4 * C.scale < C.radius`. -/
def swarmLiftCliffordModel {K Obs : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs) :
    SwarmLiftedCliffordModel C hKObs := by
  let φ := OpenChart4D_A4.ofSmoothChart4D C hR
  have hS4 : swarmModelStage.toThickened.thickening ⊆ Metric.ball (0 : Euc4) 4 :=
    swarmModelStage_thickening_subset_ball2.trans (Metric.ball_subset_ball (by norm_num))
  have hb4 : Set.range swarmModelBoundary.map ⊆ Metric.ball (0 : Euc4) 4 :=
    swarmModelStage.toThickened.bdry_subset.trans hS4
  have hbObs : Disjoint (C.scaledEmbed '' Set.range swarmModelBoundary.map) Obs :=
    hObsBody.mono_left (Set.image_mono swarmModelStage.toThickened.bdry_subset)
  let b_Sigma : FramedDiskBoundary M Obs := φ.boundary swarmModelBoundary hb4 hbObs
  let model : SmoothModelSurfaceStage4D b_Sigma :=
    φ.stage swarmModelStage hS4 hObsBody (fun _ => rfl)
  have hP2_all : ∀ z : Euc4, swarmModelPunctureExt z ∈ Metric.closedBall (0 : Euc4) 2 :=
    fun z => Metric.ball_subset_closedBall (swarmModelPunctureExt_mem_ball2 z)
  have hP2 : Set.range swarmModelPuncture.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    fun _ ⟨p, hp⟩ => hp ▸ hP2_all (handleToEuc4 p)
  have hP4 : Set.range swarmModelPuncture.framing ⊆ Metric.ball (0 : Euc4) 4 :=
    hP2.trans (Metric.closedBall_subset_ball (by norm_num))
  let punctureDisc : CInfFramedDisc b_Sigma :=
    C.liftCInfFramedDisc_A4 hR swarmModelPuncture hP2 hObsPunc (fun _ => rfl)
  have hpunc_ext_eq : ∀ z : Euc4,
      punctureDisc.extMap z = C.scaledEmbed (swarmModelPunctureExt z) := fun z => by
    change C.scaledEmbed (a4BallClamp (swarmModelPunctureExt z)) = C.scaledEmbed (swarmModelPunctureExt z)
    rw [a4BallClamp_eq_self (hP2_all z)]
  have hPunc_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (punctureDisc.extMap (handleToEuc4 p)) ∘ punctureDisc.extMap)
        (handleToEuc4 p)) := fun p => by
    have hEq : punctureDisc.extMap = φ.map ∘ swarmModelPunctureExt := funext hpunc_ext_eq
    rw [hEq]
    exact φ.comp_regular contDiff_swarmModelPunctureExt.contDiffAt
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)))
      (swarmModelPunctureExt_bijective_fderiv p)
  have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
  have hPunc_open_disj :
      Disjoint (punctureDisc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        model.toThickened.thickening := by
    change Disjoint ((C.scaledEmbed ∘ swarmModelPuncture.framing) '' _)
      (C.scaledEmbed '' swarmModelStage.toThickened.thickening)
    rw [Set.image_comp]
    exact φ.image_disjoint ((Set.image_subset_range _ _).trans hP4) hS4 swarmModelPuncture_open_disj_body
  let punctureCap : SmoothCap4D b_Sigma := {
    disc := punctureDisc
    bij_fderiv := hPunc_bij
    open_disj_bdy := hPunc_open_disj.mono_right model.toThickened.bdry_subset }
  have hMA2 : Set.range swarmModelMeridianA.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    swarmModelMeridianA_framing_subset_ball2.trans Metric.ball_subset_closedBall
  have hMB2 : Set.range swarmModelMeridianB.framing ⊆ Metric.closedBall (0 : Euc4) 2 :=
    swarmModelMeridianB_framing_subset_ball2.trans Metric.ball_subset_closedBall
  have hMA4 : Set.range swarmModelMeridianA.framing ⊆ Metric.ball (0 : Euc4) 4 :=
    swarmModelMeridianA_framing_subset_ball2.trans (Metric.ball_subset_ball (by norm_num))
  have hMB4 : Set.range swarmModelMeridianB.framing ⊆ Metric.ball (0 : Euc4) 4 :=
    swarmModelMeridianB_framing_subset_ball2.trans (Metric.ball_subset_ball (by norm_num))
  have hMAK : Disjoint (C.scaledEmbed '' Set.range swarmModelMeridianA.framing) K :=
    C.disjoint_K.mono_left ((Set.image_mono (hMA2.trans (Metric.closedBall_subset_closedBall
      (by norm_num : (2 : ℝ) ≤ 4)))).trans (C.scaledEmbed_subset_imgBall hR.le))
  have hMBK : Disjoint (C.scaledEmbed '' Set.range swarmModelMeridianB.framing) K :=
    C.disjoint_K.mono_left ((Set.image_mono (hMB2.trans (Metric.closedBall_subset_closedBall
      (by norm_num : (2 : ℝ) ≤ 4)))).trans (C.scaledEmbed_subset_imgBall hR.le))
  let meridianA : CInfFramedDisc (preparedWeakenBoundary
      (model.toThickened.basisA ((0 : Fin 1).cast rfl)) hKObs) :=
    C.liftCInfFramedDisc_A4 hR swarmModelMeridianA hMA2 hMAK (fun _ => rfl)
  let meridianB : CInfFramedDisc (preparedWeakenBoundary
      (model.toThickened.basisB ((0 : Fin 1).cast rfl)) hKObs) :=
    C.liftCInfFramedDisc_A4 hR swarmModelMeridianB hMB2 hMBK (fun _ => rfl)
  refine {
    b_Sigma := b_Sigma
    model := model
    genus_one := rfl
    punctureCap := punctureCap
    puncture_inj := fun p q hEq =>
      swarmModelPuncture_handle_injective (hInj4
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hP2 ⟨p, rfl⟩))
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (hP2 ⟨q, rfl⟩)) hEq)
    puncture_open_disj_body := hPunc_open_disj
    puncture_seam_smooth := fun u v hu_lo hu_hi hv => by
      obtain ⟨hdom, hEq⟩ := swarmModelPunctureExt_seam_eq hu_lo hu_hi hv
      refine ⟨⟨hdom, ?_⟩, ?_⟩
      · change swarmModelStage.baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v)) ∈ Metric.ball (0 : Euc4) 4
        rw [← hEq]
        exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelPunctureExt_mem_ball2 _)
      · change punctureDisc.extMap (euc2ProdToEuc4 (u, v)) =
          C.scaledEmbed (swarmModelStage.baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v)))
        rw [hpunc_ext_eq, hEq]
    meridianA := meridianA
    meridianB := meridianB
    puncture_core_embedding := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      refine (punctureCap.disc.core.continuous.isClosedEmbedding fun x y hEq => ?_).isEmbedding
      exact congrArg Prod.fst (swarmModelPuncture_handle_injective (hInj4
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)
          (hP2 ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)
          (hP2 ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)) hEq))
    puncture_core_in_torus := by
      change Set.range (C.scaledEmbed ∘ swarmModelPuncture.core) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono swarmModelPuncture_core_subset_torus
    body_eq := swarmLift_body_eq_aux C hR
    puncture_avoids_basisA := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing))
        (Set.range (C.scaledEmbed ∘ (swarmModelStage.toThickened.basisA swarmModelIdx0).map))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint hP4 ((swarmModelStage.toThickened.basisA_subset swarmModelIdx0).trans hS4)
        swarmModelPuncture_disjoint_basisA
    puncture_avoids_basisB := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing))
        (Set.range (C.scaledEmbed ∘ (swarmModelStage.toThickened.basisB swarmModelIdx0).map))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint hP4 ((swarmModelStage.toThickened.basisB_subset swarmModelIdx0).trans hS4)
        swarmModelPuncture_disjoint_basisB
    body_in_tubNhd := Set.image_mono swarmModelStage_thickening_subset_tubNhd
    puncture_in_tubNhd := by
      change Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono swarmModelPuncture_framing_subset_tubNhd
    body_in_ball2 := Set.image_mono swarmModelStage_thickening_subset_ball2
    puncture_in_ball2 := by
      change Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono (fun _ ⟨p, hp⟩ => hp ▸ swarmModelPunctureExt_mem_ball2 _)
    meridianA_in_ball2 := by
      change Set.range (C.scaledEmbed ∘ swarmModelMeridianA.framing) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono swarmModelMeridianA_framing_subset_ball2
    meridianB_in_ball2 := by
      change Set.range (C.scaledEmbed ∘ swarmModelMeridianB.framing) ⊆ _
      rw [Set.range_comp]; exact Set.image_mono swarmModelMeridianB_framing_subset_ball2
    meridianA_core_eq := by
      change Set.range (C.scaledEmbed ∘ swarmModelMeridianA.core) = _
      rw [Set.range_comp, swarmModelMeridianA_core_range]
    meridianB_core_eq := by
      change Set.range (C.scaledEmbed ∘ swarmModelMeridianB.core) = _
      rw [Set.range_comp, swarmModelMeridianB_core_range]
    meridians_disjoint := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelMeridianA.framing))
        (Set.range (C.scaledEmbed ∘ swarmModelMeridianB.framing))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint hMA4 hMB4 swarmModelMeridians_disjoint
    meridianA_disjoint_puncture := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelMeridianA.framing))
        (Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint hMA4 hP4 swarmModelMeridianA_disjoint_puncture
    meridianB_disjoint_puncture := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelMeridianB.framing))
        (Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing))
      rw [Set.range_comp, Set.range_comp]
      exact φ.image_disjoint hMB4 hP4 swarmModelMeridianB_disjoint_puncture
    meridianA_disjoint_whitney := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelMeridianA.framing)) _
      rw [Set.range_comp]
      exact swarmLift_disjoint_whitney_aux C hR hMA2 swarmModelMeridianA_disjoint_whitneyQuarter
    meridianB_disjoint_whitney := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelMeridianB.framing)) _
      rw [Set.range_comp]
      exact swarmLift_disjoint_whitney_aux C hR hMB2 swarmModelMeridianB_disjoint_whitneyQuarter
    body_core_inter_whitney := swarmLift_body_core_inter_whitney_aux C hR
    puncture_disjoint_whitney := by
      change Disjoint (Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing)) _
      rw [Set.range_comp]
      exact swarmLift_disjoint_whitney_aux C hR hP2 swarmModelPuncture_disjoint_whitneyQuarter }

end ChartLift

end AngleShift

#print axioms swarmAngleShift2D_bijective_fderiv
#print axioms swarmDiskShift2D_bijective
#print axioms swarmPsiShift_bijective_fderiv
#print axioms swarmModelPunctureExt_seam_eq
#print axioms swarmModelPunctureExt_bijective_fderiv
#print axioms swarmModelPuncture_open_disj_body
#print axioms swarmModelMeridianA_disjoint_whitneyQuarter
#print axioms swarmModelMeridianB_disjoint_whitneyQuarter
#print axioms swarmLiftCliffordModel

end Poincare4DModern.Core
