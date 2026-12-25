import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Parallel Punctured Shifted Clifford Torus Copies (`SwarmTorusParallelCopy4D`)

Constructs arbitrarily many pairwise-disjoint parallel punctured copies of the closed shifted
Clifford torus `swarmModelStage ∪ swarmModelPuncture` (`BKKPR15_16Stage4_SwarmShiftedClifford4D`),
each:
1. Punctured right at its unique transverse intersection with `DiffTop.ModelWhitneyQuarter`
   (`(1 + sin α / 64, 0, 1 - sin α / 64, 0)`), via an explicit `C^∞` orientation-preserving circle
   and disk diffeomorphism `swarmPuncDiskDiffeo2D : SmoothEucDiffeo 2` fixing the `basisA`/`basisB`
   strips `|angle - π| ≤ 3/16` identically;
2. Contained 100% inside `swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing`
   (hence inheriting all foreign-Whitney, foreign-body, obstacle, and collar clearances verbatim);
3. Satisfying the exact algebraic separation `‖z₁‖ > ‖z₂‖` and `‖z₁‖ > 63/64` everywhere (hence
   100% disjoint from every long-neck contraction sphere neck `‖z₁‖ ≤ ‖z₂‖` and `w₁ = 0` meridian
   collar `‖z₁‖ = 63/64`!);
4. Matching `SmoothCap4D.subCap` (reparametrized on the base by `swarmPuncDiskDiffeo2D` and optional
   normal reflection `flipV1`) identically on `torusBasisAMap` and `torusBasisBMap`, preserving
   real core images and orientation signs!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Unique Zero `swarmParZeroAngle` & Smooth `C^∞` Puncture-Shift Disk Diffeomorphism -/

section PunctureShiftDiffeo

private lemma exists_swarmParZeroAngle :
    ∃ φ : ℝ, swarmShiftAngle φ = 0 ∧ -(1 / 2 : ℝ) < φ ∧ φ < -(2 / 5 : ℝ) := by
  have hlo : swarmShiftAngle (-(1 / 2 : ℝ)) < 0 := by
    unfold swarmShiftAngle
    rw [Real.sin_neg]
    have hsin : Real.sin (1 / 2 : ℝ) < 1 / 2 := Real.sin_lt (by norm_num)
    linarith
  have hhi : 0 < swarmShiftAngle (-(2 / 5 : ℝ)) := by
    unfold swarmShiftAngle
    rw [Real.sin_neg]
    have hsin : (2 / 5 : ℝ) - (2 / 5 : ℝ) ^ 3 / 6 < Real.sin (2 / 5) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (swarmShiftAngle (-(1 / 2 : ℝ))) (swarmShiftAngle (-(2 / 5 : ℝ))) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hφ0⟩ := intermediate_value_Icc (by norm_num : -(1 / 2 : ℝ) ≤ -(2 / 5))
    contDiff_swarmShiftAngle.continuous.continuousOn hmem
  refine ⟨φ, hφ0, lt_of_le_of_ne hφ1 (fun heq => by rw [← heq] at hφ0; linarith),
    lt_of_le_of_ne hφ2 (fun heq => by rw [heq] at hφ0; linarith)⟩

/-- Unique zero `φ_* ∈ (-1/2, -2/5)` of `swarmShiftAngle`. -/
def swarmParZeroAngle : ℝ := Classical.choose exists_swarmParZeroAngle

lemma swarmShiftAngle_swarmParZeroAngle : swarmShiftAngle swarmParZeroAngle = 0 :=
  (Classical.choose_spec exists_swarmParZeroAngle).1

lemma swarmParZeroAngle_bounds : -(1 / 2 : ℝ) < swarmParZeroAngle ∧ swarmParZeroAngle < -(2 / 5 : ℝ) :=
  (Classical.choose_spec exists_swarmParZeroAngle).2

/-- Target puncture angle `β_* = π + φ_* ∈ (π - 1/2, π - 2/5)`. -/
def swarmParBeta : ℝ := Real.pi + swarmParZeroAngle

lemma swarmParBeta_bounds : Real.pi - 1 / 2 < swarmParBeta ∧ swarmParBeta < Real.pi - 2 / 5 := by
  unfold swarmParBeta
  obtain ⟨hlo, hhi⟩ := swarmParZeroAngle_bounds
  constructor <;> linarith

lemma swarmParBeta_pos : 0 < swarmParBeta := by
  have hpi := Real.two_le_pi
  linarith [swarmParBeta_bounds.1]

/-- Global uniform bound on `|deriv Real.smoothTransition x|`. -/
private lemma swarmPar_exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcont : Continuous (fun x : ℝ => |deriv Real.smoothTransition x|) :=
    ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)).abs
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition x₀| + 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · have hle : |deriv Real.smoothTransition x| ≤ |deriv Real.smoothTransition x₀| := hx₀ hx
    linarith
  · have hzero : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.mp hx with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
            fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
            fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]; positivity

private def swarmSTBound : ℝ := Classical.choose swarmPar_exists_smoothTransition_deriv_bound

private lemma swarmSTBound_pos : 0 < swarmSTBound :=
  (Classical.choose_spec swarmPar_exists_smoothTransition_deriv_bound).1

private lemma abs_deriv_smoothTransition_le (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ swarmSTBound :=
  (Classical.choose_spec swarmPar_exists_smoothTransition_deriv_bound).2 x

/-- Smooth cutoff on `cos θ`: equals `0` for `cos θ ≤ -975/1000` (covering `|θ - π| ≤ 3/16`),
and equals `1` for `cos θ ≥ -974/1000` (covering all `θ ∈ [-1/4, π - 1/4]`). -/
def swarmStepBump (x : ℝ) : ℝ :=
  Real.smoothTransition (1000 * (x + 975 / 1000))

lemma contDiff_swarmStepBump : ContDiff ℝ ∞ swarmStepBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

lemma swarmStepBump_zero_of_le {x : ℝ} (hx : x ≤ -(975 / 1000 : ℝ)) : swarmStepBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma swarmStepBump_one_of_ge {x : ℝ} (hx : -(974 / 1000 : ℝ) ≤ x) : swarmStepBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma swarmStepBump_bounds (x : ℝ) : 0 ≤ swarmStepBump x ∧ swarmStepBump x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma hasDerivAt_swarmStepBump (x : ℝ) :
    HasDerivAt swarmStepBump (1000 * deriv Real.smoothTransition (1000 * (x + 975 / 1000))) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1000 * (t + 975 / 1000)) 1000 x := by
    simpa using ((hasDerivAt_id x).add_const (975 / 1000 : ℝ)).const_mul (1000 : ℝ)
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1000 * (x + 975 / 1000)))
      (1000 * (x + 975 / 1000)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt swarmStepBump
      (deriv Real.smoothTransition (1000 * (x + 975 / 1000)) * 1000) x := h2.comp x h1
  rwa [mul_comm] at hcomp

lemma abs_deriv_swarmStepBump_le (x : ℝ) :
    |deriv swarmStepBump x| ≤ 1000 * swarmSTBound := by
  rw [(hasDerivAt_swarmStepBump x).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
  exact mul_le_mul_of_nonneg_left (abs_deriv_smoothTransition_le _) (by norm_num)

lemma cos_quarter_lt : Real.cos (1 / 4 : ℝ) < 974 / 1000 := by
  have hsin : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
    Real.sin_gt_sub_cube (by norm_num)
  have h2 : Real.cos (1 / 4 : ℝ) = 1 - 2 * Real.sin (1 / 8) ^ 2 := by
    have h := Real.cos_two_mul' (1 / 8 : ℝ)
    have hcs := Real.cos_sq_add_sin_sq (1 / 8 : ℝ)
    rw [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num] at h
    linarith
  rw [h2]
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 := by norm_num
  nlinarith

lemma cos_le_neg_of_near_pi {θ : ℝ} (hθ : |θ - Real.pi| ≤ 3 / 16) :
    Real.cos θ ≤ -(975 / 1000 : ℝ) := by
  have h1 : Real.cos θ = -Real.cos (θ - Real.pi) := by
    conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
  rw [h1]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := θ - Real.pi)
  have hsq : (θ - Real.pi) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  linarith

lemma cos_ge_of_mem_arc {θ : ℝ} (hlo : -(1 / 4 : ℝ) ≤ θ) (hhi : θ ≤ Real.pi - 1 / 4) :
    -(974 / 1000 : ℝ) ≤ Real.cos θ := by
  have hpi := Real.two_le_pi
  have hcos_hi : Real.cos (Real.pi - 1 / 4) = -Real.cos (1 / 4) := Real.cos_pi_sub _
  by_cases h0 : 0 ≤ θ
  · have hmono : Real.cos (Real.pi - 1 / 4) ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ hhi
    linarith [cos_quarter_lt, hcos_hi, hmono]
  · push Not at h0
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hsq : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    linarith

/-- Number of small angle steps `N ≥ 1` so each step `t = swarmParBeta / N` satisfies
`t * (1000 * swarmSTBound) ≤ 1 / 2`. -/
def swarmStepCount : ℕ :=
  Nat.ceil (2000 * swarmSTBound * swarmParBeta) + 1

lemma swarmStepCount_pos : 0 < swarmStepCount := Nat.succ_pos _

/-- Step angle increment `t_* = β_* / N > 0`. -/
def swarmStepT : ℝ := swarmParBeta / (swarmStepCount : ℝ)

lemma swarmStepT_pos : 0 < swarmStepT :=
  div_pos swarmParBeta_pos (Nat.cast_pos.mpr swarmStepCount_pos)

lemma swarmStepT_bound : swarmStepT * (1000 * swarmSTBound) ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < (swarmStepCount : ℝ) := Nat.cast_pos.mpr swarmStepCount_pos
  have hceil : 2000 * swarmSTBound * swarmParBeta ≤ (swarmStepCount : ℝ) := by
    unfold swarmStepCount
    push_cast
    linarith [Nat.le_ceil (2000 * swarmSTBound * swarmParBeta)]
  unfold swarmStepT
  rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
  linarith

/-- Radial ramp `χ(r²) = Real.smoothTransition (4 * (r² - 1/4))`, equal to `0` on `r ≤ 1/2`
and `1` on `r ≥ √2 / 2`. -/
def swarmRadRamp (r2 : ℝ) : ℝ :=
  Real.smoothTransition (4 * (r2 - 1 / 4))

lemma contDiff_swarmRadRamp : ContDiff ℝ ∞ swarmRadRamp :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma swarmRadRamp_zero_of_le {r2 : ℝ} (h : r2 ≤ 1 / 4) : swarmRadRamp r2 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma swarmRadRamp_one_of_ge {r2 : ℝ} (h : 1 / 2 ≤ r2) : swarmRadRamp r2 = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma swarmRadRamp_bounds (r2 : ℝ) : 0 ≤ swarmRadRamp r2 ∧ swarmRadRamp r2 ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Parametric 1D angle map for a single circle step at radial weight `c ∈ [0, 1]`. -/
def swarmStepAngleC (c θ : ℝ) : ℝ :=
  θ + swarmStepT * c * swarmStepBump (Real.cos θ)

lemma contDiff_swarmStepAngleC (c : ℝ) : ContDiff ℝ ∞ (swarmStepAngleC c) :=
  contDiff_id.add (contDiff_const.mul (contDiff_swarmStepBump.comp Real.contDiff_cos))

lemma hasDerivAt_swarmStepAngleC (c θ : ℝ) :
    HasDerivAt (swarmStepAngleC c)
      (1 + swarmStepT * c * (deriv swarmStepBump (Real.cos θ) * (-Real.sin θ))) θ := by
  have h1 : HasDerivAt (fun x : ℝ => swarmStepBump (Real.cos x))
      (deriv swarmStepBump (Real.cos θ) * (-Real.sin θ)) θ := by
    have hb : HasDerivAt swarmStepBump (deriv swarmStepBump (Real.cos θ)) (Real.cos θ) :=
      (contDiff_swarmStepBump.differentiable (by simp) _).hasDerivAt
    exact hb.comp θ (Real.hasDerivAt_cos θ)
  exact (hasDerivAt_id θ).add (h1.const_mul (swarmStepT * c))

lemma deriv_swarmStepAngleC_ge {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (θ : ℝ) :
    (1 / 2 : ℝ) ≤ deriv (swarmStepAngleC c) θ := by
  rw [(hasDerivAt_swarmStepAngleC c θ).deriv]
  have habs : |swarmStepT * c * (deriv swarmStepBump (Real.cos θ) * (-Real.sin θ))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos swarmStepT_pos, abs_of_nonneg hc0]
    have h1 := abs_deriv_swarmStepBump_le (Real.cos θ)
    have h2 := Real.abs_sin_le_one θ
    have h3 : |deriv swarmStepBump (Real.cos θ)| * |Real.sin θ| ≤ 1000 * swarmSTBound := by
      nlinarith [abs_nonneg (deriv swarmStepBump (Real.cos θ)), abs_nonneg (Real.sin θ), swarmSTBound_pos]
    have h4 : swarmStepT * c ≤ swarmStepT := mul_le_of_le_one_right swarmStepT_pos.le hc1
    have h5 : (swarmStepT * c) * (|deriv swarmStepBump (Real.cos θ)| * |Real.sin θ|) ≤
        swarmStepT * (1000 * swarmSTBound) :=
      mul_le_mul h4 h3 (by positivity) swarmStepT_pos.le
    linarith [swarmStepT_bound, h5]
  linarith [(abs_le.mp habs).1]

lemma strictMono_swarmStepAngleC {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    StrictMono (swarmStepAngleC c) :=
  strictMono_of_deriv_pos fun θ => lt_of_lt_of_le (by norm_num) (deriv_swarmStepAngleC_ge hc0 hc1 θ)

lemma swarmStepAngleC_add_two_pi (c θ : ℝ) :
    swarmStepAngleC c (θ + 2 * Real.pi) = swarmStepAngleC c θ + 2 * Real.pi := by
  unfold swarmStepAngleC; rw [Real.cos_add_two_pi]; ring

lemma swarmStepAngleC_surjective {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Surjective (swarmStepAngleC c) := by
  intro y
  have hlo : swarmStepAngleC c (y - swarmStepT - 1) ≤ y := by
    unfold swarmStepAngleC
    have hb := (swarmStepBump_bounds (Real.cos (y - swarmStepT - 1))).2
    have h1 : swarmStepT * c ≤ swarmStepT := mul_le_of_le_one_right swarmStepT_pos.le hc1
    have h2 : 0 ≤ swarmStepT * c := mul_nonneg swarmStepT_pos.le hc0
    nlinarith
  have hhi : y ≤ swarmStepAngleC c (y + 1) := by
    unfold swarmStepAngleC
    have hb := (swarmStepBump_bounds (Real.cos (y + 1))).1
    have h2 : 0 ≤ swarmStepT * c := mul_nonneg swarmStepT_pos.le hc0
    nlinarith
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (a := y - swarmStepT - 1) (b := y + 1)
    (by linarith [swarmStepT_pos])
    (contDiff_swarmStepAngleC c).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨θ, hθ⟩

/-- Single smooth norm-preserving disk step `Euc 2 → Euc 2`: equals `id` on `‖u‖ ≤ 1/2`,
equals `rotAngle2D (t_* * swarmStepBump (u 0 / ‖u‖)) u` on `‖u‖ ≥ √2 / 2` (including `S¹`). -/
def swarmStepDisk2D (u : Euc 2) : Euc 2 :=
  if u = 0 then 0 else
    rotAngle2D (swarmStepT * swarmRadRamp (‖u‖ ^ 2) * swarmStepBump (u 0 / ‖u‖)) u

lemma swarmStepDisk2D_eq_id_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    swarmStepDisk2D u = u := by
  unfold swarmStepDisk2D
  split_ifs with h0
  · exact h0.symm
  · have hsq : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
    rw [swarmRadRamp_zero_of_le hsq, mul_zero, zero_mul, rotAngle2D_zero]

lemma norm_swarmStepDisk2D (u : Euc 2) : ‖swarmStepDisk2D u‖ = ‖u‖ := by
  unfold swarmStepDisk2D
  split_ifs with h0
  · simp [h0]
  · exact norm_rotAngle2D _ u

lemma swarmStepDisk2D_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    swarmStepDisk2D (r • rotAngle2D θ torusBaseE0) =
      r • rotAngle2D (swarmStepAngleC (swarmRadRamp (r ^ 2)) θ) torusBaseE0 := by
  have hu1 : ‖rotAngle2D θ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hnorm : ‖r • rotAngle2D θ torusBaseE0‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
  have hne : r • rotAngle2D θ torusBaseE0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h0 : (r • rotAngle2D θ torusBaseE0) 0 / ‖r • rotAngle2D θ torusBaseE0‖ = Real.cos θ := by
    rw [hnorm, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    field_simp [hr.ne']
  unfold swarmStepDisk2D
  rw [ite_eq_right hne, h0, hnorm]
  unfold swarmStepAngleC
  have hsmul : ∀ (a : ℝ) (v : Euc 2), rotAngle2D a (r • v) = r • rotAngle2D a v := fun a v => by
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  rw [hsmul, ← rotAngle2D_add]
  congr 2; ring

lemma swarmStepDisk2D_on_sphere (θ : ℝ) :
    swarmStepDisk2D (rotAngle2D θ torusBaseE0) =
      rotAngle2D (swarmStepAngleC 1 θ) torusBaseE0 := by
  have h := swarmStepDisk2D_polar zero_lt_one θ
  rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
  exact h

lemma swarmStepDisk2D_bijective : Function.Bijective swarmStepDisk2D := by
  constructor
  · intro u v hEq
    have hnorm : ‖u‖ = ‖v‖ := by rw [← norm_swarmStepDisk2D u, ← norm_swarmStepDisk2D v, hEq]
    by_cases hu : u = 0
    · subst hu; rw [norm_zero] at hnorm; exact (norm_eq_zero.mp hnorm.symm).symm
    · have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [← hnorm]; exact norm_ne_zero_iff.mpr hu)
      obtain ⟨θ₁, hθ₁⟩ := euc2_polar_repr hu
      obtain ⟨θ₂, hθ₂⟩ := euc2_polar_repr hv
      have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [hθ₁, hθ₂, ← hnorm, swarmStepDisk2D_polar hr, swarmStepDisk2D_polar hr] at hEq
      have hrot := smul_right_injective Euc2 hr.ne' hEq
      obtain ⟨k, hk⟩ := (rotAngle2D_baseE0_eq_iff _ _).mp hrot
      have hc := swarmRadRamp_bounds (‖u‖ ^ 2)
      have hshift : swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2)) (θ₂ + k * (2 * Real.pi)) =
          swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2)) θ₂ + k * (2 * Real.pi) := by
        unfold swarmStepAngleC; rw [Real.cos_add_int_mul_two_pi]; ring
      rw [← hshift] at hk
      have hθeq := (strictMono_swarmStepAngleC hc.1 hc.2).injective hk
      rw [hθ₁, hθ₂, ← hnorm]
      congr 1
      exact (rotAngle2D_baseE0_eq_iff _ _).mpr ⟨k, hθeq⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy, swarmStepDisk2D]⟩
    · obtain ⟨φ, hφ⟩ := euc2_polar_repr hy
      have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hc := swarmRadRamp_bounds (‖y‖ ^ 2)
      obtain ⟨θ, hθ⟩ := swarmStepAngleC_surjective hc.1 hc.2 φ
      refine ⟨‖y‖ • rotAngle2D θ torusBaseE0, ?_⟩
      rw [swarmStepDisk2D_polar hr, hθ, ← hφ]

lemma contDiff_swarmStepDisk2D : ContDiff ℝ ∞ swarmStepDisk2D := by
  rw [contDiff_iff_contDiffAt]; intro u
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmStepDisk2D =ᶠ[𝓝 u] id :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun w hw => swarmStepDisk2D_eq_id_of_norm_le (mem_ball_zero_iff.mp hw).le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · push Not at hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let raw : Euc 2 → Euc 2 := fun w =>
      rotAngle2D (swarmStepT * swarmRadRamp (‖w‖ ^ 2) * swarmStepBump (w 0 / ‖w‖)) w
    have hraw_cd : ContDiffAt ℝ ∞ raw u := by
      have hn : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖) u := contDiffAt_norm ℝ hne
      have hsq : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) u := (contDiff_norm_sq ℝ).contDiffAt
      have hdiv : ContDiffAt ℝ ∞ (fun w : Euc 2 => w 0 / ‖w‖) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.div hn (norm_ne_zero_iff.mpr hne)
      have hang : ContDiffAt ℝ ∞
          (fun w : Euc 2 => swarmStepT * swarmRadRamp (‖w‖ ^ 2) * swarmStepBump (w 0 / ‖w‖)) u :=
        (contDiffAt_const.mul (contDiff_swarmRadRamp.contDiffAt.comp u hsq)).mul
          (contDiff_swarmStepBump.contDiffAt.comp u hdiv)
      have hcos := Real.contDiff_cos.contDiffAt.comp u hang
      have hsin := Real.contDiff_sin.contDiffAt.comp u hang
      have hw0 : ContDiffAt ℝ ∞ (fun w : Euc 2 => w 0) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
      have hw1 : ContDiffAt ℝ ∞ (fun w : Euc 2 => w 1) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (hcos.mul hw0).sub (hsin.mul hw1)
      · exact (hsin.mul hw0).add (hcos.mul hw1)
    have hev : swarmStepDisk2D =ᶠ[𝓝 u] raw :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hne) fun w hw => by
        simp [swarmStepDisk2D, raw, hw]
    exact hraw_cd.congr_of_eventuallyEq hev

/-- Bijective differential of `swarmStepDisk2D` everywhere on `Euc 2`. -/
lemma swarmStepDisk2D_bijective_fderiv (u : Euc 2) :
    Function.Bijective (fderiv ℝ swarmStepDisk2D u) := by
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmStepDisk2D =ᶠ[𝓝 u] id :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun w hw => swarmStepDisk2D_eq_id_of_norm_le (mem_ball_zero_iff.mp hw).le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · push Not at hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hr : 0 < ‖u‖ := norm_pos_iff.mpr hne
    obtain ⟨θ, hθ⟩ := euc2_polar_repr hne
    -- Use polar parameterization `P (s, t) = s • rotAngle2D t e₀` near `(‖u‖, θ)`.
    let P : ℝ × ℝ → Euc 2 := fun p => p.1 • rotAngle2D p.2 torusBaseE0
    have hP_cd : ContDiff ℝ ∞ P := by
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rotAngle2D p.2 torusBaseE0) := by
        have heq : (fun p : ℝ × ℝ => rotAngle2D p.2 torusBaseE0) =
            fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos p.2, Real.sin p.2] := by
          funext p; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
        rw [heq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp contDiff_snd
        · exact Real.contDiff_sin.comp contDiff_snd
      exact contDiff_fst.smul h1
    let p₀ : ℝ × ℝ := (‖u‖, θ)
    have hPp₀ : P p₀ = u := hθ.symm
    let Q : ℝ × ℝ → Euc 2 := swarmStepDisk2D ∘ P
    have hQ_eq : ∀ᶠ p in 𝓝 p₀, Q p = p.1 • rotAngle2D (swarmStepAngleC (swarmRadRamp (p.1 ^ 2)) p.2) torusBaseE0 :=
      Filter.Eventually.mono ((isOpen_lt continuous_const continuous_fst).mem_nhds hr)
        fun p hp => swarmStepDisk2D_polar hp p.2
    -- Differentiate `Q = swarmStepDisk2D ∘ P` along `e₁ = (1, 0)` and `e₂ = (0, 1)`.
    have hQ_hasFDeriv : DifferentiableAt ℝ Q p₀ :=
      (contDiff_swarmStepDisk2D.differentiable (by simp) _).comp p₀ (hP_cd.differentiable (by simp) _)
    -- Show `fderiv ℝ Q p₀` is injective by pairing with `e_r := rotAngle2D θ' e₀` and `e_θ := rotAngle2D (θ' + π/2) e₀`.
    let θ' : ℝ := swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2)) θ
    have hrad_dir : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖) 1 ‖u‖ := by
      have hev : (fun s : ℝ => ‖Q (s, θ)‖) =ᶠ[𝓝 ‖u‖] id := by
        filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hr] with s hs
        simp only [id_eq] at hs
        change ‖swarmStepDisk2D (s • rotAngle2D θ torusBaseE0)‖ = s
        rw [norm_swarmStepDisk2D, norm_smul, Real.norm_of_nonneg hs.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      exact (hasDerivAt_id ‖u‖).congr_of_eventuallyEq hev
    have hθ_curve : HasDerivAt (fun t : ℝ => Q (‖u‖, t))
        ((‖u‖ * deriv (swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2))) θ) •
          WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) θ := by
      let f_ang : ℝ → ℝ := swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2))
      have hev : (fun t : ℝ => Q (‖u‖, t)) =ᶠ[𝓝 θ]
          fun t => ‖u‖ • rotAngle2D (f_ang t) torusBaseE0 :=
        Filter.Eventually.of_forall fun t => swarmStepDisk2D_polar hr t
      have hderiv_ang : HasDerivAt f_ang (deriv f_ang θ) θ :=
        ((contDiff_swarmStepAngleC _).differentiable (by simp) _).hasDerivAt
      have hrot : HasDerivAt (fun t : ℝ => rotAngle2D (f_ang t) torusBaseE0)
          (deriv f_ang θ • WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) θ := by
        have hcomp : ∀ t, rotAngle2D (f_ang t) torusBaseE0 =
            (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (f_ang t), Real.sin (f_ang t)] := fun t => by
          ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
        simp_rw [hcomp]
        have hpi : HasDerivAt (fun t : ℝ => (![Real.cos (f_ang t), Real.sin (f_ang t)] : Fin 2 → ℝ))
            (![-Real.sin θ' * deriv f_ang θ, Real.cos θ' * deriv f_ang θ]) θ := by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · exact (Real.hasDerivAt_cos θ').comp θ hderiv_ang
          · exact (Real.hasDerivAt_sin θ').comp θ hderiv_ang
        have hlin := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi)
        refine hlin.congr_deriv ?_
        ext i; fin_cases i <;> simp [mul_comm]
      have hsm := hrot.const_smul ‖u‖
      rw [smul_smul] at hsm
      exact hsm.congr_of_eventuallyEq hev
    have hQ_r : HasDerivAt (fun s : ℝ => Q (s, θ)) (fderiv ℝ Q p₀ (1, 0)) ‖u‖ := by
      have h1 : HasDerivAt (fun s : ℝ => (s, θ)) (1, 0) ‖u‖ := (hasDerivAt_id ‖u‖).prodMk (hasDerivAt_const _ _)
      exact hQ_hasFDeriv.hasFDerivAt.comp_hasDerivAt ‖u‖ h1
    have hQ_t : HasDerivAt (fun t : ℝ => Q (‖u‖, t)) (fderiv ℝ Q p₀ (0, 1)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (‖u‖, t)) (0, 1) θ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id θ)
      exact hQ_hasFDeriv.hasFDerivAt.comp_hasDerivAt θ h1
    have hQt_eq : fderiv ℝ Q p₀ (0, 1) =
        (‖u‖ * deriv (swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2))) θ) •
          WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] :=
      hQ_t.unique hθ_curve
    -- Dot product of `fderiv ℝ Q p₀ (1, 0)` with `rotAngle2D θ' e₀` equals `1` (radial derivative of `‖Q(s, θ)‖`)!
    have hQ0 : Q p₀ = ‖u‖ • rotAngle2D θ' torusBaseE0 := swarmStepDisk2D_polar hr θ
    have hQ0_ne : Q p₀ ≠ 0 := by
      rw [hQ0]; exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [norm_rotAngle2D, norm_torusBaseE0]; norm_num))
    have hdot_r : inner ℝ (rotAngle2D θ' torusBaseE0) (fderiv ℝ Q p₀ (1, 0)) = 1 := by
      have hsq_d1 : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) (2 * ‖Q p₀‖) ‖u‖ := by
        have hm := hrad_dir.mul hrad_dir
        have heq : (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) = fun s => ‖Q (s, θ)‖ * ‖Q (s, θ)‖ :=
          funext fun s => sq _
        rw [heq]
        refine hm.congr_deriv ?_
        change 1 * ‖Q p₀‖ + ‖Q p₀‖ * 1 = 2 * ‖Q p₀‖
        ring
      have hsq_d2 : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖ ^ 2)
          (2 * inner ℝ (Q p₀) (fderiv ℝ Q p₀ (1, 0))) ‖u‖ := by
        have hinner : HasDerivAt (fun s : ℝ => inner ℝ (Q (s, θ)) (Q (s, θ)))
            (inner ℝ (Q p₀) (fderiv ℝ Q p₀ (1, 0)) + inner ℝ (fderiv ℝ Q p₀ (1, 0)) (Q p₀)) ‖u‖ :=
          hQ_r.inner ℝ hQ_r
        have heq : (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) = fun s => inner ℝ (Q (s, θ)) (Q (s, θ)) :=
          funext fun s => (real_inner_self_eq_norm_sq (Q (s, θ))).symm
        rw [heq]
        convert hinner using 1
        rw [real_inner_comm (fderiv ℝ Q p₀ (1, 0)) (Q p₀)]; ring
      have huniq := hsq_d2.unique hsq_d1
      have hnormQ : ‖Q p₀‖ = ‖u‖ := by
        rw [hQ0, norm_smul, Real.norm_of_nonneg hr.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
      rw [hnormQ, hQ0, real_inner_smul_left] at huniq
      nlinarith [hr]
    -- Hence `fderiv ℝ Q p₀` is surjective (and injective)!
    have hQ_inj : Function.Injective (fderiv ℝ Q p₀) := by
      intro a b hab
      have hsub : fderiv ℝ Q p₀ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hdecomp : fderiv ℝ Q p₀ (a - b) = (a.1 - b.1) • fderiv ℝ Q p₀ (1, 0) +
          (a.2 - b.2) • fderiv ℝ Q p₀ (0, 1) := by
        have hvec : a - b = (a.1 - b.1) • ((1 : ℝ), (0 : ℝ)) + (a.2 - b.2) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        conv_lhs => rw [hvec]
        rw [map_add, map_smul, map_smul]
      have hperp : inner ℝ (rotAngle2D θ' torusBaseE0) (WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [rotAngle2D, torusBaseE0]; ring
      have h1 : a.1 - b.1 = 0 := by
        have h := congrArg (inner ℝ (rotAngle2D θ' torusBaseE0)) (hdecomp.symm.trans hsub)
        rw [inner_add_right, inner_smul_right, inner_smul_right, hdot_r, hQt_eq, inner_smul_right,
          hperp, mul_zero, mul_zero, add_zero, mul_one, inner_zero_right] at h
        exact h
      have h2 : a.2 - b.2 = 0 := by
        rw [h1, zero_smul, zero_add, hQt_eq, smul_smul] at hdecomp
        have hzero := hdecomp.symm.trans hsub
        have hv_ne : (WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] : Euc 2) ≠ 0 := by
          intro hz
          have hsq : ‖(WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
          rw [hz, norm_zero] at hsq; norm_num at hsq
        have hsc : (a.2 - b.2) * (‖u‖ * deriv (swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2))) θ) = 0 :=
          (smul_eq_zero.mp hzero).resolve_right hv_ne
        have hpos_d : 0 < ‖u‖ * deriv (swarmStepAngleC (swarmRadRamp (‖u‖ ^ 2))) θ :=
          mul_pos hr (lt_of_lt_of_le (by norm_num)
            (deriv_swarmStepAngleC_ge (swarmRadRamp_bounds _).1 (swarmRadRamp_bounds _).2 θ))
        exact (mul_eq_zero.mp hsc).resolve_right hpos_d.ne'
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    have hQ_surj : Function.Surjective (fderiv ℝ Q p₀) := by
      have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (Euc 2) := by simp
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hQ_inj
    have hcomp : fderiv ℝ Q p₀ = (fderiv ℝ swarmStepDisk2D u).comp (fderiv ℝ P p₀) := by
      rw [← hPp₀]
      exact fderiv_comp p₀ (contDiff_swarmStepDisk2D.differentiable (by simp) _)
        (hP_cd.differentiable (by simp) _)
    have hsurj : Function.Surjective (fderiv ℝ swarmStepDisk2D u) := by
      intro y
      obtain ⟨v, hv⟩ := hQ_surj y
      exact ⟨fderiv ℝ P p₀ v, by rw [← ContinuousLinearMap.comp_apply, ← hcomp, hv]⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Smooth global disk diffeomorphism `swarmStepDiskDiffeo2D : SmoothEucDiffeo 2` (single step). -/
def swarmStepDiskDiffeo2D : SmoothEucDiffeo 2 := by
  let e := Equiv.ofBijective swarmStepDisk2D swarmStepDisk2D_bijective
  have hinv_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := e.symm y
    have hxy : swarmStepDisk2D x = y := e.apply_symm_apply y
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ swarmStepDisk2D x)
        (LinearMap.ker_eq_bot.mpr (swarmStepDisk2D_bijective_fderiv x).1)
        (LinearMap.range_eq_top.mpr (swarmStepDisk2D_bijective_fderiv x).2)
    have hstrict : HasStrictFDerivAt swarmStepDisk2D (L : Euc 2 →L[ℝ] Euc 2) x :=
      (contDiff_swarmStepDisk2D.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
    let ph := hstrict.toOpenPartialHomeomorph swarmStepDisk2D
    have hph_cd : ContDiffAt ℝ ∞ ph.symm y := by
      rw [← hxy]
      exact contDiff_swarmStepDisk2D.contDiffAt.to_localInverse hstrict.hasFDerivAt (by simp)
    have hev : (e.symm : Euc 2 → Euc 2) =ᶠ[𝓝 y] ph.symm := by
      have hy_tgt : y ∈ ph.target := by
        have hm := ph.map_source hstrict.mem_toOpenPartialHomeomorph_source
        change swarmStepDisk2D x ∈ ph.target at hm
        rwa [hxy] at hm
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with z hz
      apply e.injective
      change e (e.symm z) = ph (ph.symm z)
      rw [e.apply_symm_apply z, ph.right_inv hz]
    exact hph_cd.congr_of_eventuallyEq hev
  exact
    { toEquiv := e
      contDiff_toFun := contDiff_swarmStepDisk2D
      contDiff_invFun := hinv_cd }

/-- Iterate a `SmoothEucDiffeo n` `k` times. -/
def SmoothEucDiffeo.iterate {n : ℕ} (φ : SmoothEucDiffeo n) : ℕ → SmoothEucDiffeo n
  | 0 => SmoothEucDiffeo.refl n
  | k + 1 => (φ.iterate k).trans φ

lemma SmoothEucDiffeo.iterate_apply {n : ℕ} (φ : SmoothEucDiffeo n) (k : ℕ) (x : Euc n) :
    (φ.iterate k).toEquiv x = φ.toEquiv^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change φ.toEquiv ((φ.iterate k).toEquiv x) = φ.toEquiv^[k + 1] x
    rw [ih, Function.iterate_succ_apply']

/-- Radial-clamped smooth pinch centered at `torusBaseE0 = (1, 0)` with factor `1/64` on `‖u‖ ≥ √2/2`
and equal to `id` on `‖u‖ ≤ 1/2` and on `|angle - π| ≤ 1/2`. -/
def swarmPinchAtE0Disk2D (u : Euc 2) : Euc 2 :=
  -(circlePinchMap (1 - (63 / 64 : ℝ) * swarmRadRamp (‖u‖ ^ 2)) (-u))

lemma norm_swarmPinchAtE0Disk2D (u : Euc 2) : ‖swarmPinchAtE0Disk2D u‖ = ‖u‖ := by
  unfold swarmPinchAtE0Disk2D
  rw [norm_neg, norm_circlePinchMap, norm_neg]

private lemma circlePinchMap_one (u : Euc 2) : circlePinchMap 1 u = u := by
  unfold circlePinchMap
  split_ifs with h
  · have hpos : 0 < ‖u‖ := by
      by_contra hle; push Not at hle
      have hu0 : u = 0 := norm_le_zero_iff.mp hle
      subst hu0; simp at h
    have hdiv_le : |-(u 1 / ‖u‖)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    set s := Real.arcsin (-(u 1 / ‖u‖))
    have hs' : circlePinchAngle 1 s = s := by unfold circlePinchAngle; ring
    dsimp only; rw [hs']
    have hsin : Real.sin s = -(u 1 / ‖u‖) :=
      Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = ‖u‖ ^ 2 := by
      have hh := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at hh
      simpa [Real.norm_eq_abs, sq_abs] using hh.symm
    have hcos_eq : Real.cos s = -(u 0 / ‖u‖) := by
      have hc2 : (Real.cos s) ^ 2 = (-(u 0 / ‖u‖)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s; rw [hsin] at hcs
        have hne : ‖u‖ ≠ 0 := hpos.ne'
        field_simp [hne] at hcs ⊢; nlinarith
      have hnn2 : 0 ≤ -(u 0 / ‖u‖) := by
        have : u 0 / ‖u‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.1.le hpos.le
        linarith
      nlinarith
    ext i; fin_cases i
    · simp [hcos_eq]; field_simp [hpos.ne']
    · simp [hsin]; field_simp [hpos.ne']
  · rfl

lemma swarmPinchAtE0Disk2D_eq_id_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    swarmPinchAtE0Disk2D u = u := by
  unfold swarmPinchAtE0Disk2D
  have hsq : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
  rw [swarmRadRamp_zero_of_le hsq, mul_zero, sub_zero, circlePinchMap_one, neg_neg]

lemma swarmPinchAtE0Disk2D_eq_id_of_nonpos {u : Euc 2} (hu : u 0 ≤ 0) :
    swarmPinchAtE0Disk2D u = u := by
  unfold swarmPinchAtE0Disk2D
  rw [circlePinchMap_eq_id_of_nonneg (show 0 ≤ (-u) 0 by change 0 ≤ -(u 0); linarith), neg_neg]

lemma swarmPinchAtE0Disk2D_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let lam := 1 - (63 / 64 : ℝ) * swarmRadRamp (r ^ 2)
    swarmPinchAtE0Disk2D (r • rotAngle2D θ torusBaseE0) =
      r • (-(circlePinchMap lam (rotAngle2D θ torusAntiE0))) := by
  intro lam
  have hu1 : ‖rotAngle2D θ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hnorm : ‖r • rotAngle2D θ torusBaseE0‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hu1, mul_one]
  have hneg : -(r • rotAngle2D θ torusBaseE0) = r • rotAngle2D θ torusAntiE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  unfold swarmPinchAtE0Disk2D
  rw [hnorm, hneg]
  have hsmul : ∀ (a : ℝ) (v : Euc 2), circlePinchMap a (r • v) = r • circlePinchMap a v := by
    intro a v
    unfold circlePinchMap
    have hne : r ≠ 0 := hr.ne'
    have hcond : ((r • v) 0 < 0 ∧ |(r • v) 1| < 7 / 8 * ‖r • v‖) ↔
        (v 0 < 0 ∧ |v 1| < 7 / 8 * ‖v‖) := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, norm_smul, Real.norm_of_nonneg hr.le]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨mul_neg_of_pos_of_neg hr h1, by nlinarith⟩
    by_cases hc2 : v 0 < 0 ∧ |v 1| < 7 / 8 * ‖v‖
    · have hc1 : (r • v) 0 < 0 ∧ |(r • v) 1| < 7 / 8 * ‖r • v‖ := hcond.mpr hc2
      rw [ite_eq_left hc1, ite_eq_left hc2]
      dsimp only
      have hdiv : (r • v) 1 / ‖r • v‖ = v 1 / ‖v‖ := by
        rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le, mul_div_mul_left _ _ hne]
      rw [hdiv, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    · have hc1 : ¬((r • v) 0 < 0 ∧ |(r • v) 1| < 7 / 8 * ‖r • v‖) := fun h => hc2 (hcond.mp h)
      rw [ite_eq_right hc1, ite_eq_right hc2]
  rw [hsmul, smul_neg]

lemma swarmPinchAtE0Disk2D_rotBase_small {t : ℝ} (ht : |t| ≤ 1 / 4) :
    swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) =
      rotAngle2D ((1 / 64 : ℝ) * t) torusBaseE0 := by
  have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
  dsimp only at h
  rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
  rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num, circlePinchMap_rotAntiE0 _ ht]
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]

lemma contDiff_swarmPinchAtE0Disk2D : ContDiff ℝ ∞ swarmPinchAtE0Disk2D := by
  rw [contDiff_iff_contDiffAt]; intro u
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmPinchAtE0Disk2D =ᶠ[𝓝 u] id :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun w hw => swarmPinchAtE0Disk2D_eq_id_of_norm_le (mem_ball_zero_iff.mp hw).le
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · push Not at hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hneg_ne : -u ≠ 0 := neg_ne_zero.mpr hne
    have hlam : ContDiffAt ℝ ∞ (fun w : Euc 2 => 1 - (63 / 64 : ℝ) * swarmRadRamp (‖w‖ ^ 2)) u :=
      contDiffAt_const.sub (contDiffAt_const.mul
        (contDiff_swarmRadRamp.contDiffAt.comp u (contDiff_norm_sq ℝ).contDiffAt))
    have hnhds : {p : ℝ × Euc 2 | (0 : ℝ) < ‖p.2‖} ∈
        𝓝 (1 - (63 / 64 : ℝ) * swarmRadRamp (‖u‖ ^ 2), -u) :=
      (isOpen_lt continuous_const continuous_snd.norm).mem_nhds (norm_pos_iff.mpr hneg_ne)
    have hcd_cp : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => circlePinchMap p.1 p.2)
        (1 - (63 / 64 : ℝ) * swarmRadRamp (‖u‖ ^ 2), -u) :=
      contDiffOn_circlePinchMap.contDiffAt hnhds
    have hcd := hcd_cp.comp u (hlam.prodMk contDiffAt_id.neg)
    exact hcd.neg

lemma swarmPinchAtE0Disk2D_bijective : Function.Bijective swarmPinchAtE0Disk2D := by
  constructor
  · intro u v hEq
    have hnorm : ‖u‖ = ‖v‖ := by
      rw [← norm_swarmPinchAtE0Disk2D u, ← norm_swarmPinchAtE0Disk2D v, hEq]
    by_cases hu : u = 0
    · subst hu; rw [norm_zero] at hnorm; exact (norm_eq_zero.mp hnorm.symm).symm
    · have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [← hnorm]; exact norm_ne_zero_iff.mpr hu)
      have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let lam : ℝ := 1 - (63 / 64 : ℝ) * swarmRadRamp (‖u‖ ^ 2)
      have hlam0 : 0 < lam := by dsimp only [lam]; linarith [(swarmRadRamp_bounds (‖u‖ ^ 2)).2]
      have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith [(swarmRadRamp_bounds (‖u‖ ^ 2)).1]
      unfold swarmPinchAtE0Disk2D at hEq
      rw [← hnorm] at hEq
      have hEq' : circlePinchMap lam (-u) = circlePinchMap lam (-v) := neg_inj.mp hEq
      have hnu : ‖‖u‖⁻¹ • (-u)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_neg, inv_mul_cancel₀ hr.ne']
      have hnv : ‖‖u‖⁻¹ • (-v)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_neg, ← hnorm, inv_mul_cancel₀ hr.ne']
      have hsmul : ∀ (w : Euc 2), circlePinchMap lam (‖u‖⁻¹ • w) = ‖u‖⁻¹ • circlePinchMap lam w := by
        intro w; unfold circlePinchMap
        have hpos : 0 < ‖u‖⁻¹ := inv_pos.mpr hr
        have hcond : ((‖u‖⁻¹ • w) 0 < 0 ∧ |(‖u‖⁻¹ • w) 1| < 7 / 8 * ‖‖u‖⁻¹ • w‖) ↔
            (w 0 < 0 ∧ |w 1| < 7 / 8 * ‖w‖) := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos, norm_smul, Real.norm_of_nonneg hpos.le]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
        by_cases hc2 : w 0 < 0 ∧ |w 1| < 7 / 8 * ‖w‖
        · have hc1 : (‖u‖⁻¹ • w) 0 < 0 ∧ |(‖u‖⁻¹ • w) 1| < 7 / 8 * ‖‖u‖⁻¹ • w‖ := hcond.mpr hc2
          rw [ite_eq_left hc1, ite_eq_left hc2]
          dsimp only
          have hdiv : (‖u‖⁻¹ • w) 1 / ‖‖u‖⁻¹ • w‖ = w 1 / ‖w‖ := by
            rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hpos.le, mul_div_mul_left _ _ hpos.ne']
          rw [hdiv, norm_smul, Real.norm_of_nonneg hpos.le, smul_smul]
        · have hc1 : ¬((‖u‖⁻¹ • w) 0 < 0 ∧ |(‖u‖⁻¹ • w) 1| < 7 / 8 * ‖‖u‖⁻¹ • w‖) := fun h => hc2 (hcond.mp h)
          rw [ite_eq_right hc1, ite_eq_right hc2]
      have hEqU : circlePinchMap lam (‖u‖⁻¹ • (-u)) = circlePinchMap lam (‖u‖⁻¹ • (-v)) := by
        rw [hsmul, hsmul, hEq']
      have hUnit := circlePinchMap_injOn_sphere hlam0 hlam1 hnu hnv hEqU
      exact neg_inj.mp (smul_right_injective Euc2 (inv_ne_zero hr.ne') hUnit)
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy, swarmPinchAtE0Disk2D_eq_id_of_norm_le]⟩
    · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let lam : ℝ := 1 - (63 / 64 : ℝ) * swarmRadRamp (‖y‖ ^ 2)
      have hlam0 : 0 < lam := by dsimp only [lam]; linarith [(swarmRadRamp_bounds (‖y‖ ^ 2)).2]
      have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith [(swarmRadRamp_bounds (‖y‖ ^ 2)).1]
      -- Find `w ∈ S¹` with `circlePinchMap lam w = ‖y‖⁻¹ • (-y)`.
      let z : Euc 2 := ‖y‖⁻¹ • (-y)
      have hz : ‖z‖ = 1 := by
        dsimp only [z]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), norm_neg, inv_mul_cancel₀ hr.ne']
      by_cases hact : z 0 < 0 ∧ |z 1| < 3 / 4
      · let t_tgt : ℝ := Real.arcsin (-z 1)
        have hsin1 : (3 / 4 : ℝ) < Real.sin 1 := by
          have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1); linarith
        have ht_abs : |t_tgt| < 1 := by
          have hz1 : |-z 1| < 3 / 4 := by simpa [abs_neg] using hact.2
          have h1 : Real.arcsin (-z 1) < Real.arcsin (Real.sin 1) :=
            Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hz1).1]) (by linarith [(abs_lt.mp hz1).2])
              (Real.sin_le_one 1)
          have h2 : Real.arcsin (Real.sin (-1)) < Real.arcsin (-z 1) :=
            Real.arcsin_lt_arcsin (Real.neg_one_le_sin (-1))
              (by rw [Real.sin_neg]; linarith [(abs_lt.mp hz1).1])
              (by linarith [(abs_lt.mp hz1).2])
          have hpi := Real.two_le_pi
          rw [Real.arcsin_sin (by linarith) (by linarith)] at h1 h2
          exact abs_lt.mpr ⟨h2, h1⟩
        have hlo : circlePinchAngle lam (-1) ≤ t_tgt := by
          rw [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |(-1 : ℝ)|)]
          linarith [(abs_lt.mp ht_abs).1]
        have hhi : t_tgt ≤ circlePinchAngle lam 1 := by
          rw [circlePinchAngle_eq_self (by norm_num : (3 / 4 : ℝ) ≤ |(1 : ℝ)|)]
          linarith [(abs_lt.mp ht_abs).2]
        obtain ⟨s, hsIcc, hsEq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          ((contDiff_circlePinchAngle.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn)
          ⟨hlo, hhi⟩
        change circlePinchAngle lam s = t_tgt at hsEq
        have hs_abs : |s| ≤ 1 := abs_le.mpr hsIcc
        have hpi : (2 : ℝ) < Real.pi := by
          have hcos1 : (1 / 2 : ℝ) ≤ Real.cos 1 := by
            have := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ)); linarith
          have hpi2 := Real.two_le_pi
          by_contra hle; push Not at hle
          have hmono : Real.cos 1 ≤ Real.cos (Real.pi / 2) :=
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith)
          rw [Real.cos_pi_div_two] at hmono; linarith
        have hs_sin_lt : |Real.sin s| < 7 / 8 := by
          by_cases h78 : |s| < 7 / 8
          · exact Real.abs_sin_le_abs.trans_lt h78
          · push Not at h78
            have hs_ge : (3 / 4 : ℝ) ≤ |s| := by linarith
            rw [circlePinchAngle_eq_self hs_ge] at hsEq
            have hz1_b := abs_lt.mp hact.2
            rw [hsEq, Real.sin_arcsin (by linarith [hz1_b.2]) (by linarith [hz1_b.1]),
              abs_neg]
            linarith [hact.2]
        let x : Euc 2 := ‖y‖ • rotAngle2D s torusBaseE0
        have hx_norm : ‖x‖ = ‖y‖ := by
          dsimp only [x]; rw [norm_smul, Real.norm_of_nonneg hr.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        refine ⟨x, ?_⟩
        rw [swarmPinchAtE0Disk2D_polar hr s]
        have hs1_b := abs_le.mp hs_abs
        have hcos_pos : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hs1_b.1], by linarith [hs1_b.2]⟩
        have hcond : (rotAngle2D s torusAntiE0) 0 < 0 ∧
            |(rotAngle2D s torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D s torusAntiE0‖ := by
          rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
          exact ⟨by linarith, hs_sin_lt⟩
        have hcp : circlePinchMap lam (rotAngle2D s torusAntiE0) = z := by
          unfold circlePinchMap
          rw [ite_eq_left hcond]
          dsimp only
          rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
          have h1 : (WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2) 1 = -Real.sin s := by simp
          rw [h1, neg_neg, Real.arcsin_sin (by linarith [hs1_b.1]) (by linarith [hs1_b.2]), hsEq]
          have hz1_b := abs_lt.mp hact.2
          have hsin_t : Real.sin t_tgt = -z 1 :=
            Real.sin_arcsin (by linarith [hz1_b.2]) (by linarith [hz1_b.1])
          have hcos_t : Real.cos t_tgt = -z 0 := by
            have hc_nn : 0 ≤ Real.cos t_tgt := Real.cos_nonneg_of_mem_Icc
              ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
            have hsqz : z 0 ^ 2 + z 1 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq z; rw [Fin.sum_univ_two, hz] at h
              simpa [Real.norm_eq_abs, sq_abs] using h.symm
            have hcs := Real.cos_sq_add_sin_sq t_tgt
            rw [hsin_t] at hcs
            nlinarith [hact.1]
          ext i; fin_cases i
          · simp [hcos_t]
          · simp [hsin_t]
        rw [hcp]
        dsimp only [z]
        simp [smul_neg, smul_smul, hr.ne']
      · refine ⟨y, ?_⟩
        unfold swarmPinchAtE0Disk2D
        have hfix : circlePinchMap lam (-y) = -y := by
          by_cases h0 : 0 ≤ (-y) 0
          · exact circlePinchMap_eq_id_of_nonneg h0
          · push Not at h0
            have hz0 : z 0 < 0 := by
              change ‖y‖⁻¹ * (-y) 0 < 0; exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) h0
            have hz1 : 3 / 4 ≤ |z 1| := by
              by_contra hlt; push Not at hlt; exact hact ⟨hz0, hlt⟩
            have hy1 : (3 / 4 : ℝ) * ‖-y‖ ≤ |(-y) 1| := by
              rw [norm_neg]
              have hz1' : |z 1| = ‖y‖⁻¹ * |(-y) 1| := by
                change |‖y‖⁻¹ * (-y) 1| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
              rw [hz1'] at hz1
              have := mul_le_mul_of_nonneg_left hz1 hr.le
              rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
              linarith
            exact circlePinchMap_eq_id_of_abs_ge (by rw [norm_neg]; exact hr) hy1
        rw [hfix, neg_neg]

lemma swarmPinchAtE0Disk2D_bijective_fderiv (u : Euc 2) :
    Function.Bijective (fderiv ℝ swarmPinchAtE0Disk2D u) := by
  by_cases hu : ‖u‖ < 1 / 2
  · have hev : swarmPinchAtE0Disk2D =ᶠ[𝓝 u] id :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
        fun w hw => swarmPinchAtE0Disk2D_eq_id_of_norm_le (mem_ball_zero_iff.mp hw).le
    rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id
  · push Not at hu
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hr : 0 < ‖u‖ := norm_pos_iff.mpr hne
    by_cases hact : 0 < u 0 ∧ |u 1| < (4 / 5 : ℝ) * ‖u‖
    · -- In the active sector around `+e₀`, polar parameterization gives exact radial/angular derivatives.
      have hdiv_lt : |u 1 / ‖u‖| < 1 := by
        rw [abs_div, abs_of_pos hr, div_lt_one hr]; linarith [hact.2]
      let θ : ℝ := Real.arcsin (u 1 / ‖u‖)
      have hsin_θ : Real.sin θ = u 1 / ‖u‖ :=
        Real.sin_arcsin (abs_lt.mp hdiv_lt).1.le (abs_lt.mp hdiv_lt).2.le
      have hcos_θ : Real.cos θ = u 0 / ‖u‖ := by
        have hc_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
          ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
          have hh := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at hh
          simpa [Real.norm_eq_abs, sq_abs] using hh.symm
        have hcs := Real.cos_sq_add_sin_sq θ
        rw [hsin_θ] at hcs
        have hc2 : Real.cos θ ^ 2 = (u 0 / ‖u‖) ^ 2 := by
          field_simp [hr.ne'] at hcs ⊢; nlinarith
        have hnn : 0 ≤ u 0 / ‖u‖ := div_nonneg hact.1.le hr.le
        nlinarith
      have hθ_repr : ‖u‖ • rotAngle2D θ torusBaseE0 = u := by
        rw [rotAngle2D_torusBaseE0]
        ext i; fin_cases i
        · simp [hcos_θ]; field_simp [hr.ne']
        · simp [hsin_θ]; field_simp [hr.ne']
      let P : ℝ × ℝ → Euc 2 := fun p => p.1 • rotAngle2D p.2 torusBaseE0
      have hP_cd : ContDiff ℝ ∞ P := by
        have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => rotAngle2D p.2 torusBaseE0) := by
          have heq : (fun p : ℝ × ℝ => rotAngle2D p.2 torusBaseE0) =
              fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos p.2, Real.sin p.2] := by
            funext p; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
          rw [heq]
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
          fin_cases i
          · exact Real.contDiff_cos.comp contDiff_snd
          · exact Real.contDiff_sin.comp contDiff_snd
        exact contDiff_fst.smul h1
      let p₀ : ℝ × ℝ := (‖u‖, θ)
      have hPp₀ : P p₀ = u := hθ_repr
      let Q : ℝ × ℝ → Euc 2 := swarmPinchAtE0Disk2D ∘ P
      have hQ_hasFDeriv : DifferentiableAt ℝ Q p₀ :=
        (contDiff_swarmPinchAtE0Disk2D.differentiable (by simp) _).comp p₀
          (hP_cd.differentiable (by simp) _)
      let lam0 : ℝ := 1 - (63 / 64 : ℝ) * swarmRadRamp (‖u‖ ^ 2)
      have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; linarith [(swarmRadRamp_bounds (‖u‖ ^ 2)).2]
      have hlam0_le : lam0 ≤ 1 := by dsimp only [lam0]; linarith [(swarmRadRamp_bounds (‖u‖ ^ 2)).1]
      let θ' : ℝ := circlePinchAngle lam0 θ
      have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have h1 := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hdiv_lt).1]) (abs_lt.mp hdiv_lt).2 le_rfl
        have h2 := Real.arcsin_lt_arcsin (le_refl (-1 : ℝ)) (abs_lt.mp hdiv_lt).1 (by linarith [(abs_lt.mp hdiv_lt).2])
        rw [Real.arcsin_one] at h1; rw [Real.arcsin_neg_one] at h2
        exact ⟨h2, h1⟩
      have hcos_pos : 0 < Real.cos θ := by rw [hcos_θ]; exact div_pos hact.1 hr
      have hsin_lt : |Real.sin θ| < 7 / 8 := by
        rw [hsin_θ, abs_div, abs_of_pos hr, div_lt_iff₀ hr]; linarith [hact.2]
      have hθ_ev : (fun t : ℝ => Q (‖u‖, t)) =ᶠ[𝓝 θ]
          fun t => ‖u‖ • rotAngle2D (circlePinchAngle lam0 t) torusBaseE0 := by
        have hopen : IsOpen {t : ℝ | 0 < Real.cos t ∧ |Real.sin t| < 7 / 8 ∧
            -(Real.pi / 2) < t ∧ t < Real.pi / 2} :=
          (isOpen_lt continuous_const Real.continuous_cos).inter
            ((isOpen_lt Real.continuous_sin.abs continuous_const).inter
              ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const)))
        filter_upwards [hopen.mem_nhds ⟨hcos_pos, hsin_lt, hθ_Ioo.1, hθ_Ioo.2⟩] with t ht
        change swarmPinchAtE0Disk2D (‖u‖ • rotAngle2D t torusBaseE0) = _
        rw [swarmPinchAtE0Disk2D_polar hr t]
        have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
            |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
          rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
          exact ⟨by linarith [ht.1], ht.2.1⟩
        have hcp : circlePinchMap lam0 (rotAngle2D t torusAntiE0) =
            rotAngle2D (circlePinchAngle lam0 t) torusAntiE0 := by
          unfold circlePinchMap
          rw [ite_eq_left hcond]
          dsimp only
          rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
          have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
          rw [h1, neg_neg, Real.arcsin_sin ht.2.2.1.le ht.2.2.2.le, rotAngle2D_torusAntiE0]
        change ‖u‖ • -(circlePinchMap lam0 (rotAngle2D t torusAntiE0)) = _
        rw [hcp]
        congr 1; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
      have hQ0 : Q p₀ = ‖u‖ • rotAngle2D θ' torusBaseE0 := hθ_ev.self_of_nhds
      have hrad_dir : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖) 1 ‖u‖ := by
        have hev : (fun s : ℝ => ‖Q (s, θ)‖) =ᶠ[𝓝 ‖u‖] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hr] with s hs
          simp only [id_eq] at hs
          change ‖swarmPinchAtE0Disk2D (s • rotAngle2D θ torusBaseE0)‖ = s
          rw [norm_swarmPinchAtE0Disk2D, norm_smul, Real.norm_of_nonneg hs.le,
            norm_rotAngle2D, norm_torusBaseE0, mul_one]
        exact (hasDerivAt_id ‖u‖).congr_of_eventuallyEq hev
      have hθ_curve : HasDerivAt (fun t : ℝ => Q (‖u‖, t))
          ((‖u‖ * (1 + (1 - lam0) * circlePinchDeltaDeriv θ)) •
            WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) θ := by
        have hderiv_ang : HasDerivAt (circlePinchAngle lam0)
            (1 + (1 - lam0) * circlePinchDeltaDeriv θ) θ :=
          hasDerivAt_circlePinchAngle lam0 θ
        have hrot : HasDerivAt (fun t : ℝ => rotAngle2D (circlePinchAngle lam0 t) torusBaseE0)
            ((1 + (1 - lam0) * circlePinchDeltaDeriv θ) • WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) θ := by
          have hcomp : ∀ t, rotAngle2D (circlePinchAngle lam0 t) torusBaseE0 =
              (EuclideanSpace.equiv (Fin 2) ℝ).symm
                ![Real.cos (circlePinchAngle lam0 t), Real.sin (circlePinchAngle lam0 t)] := fun t => by
            ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
          simp_rw [hcomp]
          have hpi : HasDerivAt
              (fun t : ℝ => (![Real.cos (circlePinchAngle lam0 t), Real.sin (circlePinchAngle lam0 t)] : Fin 2 → ℝ))
              (![-Real.sin θ' * (1 + (1 - lam0) * circlePinchDeltaDeriv θ),
                 Real.cos θ' * (1 + (1 - lam0) * circlePinchDeltaDeriv θ)]) θ := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · exact (Real.hasDerivAt_cos θ').comp θ hderiv_ang
            · exact (Real.hasDerivAt_sin θ').comp θ hderiv_ang
          have hlin := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hpi)
          refine hlin.congr_deriv ?_
          ext i; fin_cases i <;> simp [mul_comm]
        have hsm := hrot.const_smul ‖u‖
        rw [smul_smul] at hsm
        exact hsm.congr_of_eventuallyEq hθ_ev
      have hQ_r : HasDerivAt (fun s : ℝ => Q (s, θ)) (fderiv ℝ Q p₀ (1, 0)) ‖u‖ := by
        have h1 : HasDerivAt (fun s : ℝ => (s, θ)) (1, 0) ‖u‖ := (hasDerivAt_id ‖u‖).prodMk (hasDerivAt_const _ _)
        exact hQ_hasFDeriv.hasFDerivAt.comp_hasDerivAt ‖u‖ h1
      have hQ_t : HasDerivAt (fun t : ℝ => Q (‖u‖, t)) (fderiv ℝ Q p₀ (0, 1)) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (‖u‖, t)) (0, 1) θ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id θ)
        exact hQ_hasFDeriv.hasFDerivAt.comp_hasDerivAt θ h1
      have hQt_eq : fderiv ℝ Q p₀ (0, 1) =
          (‖u‖ * (1 + (1 - lam0) * circlePinchDeltaDeriv θ)) •
            WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] :=
        hQ_t.unique hθ_curve
      have hdot_r : inner ℝ (rotAngle2D θ' torusBaseE0) (fderiv ℝ Q p₀ (1, 0)) = 1 := by
        have hsq_d1 : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) (2 * ‖Q p₀‖) ‖u‖ := by
          have hm := hrad_dir.mul hrad_dir
          have heq : (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) = fun s => ‖Q (s, θ)‖ * ‖Q (s, θ)‖ := funext fun s => sq _
          rw [heq]
          refine hm.congr_deriv ?_
          change 1 * ‖Q p₀‖ + ‖Q p₀‖ * 1 = 2 * ‖Q p₀‖; ring
        have hsq_d2 : HasDerivAt (fun s : ℝ => ‖Q (s, θ)‖ ^ 2)
            (2 * inner ℝ (Q p₀) (fderiv ℝ Q p₀ (1, 0))) ‖u‖ := by
          have hinner := hQ_r.inner ℝ hQ_r
          have heq : (fun s : ℝ => ‖Q (s, θ)‖ ^ 2) = fun s => inner ℝ (Q (s, θ)) (Q (s, θ)) :=
            funext fun s => (real_inner_self_eq_norm_sq (Q (s, θ))).symm
          rw [heq]; convert hinner using 1
          rw [real_inner_comm (fderiv ℝ Q p₀ (1, 0)) (Q p₀)]; ring
        have huniq := hsq_d2.unique hsq_d1
        have hnormQ : ‖Q p₀‖ = ‖u‖ := by
          rw [hQ0, norm_smul, Real.norm_of_nonneg hr.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
        rw [hnormQ, hQ0, real_inner_smul_left] at huniq
        nlinarith [hr]
      have hQ_inj : Function.Injective (fderiv ℝ Q p₀) := by
        intro a b hab
        have hsub : fderiv ℝ Q p₀ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hdecomp : fderiv ℝ Q p₀ (a - b) = (a.1 - b.1) • fderiv ℝ Q p₀ (1, 0) +
            (a.2 - b.2) • fderiv ℝ Q p₀ (0, 1) := by
          have hvec : a - b = (a.1 - b.1) • ((1 : ℝ), (0 : ℝ)) + (a.2 - b.2) • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          conv_lhs => rw [hvec]; rw [map_add, map_smul, map_smul]
        have hperp : inner ℝ (rotAngle2D θ' torusBaseE0) (WithLp.toLp 2 ![-Real.sin θ', Real.cos θ']) = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [rotAngle2D, torusBaseE0]; ring
        have h1 : a.1 - b.1 = 0 := by
          have h := congrArg (inner ℝ (rotAngle2D θ' torusBaseE0)) (hdecomp.symm.trans hsub)
          rw [inner_add_right, inner_smul_right, inner_smul_right, hdot_r, hQt_eq, inner_smul_right,
            hperp, mul_zero, mul_zero, add_zero, mul_one, inner_zero_right] at h
          exact h
        have h2 : a.2 - b.2 = 0 := by
          rw [h1, zero_smul, zero_add, hQt_eq, smul_smul] at hdecomp
          have hzero := hdecomp.symm.trans hsub
          have hv_ne : (WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] : Euc 2) ≠ 0 := by
            intro hz
            have hsq : ‖(WithLp.toLp 2 ![-Real.sin θ', Real.cos θ'] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
            rw [hz, norm_zero] at hsq; norm_num at hsq
          have hsc := (smul_eq_zero.mp hzero).resolve_right hv_ne
          have hpos_d : 0 < ‖u‖ * (1 + (1 - lam0) * circlePinchDeltaDeriv θ) :=
            mul_pos hr (lt_of_lt_of_le hlam0_pos (circlePinchAngle_deriv_ge hlam0_le θ))
          exact (mul_eq_zero.mp hsc).resolve_right hpos_d.ne'
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      have hQ_surj : Function.Surjective (fderiv ℝ Q p₀) := by
        have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (Euc 2) := by simp
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hQ_inj
      have hcomp : fderiv ℝ Q p₀ = (fderiv ℝ swarmPinchAtE0Disk2D u).comp (fderiv ℝ P p₀) := by
        rw [← hPp₀]
        exact fderiv_comp p₀ (contDiff_swarmPinchAtE0Disk2D.differentiable (by simp) _)
          (hP_cd.differentiable (by simp) _)
      have hsurj : Function.Surjective (fderiv ℝ swarmPinchAtE0Disk2D u) := fun y => by
        obtain ⟨v, hv⟩ := hQ_surj y
        exact ⟨fderiv ℝ P p₀ v, by rw [← ContinuousLinearMap.comp_apply, ← hcomp, hv]⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
    · -- Outside the active sector, `swarmPinchAtE0Disk2D = id` on an open neighborhood of `u`.
      have hcase : u 0 < 0 ∨ (3 / 4 : ℝ) * ‖u‖ < |u 1| := by
        by_cases hgt : (3 / 4 : ℝ) * ‖u‖ < |u 1|
        · exact Or.inr hgt
        · push Not at hgt; left
          have hle0 : u 0 ≤ 0 := by
            by_contra hpos; push Not at hpos; exact hact ⟨hpos, by linarith⟩
          have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
            have hh := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at hh
            simpa [Real.norm_eq_abs, sq_abs] using hh.symm
          have h1sq : u 1 ^ 2 ≤ (9 / 16 : ℝ) * ‖u‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
          nlinarith [sq_pos_of_pos hr]
      have hev : swarmPinchAtE0Disk2D =ᶠ[𝓝 u] id := by
        rcases hcase with h0neg | h1gt
        · filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds h0neg]
            with w hw
          exact swarmPinchAtE0Disk2D_eq_id_of_nonpos (le_of_lt hw)
        · have hopen : IsOpen {w : Euc 2 | 0 < ‖w‖ ∧ (3 / 4 : ℝ) * ‖w‖ < |w 1|} :=
            (isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt (continuous_const.mul continuous_norm)
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
          filter_upwards [hopen.mem_nhds ⟨hr, h1gt⟩] with w hw
          unfold swarmPinchAtE0Disk2D
          have hge : (3 / 4 : ℝ) * ‖-w‖ ≤ |(-w) 1| := by
            rw [norm_neg]; simpa [abs_neg] using hw.2.le
          rw [circlePinchMap_eq_id_of_abs_ge (by rw [norm_neg]; exact hw.1) hge, neg_neg]
          rfl
      rw [hev.fderiv_eq, fderiv_id]; exact Function.bijective_id

/-- Smooth global disk diffeomorphism `swarmPinchAtE0DiskDiffeo2D : SmoothEucDiffeo 2`. -/
def swarmPinchAtE0DiskDiffeo2D : SmoothEucDiffeo 2 := by
  let e := Equiv.ofBijective swarmPinchAtE0Disk2D swarmPinchAtE0Disk2D_bijective
  have hinv_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]; intro y
    let x := e.symm y
    have hxy : swarmPinchAtE0Disk2D x = y := e.apply_symm_apply y
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ swarmPinchAtE0Disk2D x)
        (LinearMap.ker_eq_bot.mpr (swarmPinchAtE0Disk2D_bijective_fderiv x).1)
        (LinearMap.range_eq_top.mpr (swarmPinchAtE0Disk2D_bijective_fderiv x).2)
    have hstrict : HasStrictFDerivAt swarmPinchAtE0Disk2D (L : Euc 2 →L[ℝ] Euc 2) x :=
      contDiff_swarmPinchAtE0Disk2D.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph swarmPinchAtE0Disk2D
    have hph_cd : ContDiffAt ℝ ∞ ph.symm y := by
      rw [← hxy]
      exact contDiff_swarmPinchAtE0Disk2D.contDiffAt.to_localInverse hstrict.hasFDerivAt (by simp)
    have hev : (e.symm : Euc 2 → Euc 2) =ᶠ[𝓝 y] ph.symm := by
      have hy_tgt : y ∈ ph.target := by
        have hm := ph.map_source hstrict.mem_toOpenPartialHomeomorph_source
        change swarmPinchAtE0Disk2D x ∈ ph.target at hm
        rwa [hxy] at hm
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with z hz
      apply e.injective
      change e (e.symm z) = ph (ph.symm z)
      rw [e.apply_symm_apply z, ph.right_inv hz]
    exact hph_cd.congr_of_eventuallyEq hev
  exact
    { toEquiv := e
      contDiff_toFun := contDiff_swarmPinchAtE0Disk2D
      contDiff_invFun := hinv_cd }

/-- **Main Puncture-Shift Global Disk Diffeomorphism `swarmPuncDiskDiffeo2D : SmoothEucDiffeo 2`**:
- Norm-preserving (`‖φ u‖ = ‖u‖` everywhere, so maps `S¹ → S¹`, `ClosedD2 → ClosedD2`, `OpenD2 → OpenD2`).
- Equals `id` on `‖u‖ ≤ 1/2` (preserves central cap intersections identically!).
- Equals `id` on `rotAngle2D t torusAntiE0` for `|t| ≤ 3/16` (preserves ALL of `basisA` and `basisB`!).
- Maps `torusBaseE0` to `rotAngle2D swarmParBeta torusBaseE0` (which maps to `+e₀` under `swarmPsiShift ∘ a4CliffordTwist`!)
  and compresses `{‖θ - e₀‖ ≤ 1/4}` into `{rotAngle2D (swarmParBeta + s) torusBaseE0 | |s| < 1/64}`! -/
def swarmPuncDiskDiffeo2D : SmoothEucDiffeo 2 :=
  swarmPinchAtE0DiskDiffeo2D.trans (swarmStepDiskDiffeo2D.iterate swarmStepCount)

lemma norm_swarmPuncDiskDiffeo2D (u : Euc 2) : ‖swarmPuncDiskDiffeo2D.toEquiv u‖ = ‖u‖ := by
  change ‖(swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D u)‖ = ‖u‖
  rw [SmoothEucDiffeo.iterate_apply]
  have hiter : ∀ (k : ℕ) (w : Euc 2), ‖swarmStepDiskDiffeo2D.toEquiv^[k] w‖ = ‖w‖ := by
    intro k; induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w; rw [Function.iterate_succ_apply']
      exact (norm_swarmStepDisk2D _).trans (ih w)
  exact (hiter swarmStepCount _).trans (norm_swarmPinchAtE0Disk2D u)

lemma swarmPuncDiskDiffeo2D_eq_id_of_norm_le {u : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    swarmPuncDiskDiffeo2D.toEquiv u = u := by
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D u) = u
  rw [swarmPinchAtE0Disk2D_eq_id_of_norm_le hu, SmoothEucDiffeo.iterate_apply]
  have hiter : ∀ (k : ℕ), swarmStepDiskDiffeo2D.toEquiv^[k] u = u := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact swarmStepDisk2D_eq_id_of_norm_le hu
  exact hiter swarmStepCount

lemma swarmPuncDiskDiffeo2D_eq_id_near_anti {t : ℝ} (ht : |t| ≤ 3 / 16) :
    swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusAntiE0) = rotAngle2D t torusAntiE0 := by
  have hpi := Real.two_le_pi
  have hcos_pos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hpinch : swarmPinchAtE0Disk2D (rotAngle2D t torusAntiE0) = rotAngle2D t torusAntiE0 :=
    swarmPinchAtE0Disk2D_eq_id_of_nonpos (by rw [rotAngle2D_torusAntiE0]; simp; linarith)
  have hstep1 : swarmStepDisk2D (rotAngle2D t torusAntiE0) = rotAngle2D t torusAntiE0 := by
    have heq : rotAngle2D t torusAntiE0 = rotAngle2D (Real.pi + t) torusBaseE0 := by
      rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
    rw [heq, swarmStepDisk2D_on_sphere]
    congr 1; unfold swarmStepAngleC
    have hc : Real.cos (Real.pi + t) ≤ -(975 / 1000 : ℝ) :=
      cos_le_neg_of_near_pi (by simpa [add_sub_cancel_left] using ht)
    rw [swarmStepBump_zero_of_le hc, mul_zero, add_zero]
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv (swarmPinchAtE0Disk2D (rotAngle2D t torusAntiE0)) = _
  rw [hpinch, SmoothEucDiffeo.iterate_apply]
  have hiter : ∀ k : ℕ, swarmStepDiskDiffeo2D.toEquiv^[k] (rotAngle2D t torusAntiE0) = rotAngle2D t torusAntiE0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hstep1
  exact hiter swarmStepCount

private lemma circlePinchAngle_bound_on_punc {t : ℝ} (ht : |t| ≤ 63 / 250) :
    |circlePinchAngle (1 / 64) t| < 1 / 64 := by
  have hmono : StrictMono (circlePinchAngle (1 / 64)) :=
    circlePinchAngle_strictMono (by norm_num) (by norm_num)
  have hodd : ∀ s : ℝ, circlePinchAngle (1 / 64) (-s) = -circlePinchAngle (1 / 64) s := fun s => by
    unfold circlePinchAngle; rw [circlePinchDelta_odd]; ring
  have hhi_val : circlePinchAngle (1 / 64) (63 / 250) < 1 / 64 := by
    have hdiff_le : circlePinchAngle (1 / 64) (63 / 250) - circlePinchAngle (1 / 64) (1 / 4) ≤
        1 * ((63 / 250 : ℝ) - 1 / 4) := by
      have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
        (f := fun s => -circlePinchAngle (1 / 64) s) (C := -1)
        (convex_Icc (1 / 4 : ℝ) (63 / 250))
        (contDiff_circlePinchAngle.comp (contDiff_const.prodMk contDiff_id)).neg.continuous.continuousOn
        (fun s _ => ((hasDerivAt_circlePinchAngle (1 / 64) s).neg).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Set.Icc (1 / 4 : ℝ) (63 / 250) := interior_subset hs
          have hd : HasDerivAt (fun x : ℝ => -circlePinchAngle (1 / 64) x)
              (-(1 + (1 - 1 / 64) * circlePinchDeltaDeriv s)) s :=
            (hasDerivAt_circlePinchAngle (1 / 64) s).neg
          rw [hd.deriv]
          have hbd : circlePinchDeltaDeriv s ≤ 0 := by
            unfold circlePinchDeltaDeriv
            have h1 : circlePinchBump s = 0 := circlePinchBump_zero_of_le (by linarith [hs'.2])
            have h2 : circlePinchBump (-s) = 0 := circlePinchBump_zero_of_le (by linarith [hs'.1])
            have hchi : circlePinchChi s ≤ 1 := Real.smoothTransition.le_one _
            rw [h1, h2]; linarith
          linarith)
        (1 / 4) ⟨le_rfl, by norm_num⟩ (63 / 250) ⟨by norm_num, le_rfl⟩ (by norm_num)
      linarith
    have hq : circlePinchAngle (1 / 64) (1 / 4) = 1 / 256 := by
      rw [circlePinchAngle_eq_mul (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 4)]; norm_num
    linarith
  rw [abs_lt]
  have ht_b := abs_le.mp ht
  constructor
  · have h1 := hmono.monotone ht_b.1
    rw [hodd] at h1; linarith
  · exact (hmono.monotone ht_b.2).trans_lt hhi_val

lemma swarmPuncDiskDiffeo2D_near_baseE0 {t : ℝ} (ht : |t| ≤ 63 / 250) :
    swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) =
      rotAngle2D (swarmParBeta + circlePinchAngle (1 / 64) t) torusBaseE0 ∧
    |circlePinchAngle (1 / 64) t| < 1 / 64 := by
  have hs0_bd : |circlePinchAngle (1 / 64) t| < 1 / 64 := circlePinchAngle_bound_on_punc ht
  have hpi := Real.two_le_pi
  have hpinch : swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0) =
      rotAngle2D (circlePinchAngle (1 / 64) t) torusBaseE0 := by
    have h := swarmPinchAtE0Disk2D_polar zero_lt_one t
    dsimp only at h
    rw [one_smul, one_smul, one_pow, swarmRadRamp_one_of_ge (by norm_num)] at h
    rw [h, show (1 : ℝ) - 63 / 64 * 1 = 1 / 64 by norm_num]
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
    have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by linarith)
    have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
        |(rotAngle2D t torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D t torusAntiE0‖ := by
      rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
      exact ⟨by linarith, hsin_lt⟩
    have hcp : circlePinchMap (1 / 64) (rotAngle2D t torusAntiE0) =
        rotAngle2D (circlePinchAngle (1 / 64) t) torusAntiE0 := by
      unfold circlePinchMap; rw [ite_eq_left hcond]; dsimp only
      rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
      have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
      rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]),
        rotAngle2D_torusAntiE0]
    rw [hcp]; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  set s₀ := circlePinchAngle (1 / 64) t
  have hiter : ∀ k : ℕ, k ≤ swarmStepCount →
      swarmStepDiskDiffeo2D.toEquiv^[k] (rotAngle2D s₀ torusBaseE0) =
        rotAngle2D (s₀ + (k : ℝ) * swarmStepT) torusBaseE0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      change swarmStepDisk2D (rotAngle2D (s₀ + (k : ℝ) * swarmStepT) torusBaseE0) = _
      rw [swarmStepDisk2D_on_sphere]
      have hkle : (k : ℝ) * swarmStepT ≤ swarmParBeta := by
        unfold swarmStepT
        have hNpos : (0 : ℝ) < (swarmStepCount : ℝ) := Nat.cast_pos.mpr swarmStepCount_pos
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        have hk' : (k : ℝ) ≤ (swarmStepCount : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
        nlinarith [swarmParBeta_pos]
      have hcos_ge : -(974 / 1000 : ℝ) ≤ Real.cos (s₀ + (k : ℝ) * swarmStepT) :=
        cos_ge_of_mem_arc
          (by linarith [(abs_lt.mp hs0_bd).1, mul_nonneg (Nat.cast_nonneg k) swarmStepT_pos.le])
          (by linarith [(abs_lt.mp hs0_bd).2, swarmParBeta_bounds.2])
      congr 1; unfold swarmStepAngleC
      rw [swarmStepBump_one_of_ge hcos_ge]; push_cast; ring
  have hfinal := hiter swarmStepCount le_rfl
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr swarmStepCount_pos).ne'
  rw [hNT] at hfinal
  refine ⟨?_, hs0_bd⟩
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv
    (swarmPinchAtE0Disk2D (rotAngle2D t torusBaseE0)) = _
  rw [hpinch, SmoothEucDiffeo.iterate_apply, hfinal]
  congr 1; ring

lemma swarmPuncDiskDiffeo2D_baseE0 :
    swarmPuncDiskDiffeo2D.toEquiv torusBaseE0 = rotAngle2D swarmParBeta torusBaseE0 := by
  have h := (swarmPuncDiskDiffeo2D_near_baseE0 (t := 0) (by norm_num)).1
  have h0 : circlePinchAngle (1 / 64) 0 = 0 := by
    rw [circlePinchAngle_eq_mul (by norm_num)]; ring
  rw [h0, add_zero, rotAngle2D_zero] at h
  exact h

end PunctureShiftDiffeo

/-! ## Section 2: Narrow Circle Pinch `swarmNarrowPinchMap` (Fixes Moved Puncture, Pinches `basisA`/`basisB`) -/

section NarrowPinch

/-- Narrow smooth circle pinch angle `s ↦ (1/2) * circlePinchAngle lam (2 * s)`:
- equals `lam * s` for `|s| ≤ 1/8` (exact on `basisA`/`basisB`),
- equals `s` for `|s| ≥ 3/8` (hence `= id` on the entire moved puncture `|s - φ_*| < 1/64`!),
- strictly increasing with derivative `≥ lam` everywhere for `lam ∈ (0, 1]`. -/
def swarmNarrowPinchAngle (lam s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * circlePinchAngle lam (2 * s)

lemma contDiff_swarmNarrowPinchAngle :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => swarmNarrowPinchAngle p.1 p.2) :=
  contDiff_const.mul (contDiff_circlePinchAngle.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))

lemma hasDerivAt_swarmNarrowPinchAngle (lam s : ℝ) :
    HasDerivAt (swarmNarrowPinchAngle lam) (1 + (1 - lam) * circlePinchDeltaDeriv (2 * s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_circlePinchAngle lam (2 * s)).comp s h1
  have h3 := h2.const_mul (1 / 2 : ℝ)
  refine h3.congr_deriv ?_; ring

lemma swarmNarrowPinchAngle_deriv_ge {lam : ℝ} (hlam : lam ≤ 1) (s : ℝ) :
    lam ≤ 1 + (1 - lam) * circlePinchDeltaDeriv (2 * s) :=
  circlePinchAngle_deriv_ge hlam (2 * s)

lemma swarmNarrowPinchAngle_strictMono {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    StrictMono (swarmNarrowPinchAngle lam) :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_swarmNarrowPinchAngle lam s).deriv]
    exact lt_of_lt_of_le hlam0 (swarmNarrowPinchAngle_deriv_ge hlam1 s)

lemma swarmNarrowPinchAngle_eq_mul {lam s : ℝ} (hs : |s| ≤ 1 / 8) :
    swarmNarrowPinchAngle lam s = lam * s := by
  unfold swarmNarrowPinchAngle
  have h2s : |2 * s| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [circlePinchAngle_eq_mul h2s]; ring

lemma swarmNarrowPinchAngle_eq_self {lam s : ℝ} (hs : 3 / 8 ≤ |s|) :
    swarmNarrowPinchAngle lam s = s := by
  unfold swarmNarrowPinchAngle
  have h2s : 3 / 4 ≤ |2 * s| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [circlePinchAngle_eq_self h2s]; ring

lemma swarmNarrowPinchAngle_one (s : ℝ) : swarmNarrowPinchAngle 1 s = s := by
  unfold swarmNarrowPinchAngle circlePinchAngle; ring

/-- Narrow smooth circle pinch map on `Euc 2 \ {0}`:
- `= id` whenever `u 0 ≥ 0` or `|u 1| ≥ (3/8) * ‖u‖` or `u = rotAngle2D s torusAntiE0` (`3/8 ≤ |s| < π/2`),
- `= rotAngle2D (lam * t) torusAntiE0` on `rotAngle2D t torusAntiE0` for `|t| ≤ 1/8`. -/
def swarmNarrowPinchMap (lam : ℝ) (u : Euc 2) : Euc 2 :=
  if u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ then
    let s := Real.arcsin (-(u 1 / ‖u‖))
    let s' := swarmNarrowPinchAngle lam s
    ‖u‖ • WithLp.toLp 2 ![-Real.cos s', -Real.sin s']
  else u

lemma norm_swarmNarrowPinchMap (lam : ℝ) (u : Euc 2) : ‖swarmNarrowPinchMap lam u‖ = ‖u‖ := by
  unfold swarmNarrowPinchMap
  split_ifs with h
  · dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
    have h1 : ‖(WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
        -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
          -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖)))),
          -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-(u 1 / ‖u‖))))] : Euc 2)]
    rw [h1, mul_one]
  · rfl

lemma swarmNarrowPinchMap_eq_id_of_nonneg {lam : ℝ} {u : Euc 2} (hu : 0 ≤ u 0) :
    swarmNarrowPinchMap lam u = u := by
  unfold swarmNarrowPinchMap
  exact ite_eq_right fun h => not_lt.mpr hu h.1

lemma swarmNarrowPinchMap_eq_id_of_abs_ge {lam : ℝ} {u : Euc 2} (hpos : 0 < ‖u‖)
    (hge : (3 / 8 : ℝ) * ‖u‖ ≤ |u 1|) :
    swarmNarrowPinchMap lam u = u := by
  unfold swarmNarrowPinchMap
  by_cases hcond : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖
  · rw [ite_eq_left hcond]
    set s := Real.arcsin (-(u 1 / ‖u‖))
    have hdiv_ge : (3 / 8 : ℝ) ≤ |-(u 1 / ‖u‖)| := by
      rw [abs_neg, abs_div, abs_of_pos hpos, le_div_iff₀ hpos]; exact hge
    have hdiv_le : |-(u 1 / ‖u‖)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    have hsin : Real.sin s = -(u 1 / ‖u‖) :=
      Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    have hs_ge : 3 / 8 ≤ |s| := by
      have h1 : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
      rw [hsin] at h1; linarith
    dsimp only; rw [swarmNarrowPinchAngle_eq_self hs_ge]
    have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      have hh := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at hh
      simpa [Real.norm_eq_abs, sq_abs] using hh.symm
    have hcos_eq : Real.cos s = -(u 0 / ‖u‖) := by
      have hc2 : Real.cos s ^ 2 = (-(u 0 / ‖u‖)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s; rw [hsin] at hcs
        field_simp [hpos.ne'] at hcs ⊢; nlinarith
      have hnn2 : 0 ≤ -(u 0 / ‖u‖) := by
        have : u 0 / ‖u‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcond.1.le hpos.le
        linarith
      nlinarith
    ext i; fin_cases i
    · simp [hcos_eq]; field_simp [hpos.ne']
    · simp [hsin]; field_simp [hpos.ne']
  · exact ite_eq_right hcond

lemma swarmNarrowPinchMap_one (u : Euc 2) : swarmNarrowPinchMap 1 u = u := by
  unfold swarmNarrowPinchMap
  split_ifs with h
  · have hpos : 0 < ‖u‖ := by
      by_contra hle; push Not at hle
      have hu0 : u = 0 := norm_le_zero_iff.mp hle
      subst hu0; simp at h
    have hdiv_le : |-(u 1 / ‖u‖)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    set s := Real.arcsin (-(u 1 / ‖u‖))
    dsimp only; rw [swarmNarrowPinchAngle_one]
    have hsin : Real.sin s = -(u 1 / ‖u‖) :=
      Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2
    have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      have hh := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at hh
      simpa [Real.norm_eq_abs, sq_abs] using hh.symm
    have hcos_eq : Real.cos s = -(u 0 / ‖u‖) := by
      have hc2 : Real.cos s ^ 2 = (-(u 0 / ‖u‖)) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s; rw [hsin] at hcs
        field_simp [hpos.ne'] at hcs ⊢; nlinarith
      have hnn2 : 0 ≤ -(u 0 / ‖u‖) := by
        have : u 0 / ‖u‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.1.le hpos.le
        linarith
      nlinarith
    ext i; fin_cases i
    · simp [hcos_eq]; field_simp [hpos.ne']
    · simp [hsin]; field_simp [hpos.ne']
  · rfl

lemma swarmNarrowPinchMap_rotAntiE0 (lam : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    swarmNarrowPinchMap lam (rotAngle2D t torusAntiE0) = rotAngle2D (lam * t) torusAntiE0 := by
  have hn : ‖rotAngle2D t torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hpi := Real.two_le_pi
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hsin_lt : |Real.sin t| < 7 / 8 := Real.abs_sin_le_abs.trans_lt (by linarith)
  have hcond : (rotAngle2D t torusAntiE0) 0 < 0 ∧
      |(rotAngle2D t torusAntiE0) 1| < (7 / 8 : ℝ) * ‖rotAngle2D t torusAntiE0‖ := by
    rw [hn, mul_one, rotAngle2D_torusAntiE0]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    exact ⟨by linarith, hsin_lt⟩
  unfold swarmNarrowPinchMap
  rw [ite_eq_left hcond]; dsimp only
  rw [hn, one_smul, div_one, rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
  have h1 : (WithLp.toLp 2 ![-Real.cos t, -Real.sin t] : Euc 2) 1 = -Real.sin t := by simp
  rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2]),
    swarmNarrowPinchAngle_eq_mul ht]

lemma swarmNarrowPinchMap_eq_id_of_rotAnti_ge (lam : ℝ) {s : ℝ}
    (hs_ge : 3 / 8 ≤ |s|) (hs_lt : |s| ≤ 1) :
    swarmNarrowPinchMap lam (rotAngle2D s torusAntiE0) = rotAngle2D s torusAntiE0 := by
  have hpi : (2 : ℝ) < Real.pi := by
    have hcos1 : (1 / 2 : ℝ) ≤ Real.cos 1 := by
      have := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ)); linarith
    have hpi2 := Real.two_le_pi
    by_contra hle; push Not at hle
    have hmono : Real.cos 1 ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ (by linarith)
    rw [Real.cos_pi_div_two] at hmono; linarith
  unfold swarmNarrowPinchMap
  split_ifs with hcond
  · dsimp only
    rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
    have h1 : (WithLp.toLp 2 ![-Real.cos s, -Real.sin s] : Euc 2) 1 = -Real.sin s := by simp
    rw [h1, neg_neg, Real.arcsin_sin (by linarith [(abs_le.mp hs_lt).1]) (by linarith [(abs_le.mp hs_lt).2]),
      swarmNarrowPinchAngle_eq_self hs_ge]
  · rfl

lemma swarmNarrowPinchMap_eq_id_on_punc_image (lam : ℝ) {t : ℝ} (ht : |t| ≤ 63 / 250) :
    swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0)) =
      swarmPuncDiskDiffeo2D.toEquiv (rotAngle2D t torusBaseE0) := by
  obtain ⟨heq, hbd⟩ := swarmPuncDiskDiffeo2D_near_baseE0 ht
  rw [heq]
  set s := swarmParZeroAngle + circlePinchAngle (1 / 64) t
  have hrot : rotAngle2D (swarmParBeta + circlePinchAngle (1 / 64) t) torusBaseE0 =
      rotAngle2D s torusAntiE0 := by
    have hsum : swarmParBeta + circlePinchAngle (1 / 64) t = Real.pi + s := by
      unfold swarmParBeta; dsimp only [s]; ring
    rw [hsum, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  rw [hrot]
  obtain ⟨hlo, hhi⟩ := swarmParZeroAngle_bounds
  have hs_abs_ge : 3 / 8 ≤ |s| := by
    rw [abs_of_neg (by dsimp only [s]; linarith [(abs_lt.mp hbd).2])]
    dsimp only [s]; linarith [(abs_lt.mp hbd).2]
  have hs_abs_le : |s| ≤ 1 := by
    rw [abs_of_neg (by dsimp only [s]; linarith [(abs_lt.mp hbd).2])]
    dsimp only [s]; linarith [(abs_lt.mp hbd).1]
  exact swarmNarrowPinchMap_eq_id_of_rotAnti_ge lam hs_abs_ge hs_abs_le

lemma contDiffOn_swarmNarrowPinchMap :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => swarmNarrowPinchMap p.1 p.2)
      {p : ℝ × Euc 2 | 0 < ‖p.2‖} := by
  intro ⟨lam₀, u₀⟩ hu₀
  have hpos : 0 < ‖u₀‖ := hu₀
  by_cases h1 : u₀ 0 < 0 ∧ |u₀ 1| < (4 / 5 : ℝ) * ‖u₀‖
  · let U : Set (ℝ × Euc 2) := {p | p.2 0 < 0 ∧ |p.2 1| < (7 / 8 : ℝ) * ‖p.2‖ ∧ 0 < ‖p.2‖}
    have hU_open : IsOpen U :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd) continuous_const).inter
      ((isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).abs)
        (continuous_const.mul continuous_snd.norm)).inter
       (isOpen_lt continuous_const continuous_snd.norm))
    have hmem : (lam₀, u₀) ∈ U := ⟨h1.1, by linarith [h1.2], hpos⟩
    have hcd_formula : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 =>
        ‖p.2‖ • WithLp.toLp 2
          ![-Real.cos (swarmNarrowPinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖)))),
            -Real.sin (swarmNarrowPinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖))))]) (lam₀, u₀) := by
      have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => ‖p.2‖) (lam₀, u₀) :=
        (contDiffAt_norm ℝ (norm_pos_iff.mp hpos)).comp (lam₀, u₀) contDiffAt_snd
      have hu1 : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) (lam₀, u₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (lam₀, u₀) contDiffAt_snd
      have harg : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => -(p.2 1 / ‖p.2‖)) (lam₀, u₀) :=
        (hu1.div hn hpos.ne').neg
      have hval_lt : |-(u₀ 1 / ‖u₀‖)| < 1 := by
        rw [abs_neg, abs_div, abs_of_pos hpos, div_lt_one hpos]; linarith [h1.2]
      have harcsin : ContDiffAt ℝ ∞ Real.arcsin (-(u₀ 1 / ‖u₀‖)) :=
        Real.contDiffAt_arcsin (by linarith [(abs_lt.mp hval_lt).1]) (by linarith [(abs_lt.mp hval_lt).2])
      have hs := harcsin.comp (lam₀, u₀) harg
      have hs' := contDiff_swarmNarrowPinchAngle.contDiffAt.comp (lam₀, u₀) (contDiffAt_fst.prodMk hs)
      have hpi : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => fun i : Fin 2 =>
          ![-Real.cos (swarmNarrowPinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖)))),
            -Real.sin (swarmNarrowPinchAngle p.1 (Real.arcsin (-(p.2 1 / ‖p.2‖))))] i) (lam₀, u₀) := by
        refine contDiffAt_pi.mpr fun i => ?_; fin_cases i
        · exact (Real.contDiff_cos.contDiffAt.comp _ hs').neg
        · exact (Real.contDiff_sin.contDiffAt.comp _ hs').neg
      exact hn.smul ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ hpi)
    refine (hcd_formula.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact Filter.eventually_of_mem (hU_open.mem_nhds hmem) fun p hp => ite_eq_left ⟨hp.1, hp.2.1⟩
  · have hcase : 0 < u₀ 0 ∨ (3 / 8 : ℝ) * ‖u₀‖ < |u₀ 1| := by
      by_cases hgt : (3 / 8 : ℝ) * ‖u₀‖ < |u₀ 1|
      · exact Or.inr hgt
      · push Not at hgt; left
        have hge0 : 0 ≤ u₀ 0 := by
          by_contra hlt; push Not at hlt; exact h1 ⟨hlt, by linarith⟩
        have hsq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = ‖u₀‖ ^ 2 := by
          have hh := EuclideanSpace.norm_sq_eq u₀; rw [Fin.sum_univ_two] at hh
          simpa [Real.norm_eq_abs, sq_abs] using hh.symm
        have h1sq : u₀ 1 ^ 2 ≤ (9 / 64 : ℝ) * ‖u₀‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u₀ 1)]
        nlinarith [sq_pos_of_pos hpos]
    rcases hcase with h0pos | h1gt
    · refine (contDiffAt_snd.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact Filter.eventually_of_mem
        ((isOpen_lt continuous_const
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).mem_nhds h0pos)
        fun p hp => swarmNarrowPinchMap_eq_id_of_nonneg (le_of_lt hp)
    · have hU_open : IsOpen {p : ℝ × Euc 2 | 0 < ‖p.2‖ ∧ (3 / 8 : ℝ) * ‖p.2‖ < |p.2 1|} :=
        (isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt (continuous_const.mul continuous_snd.norm)
            (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).abs))
      refine (contDiffAt_snd.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact Filter.eventually_of_mem (hU_open.mem_nhds ⟨hpos, h1gt⟩) fun p hp =>
        swarmNarrowPinchMap_eq_id_of_abs_ge hp.1 (le_of_lt hp.2)

private lemma swarmNarrowPinchAngle_lt_arcsin_three_eighths {lam s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    |swarmNarrowPinchAngle lam s| < Real.arcsin (3 / 8) ↔ |s| < Real.arcsin (3 / 8) := by
  have ha_ge : (3 / 8 : ℝ) ≤ Real.arcsin (3 / 8) := by
    have hsin : Real.sin (3 / 8 : ℝ) ≤ 3 / 8 := by
      have h1 : |Real.sin (3 / 8 : ℝ)| ≤ |(3 / 8 : ℝ)| := Real.abs_sin_le_abs
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)] at h1
      exact (le_abs_self _).trans h1
    have hmem : (3 / 8 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.two_le_pi; constructor <;> linarith
    have h2 := Real.arcsin_le_arcsin hsin
    rwa [Real.arcsin_sin hmem.1 hmem.2] at h2
  have hfix_pos : swarmNarrowPinchAngle lam (Real.arcsin (3 / 8)) = Real.arcsin (3 / 8) :=
    swarmNarrowPinchAngle_eq_self (by rwa [abs_of_nonneg (by linarith)])
  have hfix_neg : swarmNarrowPinchAngle lam (-Real.arcsin (3 / 8)) = -Real.arcsin (3 / 8) :=
    swarmNarrowPinchAngle_eq_self (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact ha_ge)
  have hsm := swarmNarrowPinchAngle_strictMono hlam0 hlam1
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [← hfix_neg] at hlo; rw [← hfix_pos] at hhi
    exact ⟨hsm.lt_iff_lt.mp hlo, hsm.lt_iff_lt.mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨by rw [← hfix_neg]; exact hsm hlo, by rw [← hfix_pos]; exact hsm hhi⟩

private lemma swarmNarrowPinchMap_mem_active_iff {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    ((swarmNarrowPinchMap lam u) 0 < 0 ∧ |(swarmNarrowPinchMap lam u) 1| < 3 / 8) ↔
    (u 0 < 0 ∧ |u 1| < 3 / 8) := by
  by_cases hcond : u 0 < 0 ∧ |u 1| < 3 / 8
  · refine ⟨fun _ => hcond, fun _ => ?_⟩
    have hcond' : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ := ⟨hcond.1, by rw [hu]; linarith⟩
    have hval : swarmNarrowPinchMap lam u =
        WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-u 1))),
          -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-u 1)))] := by
      unfold swarmNarrowPinchMap; rw [ite_eq_left hcond']; simp [hu]
    set s := Real.arcsin (-u 1)
    have hs_lt : |s| < Real.arcsin (3 / 8) := by
      rw [abs_lt]; refine ⟨?_, ?_⟩
      · rw [← Real.arcsin_neg]
        exact Real.arcsin_lt_arcsin (by norm_num) (by linarith [(abs_lt.mp hcond.2).2]) (by linarith [(abs_lt.mp hcond.2).1])
      · exact Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hcond.2).2]) (by linarith [(abs_lt.mp hcond.2).1]) (by norm_num)
    have hs'_lt := (swarmNarrowPinchAngle_lt_arcsin_three_eighths hlam0 hlam1).mpr hs_lt
    have ha_lt_pi2 : Real.arcsin (3 / 8) < Real.pi / 2 := by
      have h1 := Real.arcsin_lt_arcsin (by norm_num) (show (3 / 8 : ℝ) < 1 by norm_num) le_rfl
      rwa [Real.arcsin_one] at h1
    have hcos_pos : 0 < Real.cos (swarmNarrowPinchAngle lam s) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hs'_lt).1], by linarith [(abs_lt.mp hs'_lt).2]⟩
    have hsin_lt : |Real.sin (swarmNarrowPinchAngle lam s)| < 3 / 8 := by
      rw [abs_lt]
      have hI1 : swarmNarrowPinchAngle lam s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [(abs_lt.mp hs'_lt).1], by linarith [(abs_lt.mp hs'_lt).2]⟩
      have hI2 : Real.arcsin (3 / 8) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hI3 : -Real.arcsin (3 / 8) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hI2.2], by linarith [hI2.1]⟩
      have hlo := Real.strictMonoOn_sin hI3 hI1 (abs_lt.mp hs'_lt).1
      have hhi := Real.strictMonoOn_sin hI1 hI2 (abs_lt.mp hs'_lt).2
      rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)] at hlo
      rw [Real.sin_arcsin (by norm_num) (by norm_num)] at hhi
      exact ⟨hlo, hhi⟩
    rw [hval]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
    exact ⟨by linarith, hsin_lt⟩
  · have hfix : swarmNarrowPinchMap lam u = u := by
      by_cases h0 : 0 ≤ u 0
      · exact swarmNarrowPinchMap_eq_id_of_nonneg h0
      · push Not at h0
        have hge : (3 / 8 : ℝ) ≤ |u 1| := by
          by_contra hlt; push Not at hlt; exact hcond ⟨h0, hlt⟩
        exact swarmNarrowPinchMap_eq_id_of_abs_ge (by linarith) (by rw [hu, mul_one]; exact hge)
    rw [hfix]

lemma swarmNarrowPinchMap_injOn_sphere {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Set.InjOn (swarmNarrowPinchMap lam) {u : Euc 2 | ‖u‖ = 1} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  change ‖u₁‖ = 1 at hu₁; change ‖u₂‖ = 1 at hu₂
  by_cases h1 : u₁ 0 < 0 ∧ |u₁ 1| < 3 / 8
  · have h2 : u₂ 0 < 0 ∧ |u₂ 1| < 3 / 8 := by
      rw [← swarmNarrowPinchMap_mem_active_iff hlam0 hlam1 hu₂, ← hEq,
        swarmNarrowPinchMap_mem_active_iff hlam0 hlam1 hu₁]
      exact h1
    have hv1 : swarmNarrowPinchMap lam u₁ =
        WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-u₁ 1))),
          -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-u₁ 1)))] := by
      unfold swarmNarrowPinchMap; rw [ite_eq_left ⟨h1.1, by rw [hu₁]; linarith [h1.2]⟩]; simp [hu₁]
    have hv2 : swarmNarrowPinchMap lam u₂ =
        WithLp.toLp 2 ![-Real.cos (swarmNarrowPinchAngle lam (Real.arcsin (-u₂ 1))),
          -Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-u₂ 1)))] := by
      unfold swarmNarrowPinchMap; rw [ite_eq_left ⟨h2.1, by rw [hu₂]; linarith [h2.2]⟩]; simp [hu₂]
    have hsin_eq : Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-u₁ 1))) =
        Real.sin (swarmNarrowPinchAngle lam (Real.arcsin (-u₂ 1))) := by
      have hc := congrArg (fun w : Euc 2 => w 1) (hv1.symm.trans (hEq.trans hv2))
      simpa using hc
    have hmemIcc : ∀ u : Euc 2, |u 1| < 3 / 8 →
        swarmNarrowPinchAngle lam (Real.arcsin (-u 1)) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro u hu
      have hs_lt : |Real.arcsin (-u 1)| < Real.arcsin (3 / 8) := by
        rw [abs_lt]; refine ⟨?_, ?_⟩
        · rw [← Real.arcsin_neg]
          exact Real.arcsin_lt_arcsin (by norm_num) (by linarith [(abs_lt.mp hu).2]) (by linarith [(abs_lt.mp hu).1])
        · exact Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hu).2]) (by linarith [(abs_lt.mp hu).1]) (by norm_num)
      have hs'_lt := (swarmNarrowPinchAngle_lt_arcsin_three_eighths hlam0 hlam1).mpr hs_lt
      have ha_lt : Real.arcsin (3 / 8) < Real.pi / 2 := by
        have := Real.arcsin_lt_arcsin (by norm_num) (show (3 / 8 : ℝ) < 1 by norm_num) le_rfl
        rwa [Real.arcsin_one] at this
      exact ⟨by linarith [(abs_lt.mp hs'_lt).1], by linarith [(abs_lt.mp hs'_lt).2]⟩
    have hang_eq := Real.strictMonoOn_sin.injOn (hmemIcc u₁ h1.2) (hmemIcc u₂ h2.2) hsin_eq
    have harcsin_eq := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).injective hang_eq
    have hu1_eq : u₁ 1 = u₂ 1 := by
      have h1s := congrArg Real.sin harcsin_eq
      rw [Real.sin_arcsin (by linarith [(abs_lt.mp h1.2).2]) (by linarith [(abs_lt.mp h1.2).1]),
          Real.sin_arcsin (by linarith [(abs_lt.mp h2.2).2]) (by linarith [(abs_lt.mp h2.2).1])] at h1s
      linarith
    have hu0_eq : u₁ 0 = u₂ 0 := by
      have hsq1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u₁; rw [Fin.sum_univ_two, hu₁] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hsq2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u₂; rw [Fin.sum_univ_two, hu₂] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      rw [hu1_eq] at hsq1
      nlinarith [h1.1, h2.1]
    ext i; fin_cases i <;> assumption
  · have h2 : ¬(u₂ 0 < 0 ∧ |u₂ 1| < 3 / 8) := by
      rw [← swarmNarrowPinchMap_mem_active_iff hlam0 hlam1 hu₂, ← hEq,
        swarmNarrowPinchMap_mem_active_iff hlam0 hlam1 hu₁]
      exact h1
    have hfix : ∀ u : Euc 2, ‖u‖ = 1 → ¬(u 0 < 0 ∧ |u 1| < 3 / 8) → swarmNarrowPinchMap lam u = u := by
      intro u hu hn
      by_cases h0 : 0 ≤ u 0
      · exact swarmNarrowPinchMap_eq_id_of_nonneg h0
      · push Not at h0
        exact swarmNarrowPinchMap_eq_id_of_abs_ge (by linarith)
          (by rw [hu, mul_one]; by_contra hlt; push Not at hlt; exact hn ⟨h0, hlt⟩)
    rw [hfix u₁ hu₁ h1, hfix u₂ hu₂ h2] at hEq
    exact hEq

/-- Positive angular derivative of `t ↦ swarmNarrowPinchMap lam (rotAngle2D t u)` at `t = 0` for `‖u‖ = 1`. -/
lemma swarmNarrowPinchMap_rot_deriv_ne_zero {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ c : ℝ, 0 < c ∧
      HasDerivAt (fun t : ℝ => swarmNarrowPinchMap lam (rotAngle2D t u))
        (c • WithLp.toLp 2 ![-(swarmNarrowPinchMap lam u) 1, (swarmNarrowPinchMap lam u) 0]) 0 := by
  by_cases hact : u 0 < 0 ∧ |u 1| < 4 / 5
  · let s0 : ℝ := Real.arcsin (-u 1)
    have hsin_s0 : Real.sin s0 = -u 1 :=
      Real.sin_arcsin (by linarith [(abs_lt.mp hact.2).2]) (by linarith [(abs_lt.mp hact.2).1])
    have hcos_s0 : Real.cos s0 = -u 0 := by
      have hc_nn : 0 ≤ Real.cos s0 := Real.cos_nonneg_of_mem_Icc
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hcs := Real.cos_sq_add_sin_sq s0; rw [hsin_s0] at hcs
      nlinarith [hact.1]
    have hu_eq : u = rotAngle2D s0 torusAntiE0 := by
      rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> simp [hcos_s0, hsin_s0]
    have hs0_Ioo : s0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hact.2).2])
        (show -u 1 < 1 by linarith [(abs_lt.mp hact.2).1]) le_rfl
      have h2 := Real.arcsin_lt_arcsin le_rfl
        (show (-1 : ℝ) < -u 1 by linarith [(abs_lt.mp hact.2).2]) (by linarith [(abs_lt.mp hact.2).1])
      rw [Real.arcsin_one] at h1; rw [Real.arcsin_neg_one] at h2; exact ⟨h2, h1⟩
    have hcos_pos : 0 < Real.cos s0 := by linarith [hact.1, hcos_s0]
    have hsin_lt : |Real.sin s0| < 7 / 8 := by rw [hsin_s0, abs_neg]; linarith [hact.2]
    have hev : (fun t : ℝ => swarmNarrowPinchMap lam (rotAngle2D t u)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => rotAngle2D (swarmNarrowPinchAngle lam (s0 + t)) torusAntiE0 := by
      have hopen : IsOpen {t : ℝ | 0 < Real.cos (s0 + t) ∧ |Real.sin (s0 + t)| < 7 / 8 ∧
          -(Real.pi / 2) < s0 + t ∧ s0 + t < Real.pi / 2} :=
        (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_const.add continuous_id))).inter
        ((isOpen_lt (Real.continuous_sin.comp (continuous_const.add continuous_id)).abs continuous_const).inter
        ((isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
         (isOpen_lt (continuous_const.add continuous_id) continuous_const)))
      filter_upwards [hopen.mem_nhds (by simpa [add_zero] using ⟨hcos_pos, hsin_lt, hs0_Ioo.1, hs0_Ioo.2⟩)] with t ht
      have hrot : rotAngle2D t u = rotAngle2D (s0 + t) torusAntiE0 := by
        rw [hu_eq, ← rotAngle2D_add, add_comm]
      rw [hrot]
      have hcond : (rotAngle2D (s0 + t) torusAntiE0) 0 < 0 ∧
          |(rotAngle2D (s0 + t) torusAntiE0) 1| < 7 / 8 * ‖rotAngle2D (s0 + t) torusAntiE0‖ := by
        rw [norm_rotAngle2D, norm_torusAntiE0, mul_one, rotAngle2D_torusAntiE0]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg]
        exact ⟨by linarith [ht.1], ht.2.1⟩
      unfold swarmNarrowPinchMap; rw [ite_eq_left hcond]; dsimp only
      rw [norm_rotAngle2D, norm_torusAntiE0, one_smul, div_one, rotAngle2D_torusAntiE0]
      have h1 : (WithLp.toLp 2 ![-Real.cos (s0 + t), -Real.sin (s0 + t)] : Euc 2) 1 = -Real.sin (s0 + t) := by simp
      rw [h1, neg_neg, Real.arcsin_sin ht.2.2.1.le ht.2.2.2.le, rotAngle2D_torusAntiE0]
    let c : ℝ := 1 + (1 - lam) * circlePinchDeltaDeriv (2 * s0)
    have hc_pos : 0 < c := lt_of_lt_of_le hlam0 (swarmNarrowPinchAngle_deriv_ge hlam1 s0)
    refine ⟨c, hc_pos, ?_⟩
    have hval0 : swarmNarrowPinchMap lam u = rotAngle2D (swarmNarrowPinchAngle lam s0) torusAntiE0 := by
      have h0 := hev.self_of_nhds; simpa [rotAngle2D_zero, add_zero] using h0
    have hd_ang : HasDerivAt (fun t : ℝ => swarmNarrowPinchAngle lam (s0 + t)) c 0 := by
      have hadd : HasDerivAt (fun t : ℝ => s0 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add s0
      have hcomp := (hasDerivAt_swarmNarrowPinchAngle lam (s0 + 0)).comp 0 hadd
      exact hcomp.congr_deriv (by simp [c])
    set a' := swarmNarrowPinchAngle lam s0
    have hcomp : ∀ t : ℝ, rotAngle2D (swarmNarrowPinchAngle lam (s0 + t)) torusAntiE0 =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![-Real.cos (swarmNarrowPinchAngle lam (s0 + t)),
            -Real.sin (swarmNarrowPinchAngle lam (s0 + t))] := fun t => by
      rw [rotAngle2D_torusAntiE0]; rfl
    have hpi : HasDerivAt (fun t : ℝ => (![-Real.cos (swarmNarrowPinchAngle lam (s0 + t)),
        -Real.sin (swarmNarrowPinchAngle lam (s0 + t))] : Fin 2 → ℝ))
        (![Real.sin a' * c, -Real.cos a' * c]) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · have hd := ((Real.hasDerivAt_cos (swarmNarrowPinchAngle lam (s0 + 0))).comp 0 hd_ang).neg
        refine hd.congr_deriv ?_; simp [a']
      · have hd := ((Real.hasDerivAt_sin (swarmNarrowPinchAngle lam (s0 + 0))).comp 0 hd_ang).neg
        refine hd.congr_deriv ?_; simp [a']
    have hlin := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi)
    have hlin' : HasDerivAt (fun t : ℝ => rotAngle2D (swarmNarrowPinchAngle lam (s0 + t)) torusAntiE0)
        (c • WithLp.toLp 2 ![-(swarmNarrowPinchMap lam u) 1, (swarmNarrowPinchMap lam u) 0]) 0 := by
      simp_rw [hcomp]
      refine hlin.congr_deriv ?_
      rw [hval0, rotAngle2D_torusAntiE0]
      ext i; fin_cases i <;> simp [mul_comm]
    exact hlin'.congr_of_eventuallyEq hev
  · refine ⟨1, zero_lt_one, ?_⟩
    have hcase : 0 < u 0 ∨ 3 / 8 < |u 1| := by
      by_cases hgt : 3 / 8 < |u 1|
      · exact Or.inr hgt
      · push Not at hgt; left
        have hge0 : 0 ≤ u 0 := by by_contra hlt; push Not at hlt; exact hact ⟨hlt, by linarith⟩
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have h1sq : u 1 ^ 2 ≤ (9 / 64 : ℝ) := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
        nlinarith
    have hcont_rot : Continuous (fun t : ℝ => rotAngle2D t u) := by
      have heq : (fun t : ℝ => rotAngle2D t u) = fun t =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t * u 0 - Real.sin t * u 1,
            Real.sin t * u 0 + Real.cos t * u 1] := by funext t; rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
          · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))
    have hev : (fun t : ℝ => swarmNarrowPinchMap lam (rotAngle2D t u)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => rotAngle2D t u := by
      rcases hcase with h0pos | h1gt
      · have hopen : IsOpen {t : ℝ | 0 < (rotAngle2D t u) 0} :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hcont_rot)
        filter_upwards [hopen.mem_nhds (by simpa [rotAngle2D_zero] using h0pos)] with t ht
        exact swarmNarrowPinchMap_eq_id_of_nonneg (le_of_lt ht)
      · have hopen : IsOpen {t : ℝ | 3 / 8 < |(rotAngle2D t u) 1|} :=
          isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hcont_rot).abs
        filter_upwards [hopen.mem_nhds (by simpa [rotAngle2D_zero] using h1gt)] with t ht
        have hn : ‖rotAngle2D t u‖ = 1 := by rw [norm_rotAngle2D, hu]
        exact swarmNarrowPinchMap_eq_id_of_abs_ge (by linarith) (by rw [hn, mul_one]; exact le_of_lt ht)
    have hval0 : swarmNarrowPinchMap lam u = u := by
      have h0 := hev.self_of_nhds; simpa [rotAngle2D_zero] using h0
    have hpi : HasDerivAt (fun t : ℝ => (![Real.cos t * u 0 - Real.sin t * u 1,
        Real.sin t * u 0 + Real.cos t * u 1] : Fin 2 → ℝ)) (![-u 1, u 0]) 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · have hd := ((Real.hasDerivAt_cos 0).mul_const (u 0)).sub ((Real.hasDerivAt_sin 0).mul_const (u 1))
        refine hd.congr_deriv ?_; simp
      · have hd := ((Real.hasDerivAt_sin 0).mul_const (u 0)).add ((Real.hasDerivAt_cos 0).mul_const (u 1))
        refine hd.congr_deriv ?_; simp
    have hlin := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hpi)
    have hlin' : HasDerivAt (fun t : ℝ => rotAngle2D t u)
        ((1 : ℝ) • WithLp.toLp 2 ![-(swarmNarrowPinchMap lam u) 1, (swarmNarrowPinchMap lam u) 0]) 0 := by
      rw [hval0, one_smul]; exact hlin
    exact hlin'.congr_of_eventuallyEq hev

end NarrowPinch

/-! ## Section 3: Parallel Shifted-Clifford Torus Model `swarmParTorusMap` -/

section ParallelTorusModel

/-- Optional normal-fiber sign flip `(v 0, ±v 1)` preserving `v 0` (so `thetaPinchScale`/`phiPinchScale`
are untouched) while flipping the normal 2-plane orientation `det(C)` at the puncture seam. -/
def swarmParFlipV1 (sgnV1 : Bool) (v : Euc 2) : Euc 2 :=
  if sgnV1 then WithLp.toLp 2 ![v 0, -v 1] else v

lemma swarmParFlipV1_involutive (sgnV1 : Bool) (v : Euc 2) :
    swarmParFlipV1 sgnV1 (swarmParFlipV1 sgnV1 v) = v := by
  cases sgnV1 <;> simp [swarmParFlipV1]
  ext i; fin_cases i <;> simp

lemma swarmParFlipV1_apply0 (sgnV1 : Bool) (v : Euc 2) :
    (swarmParFlipV1 sgnV1 v) 0 = v 0 := by
  cases sgnV1 <;> simp [swarmParFlipV1]

lemma swarmParFlipV1_apply1 (sgnV1 : Bool) (v : Euc 2) :
    (swarmParFlipV1 sgnV1 v) 1 = if sgnV1 then -v 1 else v 1 := by
  cases sgnV1 <;> simp [swarmParFlipV1]

lemma norm_swarmParFlipV1 (sgnV1 : Bool) (v : Euc 2) :
    ‖swarmParFlipV1 sgnV1 v‖ = ‖v‖ := by
  cases sgnV1
  · rfl
  · have hsq : ‖swarmParFlipV1 true v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [swarmParFlipV1, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (swarmParFlipV1 true v), norm_nonneg v]

lemma contDiff_swarmParFlipV1 (sgnV1 : Bool) : ContDiff ℝ ∞ (swarmParFlipV1 sgnV1) := by
  cases sgnV1
  · exact contDiff_id
  · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

lemma swarmParFlipV1_rotBaseE0 (sgnV1 : Bool) (t : ℝ) :
    swarmParFlipV1 sgnV1 (rotAngle2D t torusBaseE0) =
      rotAngle2D (if sgnV1 then -t else t) torusBaseE0 := by
  cases sgnV1
  · rfl
  · rw [swarmParFlipV1, ite_eq_left rfl, rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]

lemma swarmParFlipV1_rotAntiE0 (sgnV1 : Bool) (t : ℝ) :
    swarmParFlipV1 sgnV1 (rotAngle2D t torusAntiE0) =
      rotAngle2D (if sgnV1 then -t else t) torusAntiE0 := by
  cases sgnV1
  · rfl
  · rw [swarmParFlipV1, ite_eq_left rfl, rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0]
    ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]

/-- Pre-diffeomorphism on `torusThickOpenDom`: shifts `(θ, φ)` by `swarmPuncDiskDiffeo2D` and flips `v 1`
according to `sgnV1`. Has an explicit global `C^∞` inverse on `torusThickOpenDom`! -/
def swarmParPreMap (sgnV1 : Bool) (z : Euc4) : Euc4 :=
  torusThickMap
    (swarmPuncDiskDiffeo2D.toEquiv (torusThickInvTheta z))
    (swarmPuncDiskDiffeo2D.toEquiv (torusThickInvPhi z))
    (swarmParFlipV1 sgnV1 (torusThickInvV z))

/-- Global `C^∞` inverse of `swarmParPreMap sgnV1` on `torusThickOpenDom`. -/
def swarmParPreMapInv (sgnV1 : Bool) (z : Euc4) : Euc4 :=
  torusThickMap
    (swarmPuncDiskDiffeo2D.toEquiv.symm (torusThickInvTheta z))
    (swarmPuncDiskDiffeo2D.toEquiv.symm (torusThickInvPhi z))
    (swarmParFlipV1 sgnV1 (torusThickInvV z))

/-- Helper: `torusThickInv_leftInverse` holds on the whole open box `|v 0| < 2 ∧ |v 1| < 2`. -/
lemma torusThickInv_leftInverse_open {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v ∧
    torusThickMap θ φ v ∈ torusThickOpenDom := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp
  · exact ⟨by rw [hn1]; linarith [(abs_lt.mp hv0).1], by rw [hn1]; linarith [(abs_lt.mp hv0).2],
           by rw [hn2]; linarith [(abs_lt.mp hv1).1], by rw [hn2]; linarith [(abs_lt.mp hv1).2]⟩

private lemma torusThickInv_unit_and_v {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 ∧
    |(torusThickInvV z) 0| < 2 ∧ |(torusThickInvV z) 1| < 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.1]),
      inv_mul_cancel₀ (by linarith [hz.1])]
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hz.2.2.1]),
      inv_mul_cancel₀ (by linarith [hz.2.2.1])]
  · simp only [torusThickInvV, Fin.isValue, Matrix.cons_val_zero]; rw [abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  · simp only [torusThickInvV, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [abs_lt]
    exact ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

lemma contDiffOn_swarmParPreMap (sgnV1 : Bool) :
    ContDiffOn ℝ ∞ (swarmParPreMap sgnV1) torusThickOpenDom := by
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ (fun z => swarmPuncDiskDiffeo2D.toEquiv (torusThickInvTheta z)) torusThickOpenDom :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.comp_contDiffOn (contDiff_fst.comp_contDiffOn hinv)
  have hφ : ContDiffOn ℝ ∞ (fun z => swarmPuncDiskDiffeo2D.toEquiv (torusThickInvPhi z)) torusThickOpenDom :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.comp_contDiffOn ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv)
  have hv : ContDiffOn ℝ ∞ (fun z => swarmParFlipV1 sgnV1 (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_swarmParFlipV1 sgnV1).comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (swarmParFlipV1 sgnV1 (torusThickInvV z)) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (swarmParFlipV1 sgnV1 (torusThickInvV z)) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ).prodMk (hc2.smul hφ))

lemma contDiffOn_swarmParPreMapInv (sgnV1 : Bool) :
    ContDiffOn ℝ ∞ (swarmParPreMapInv sgnV1) torusThickOpenDom := by
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ (fun z => swarmPuncDiskDiffeo2D.toEquiv.symm (torusThickInvTheta z)) torusThickOpenDom :=
    swarmPuncDiskDiffeo2D.contDiff_invFun.comp_contDiffOn (contDiff_fst.comp_contDiffOn hinv)
  have hφ : ContDiffOn ℝ ∞ (fun z => swarmPuncDiskDiffeo2D.toEquiv.symm (torusThickInvPhi z)) torusThickOpenDom :=
    swarmPuncDiskDiffeo2D.contDiff_invFun.comp_contDiffOn ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv)
  have hv : ContDiffOn ℝ ∞ (fun z => swarmParFlipV1 sgnV1 (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_swarmParFlipV1 sgnV1).comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (swarmParFlipV1 sgnV1 (torusThickInvV z)) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (swarmParFlipV1 sgnV1 (torusThickInvV z)) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ).prodMk (hc2.smul hφ))

lemma swarmParPreMap_mem_and_leftInv (sgnV1 : Bool) {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    swarmParPreMap sgnV1 z ∈ torusThickOpenDom ∧
    swarmParPreMapInv sgnV1 (swarmParPreMap sgnV1 z) = z := by
  obtain ⟨hθ, hφ, hv0, hv1⟩ := torusThickInv_unit_and_v hz
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv (torusThickInvTheta z)‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv (torusThickInvPhi z)‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hv0' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 0| < 2 := by
    rwa [swarmParFlipV1_apply0]
  have hv1' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 1| < 2 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  obtain ⟨h1, h2, h3, hmem⟩ := torusThickInv_leftInverse_open hθ' hφ' hv0' hv1'
  refine ⟨hmem, ?_⟩
  unfold swarmParPreMapInv swarmParPreMap
  rw [h1, h2, h3, Equiv.symm_apply_apply, Equiv.symm_apply_apply, swarmParFlipV1_involutive]
  exact torusThickMap_rightInverse hz

lemma swarmParPreMap_bijective_fderiv (sgnV1 : Bool) {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ (swarmParPreMap sgnV1) z) := by
  have hmem := (swarmParPreMap_mem_and_leftInv sgnV1 hz).1
  have hf : DifferentiableAt ℝ (swarmParPreMap sgnV1) z :=
    ((contDiffOn_swarmParPreMap sgnV1).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (swarmParPreMapInv sgnV1) (swarmParPreMap sgnV1 z) :=
    ((contDiffOn_swarmParPreMapInv sgnV1).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hmem)).differentiableAt (by simp)
  have hev : (swarmParPreMapInv sgnV1 ∘ swarmParPreMap sgnV1) =ᶠ[𝓝 z] id :=
    Filter.Eventually.mono (isOpen_torusThickOpenDom.mem_nhds hz) fun w hw =>
      (swarmParPreMap_mem_and_leftInv sgnV1 hw).2
  have hfd : (fderiv ℝ (swarmParPreMapInv sgnV1) (swarmParPreMap sgnV1 z)).comp
      (fderiv ℝ (swarmParPreMap sgnV1) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hg hf, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swarmParPreMap sgnV1) z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    calc x = fderiv ℝ (swarmParPreMapInv sgnV1) (swarmParPreMap sgnV1 z) (fderiv ℝ (swarmParPreMap sgnV1) z x) := by
          simpa using hx.symm
      _ = fderiv ℝ (swarmParPreMapInv sgnV1) (swarmParPreMap sgnV1 z) (fderiv ℝ (swarmParPreMap sgnV1) z y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Narrow normal-strip map on `torusThickOpenDom` using `swarmNarrowPinchMap`. -/
def swarmNarrowStrip4D (α ρ : ℝ) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let v := torusThickInvV z
  torusThickMap
    (swarmNarrowPinchMap (thetaPinchScale ρ v) θ)
    (swarmNarrowPinchMap (phiPinchScale ρ v) φ)
    (normalStripMap α ρ v)

lemma contDiffOn_swarmNarrowStrip4D (α ρ : ℝ) :
    ContDiffOn ℝ ∞ (swarmNarrowStrip4D α ρ) torusThickOpenDom := by
  unfold swarmNarrowStrip4D
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hlamθ : ContDiffOn ℝ ∞ (fun z => thetaPinchScale ρ (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul contDiff_const)).comp_contDiffOn hv
  have hlamφ : ContDiffOn ℝ ∞ (fun z => phiPinchScale ρ (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_const.sub ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul contDiff_const)).comp_contDiffOn hv
  have hθ' : ContDiffOn ℝ ∞ (fun z => swarmNarrowPinchMap (thetaPinchScale ρ (torusThickInvV z))
      (torusThickInvTheta z)) torusThickOpenDom :=
    contDiffOn_swarmNarrowPinchMap.comp (hlamθ.prodMk hθ) fun z hz => by
      change (0 : ℝ) < ‖torusThickInvTheta z‖; rw [(torusThickInv_unit_and_v hz).1]; norm_num
  have hφ' : ContDiffOn ℝ ∞ (fun z => swarmNarrowPinchMap (phiPinchScale ρ (torusThickInvV z))
      (torusThickInvPhi z)) torusThickOpenDom :=
    contDiffOn_swarmNarrowPinchMap.comp (hlamφ.prodMk hφ) fun z hz => by
      change (0 : ℝ) < ‖torusThickInvPhi z‖; rw [(torusThickInv_unit_and_v hz).2.1]; norm_num
  have hv' : ContDiffOn ℝ ∞ (fun z => normalStripMap α ρ (torusThickInvV z)) torusThickOpenDom :=
    (contDiff_normalStripMap α ρ).comp_contDiffOn hv
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (torusThickInvV z)) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv'))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (torusThickInvV z)) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv'))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ').prodMk (hc2.smul hφ'))

lemma swarmNarrowStrip4D_mem_openDom {α ρ : ℝ} (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (_hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    swarmNarrowStrip4D α ρ z ∈ torusThickOpenDom := by
  obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_unit_and_v hz
  have hθ' : ‖swarmNarrowPinchMap (thetaPinchScale ρ (torusThickInvV z)) (torusThickInvTheta z)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, hθ]
  have hφ' : ‖swarmNarrowPinchMap (phiPinchScale ρ (torusThickInvV z)) (torusThickInvPhi z)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, hφ]
  have hstrip : |(normalStripMap α ρ (torusThickInvV z)) 0| < 2 ∧
      |(normalStripMap α ρ (torusThickInvV z)) 1| < 2 := by
    simp only [normalStripMap, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsd := stripDeriv_bounds ((torusThickInvV z) 1)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have hcos := Real.abs_cos_le_one (α + ρ * stripAngle ((torusThickInvV z) 1))
    have hsin := Real.abs_sin_le_one (α + ρ * stripAngle ((torusThickInvV z) 1))
    have hsd_abs : |stripDeriv ((torusThickInvV z) 1)| = stripDeriv ((torusThickInvV z) 1) :=
      abs_of_pos (by linarith [hsd.1])
    constructor
    · rw [abs_mul, abs_mul, hsd_abs]
      have h1 : |(torusThickInvV z) 0| * |Real.cos (α + ρ * stripAngle ((torusThickInvV z) 1))| ≤
          |(torusThickInvV z) 0| := mul_le_of_le_one_right (abs_nonneg _) hcos
      have h2 : |(torusThickInvV z) 0| * |Real.cos (α + ρ * stripAngle ((torusThickInvV z) 1))| *
          stripDeriv ((torusThickInvV z) 1) ≤ (5 / 4 : ℝ) * (3 / 2) :=
        mul_le_mul (h1.trans hv0.le) (hsd.2.trans hsq2.le) (by linarith [hsd.1]) (by norm_num)
      linarith
    · linarith
  exact (torusThickInv_leftInverse_open hθ' hφ' hstrip.1 hstrip.2).2.2.2

lemma swarmNarrowStrip4D_bijective_fderiv {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    Function.Bijective (fderiv ℝ (swarmNarrowStrip4D α ρ) z) := by
  set θ₀ := torusThickInvTheta z
  set φ₀ := torusThickInvPhi z
  set v₀ := torusThickInvV z
  obtain ⟨hθ₀, hφ₀, _, _⟩ := torusThickInv_unit_and_v hz
  let P : Euc4 → Euc4 := fun q =>
    torusThickMap (rotAngle2D (q 0) θ₀) (rotAngle2D (q 1) φ₀) (WithLp.toLp 2 ![q 2, q 3])
  let q₀ : Euc4 := mkEuc4 0 0 (v₀ 0) (v₀ 1)
  have hPq₀ : P q₀ = z := by
    have hv_eq : WithLp.toLp 2 ![q₀ 2, q₀ 3] = v₀ := by ext i; fin_cases i <;> simp [q₀]
    change torusThickMap (rotAngle2D (q₀ 0) θ₀) (rotAngle2D (q₀ 1) φ₀) (WithLp.toLp 2 ![q₀ 2, q₀ 3]) = z
    rw [hv_eq, show q₀ 0 = 0 by simp [q₀], show q₀ 1 = 0 by simp [q₀], rotAngle2D_zero, rotAngle2D_zero]
    exact torusThickMap_rightInverse hz
  have hP_cd : ContDiff ℝ ∞ P := by
    unfold P torusThickMap
    have hq : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc4 => q i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hrot : ∀ (idx : Fin 4) (u : Euc 2), ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (q idx) u) := fun idx u => by
      have hpi : ContDiff ℝ ∞ (fun q : Euc4 => fun i : Fin 2 =>
          ![Real.cos (q idx) * u 0 - Real.sin (q idx) * u 1,
            Real.sin (q idx) * u 0 + Real.cos (q idx) * u 1] i) := by
        refine contDiff_pi.mpr fun i => ?_; fin_cases i
        · exact ((Real.contDiff_cos.comp (hq idx)).mul contDiff_const).sub
            ((Real.contDiff_sin.comp (hq idx)).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp (hq idx)).mul contDiff_const).add
            ((Real.contDiff_cos.comp (hq idx)).mul contDiff_const)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    have hEq : (fun q : Euc4 =>
        euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * (WithLp.toLp 2 ![q 2, q 3] : Euc 2) 0) • rotAngle2D (q 0) θ₀,
          (1 + (1 / 4 : ℝ) * (WithLp.toLp 2 ![q 2, q 3] : Euc 2) 1) • rotAngle2D (q 1) φ₀)) =
        fun q => euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * q 2) • rotAngle2D (q 0) θ₀,
          (1 + (1 / 4 : ℝ) * q 3) • rotAngle2D (q 1) φ₀) := by funext q; simp
    rw [hEq]
    exact contDiff_euc2ProdToEuc4.comp
      (((contDiff_const.add (contDiff_const.mul (hq 2))).smul (hrot 0 θ₀)).prodMk
       ((contDiff_const.add (contDiff_const.mul (hq 3))).smul (hrot 1 φ₀)))
  have hS_mem : swarmNarrowStrip4D α ρ z ∈ torusThickOpenDom :=
    swarmNarrowStrip4D_mem_openDom hα hρ0 hρ hz hv0 hv1
  have hS_diff : DifferentiableAt ℝ (swarmNarrowStrip4D α ρ) z :=
    ((contDiffOn_swarmNarrowStrip4D α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hP_diff : DifferentiableAt ℝ P q₀ := hP_cd.differentiable (by simp) q₀
  have hSP_diff : DifferentiableAt ℝ (swarmNarrowStrip4D α ρ ∘ P) q₀ :=
    (hPq₀ ▸ hS_diff).comp q₀ hP_diff
  let Tinv : Euc4 → Euc 2 × Euc 2 × Euc 2 := fun x =>
    (torusThickInvTheta x, torusThickInvPhi x, torusThickInvV x)
  have hInv_diff : DifferentiableAt ℝ Tinv (swarmNarrowStrip4D α ρ (P q₀)) := by
    rw [hPq₀]
    exact (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hS_mem)).differentiableAt (by simp)
  -- Block-triangular injectivity of `fderiv (swarmNarrowStrip4D α ρ ∘ P) q₀`:
  have hSP_inj : Function.Injective (fderiv ℝ (swarmNarrowStrip4D α ρ ∘ P) q₀) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let γ : ℝ → Euc4 := fun s => q₀ + s • w
    have hγ : HasDerivAt γ w 0 := by
      have h0 := (hasDerivAt_id (0 : ℝ)).smul_const w; rw [one_smul] at h0; exact h0.const_add q₀
    have hγ0 : γ 0 = q₀ := by simp [γ]
    have hSPγ : HasDerivAt (fun s => swarmNarrowStrip4D α ρ (P (γ s))) 0 0 := by
      have hc : HasDerivAt (fun s => swarmNarrowStrip4D α ρ (P (γ s)))
          (fderiv ℝ (swarmNarrowStrip4D α ρ ∘ P) (γ 0) w) 0 :=
        (hγ0 ▸ hSP_diff.hasFDerivAt).comp_hasDerivAt 0 hγ
      rw [hγ0, hw] at hc; exact hc
    have hInvγ : HasDerivAt (fun s => Tinv (swarmNarrowStrip4D α ρ (P (γ s)))) 0 0 := by
      have hc := (hγ0 ▸ hInv_diff.hasFDerivAt).comp_hasDerivAt 0 hSPγ
      rwa [map_zero] at hc
    have hU_open : IsOpen {s : ℝ | |v₀ 0 + s * w 2| < 5 / 4 ∧ |v₀ 1 + s * w 3| < 5 / 4} :=
      (isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)).abs continuous_const).inter
      (isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)).abs continuous_const)
    have hU0 : (0 : ℝ) ∈ {s : ℝ | |v₀ 0 + s * w 2| < 5 / 4 ∧ |v₀ 1 + s * w 3| < 5 / 4} := by
      simpa using ⟨hv0, hv1⟩
    have hInv_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        Tinv (swarmNarrowStrip4D α ρ (P (γ s))) =
          (swarmNarrowPinchMap (thetaPinchScale ρ (WithLp.toLp 2 ![v₀ 0 + s * w 2, v₀ 1 + s * w 3]))
              (rotAngle2D (s * w 0) θ₀),
           swarmNarrowPinchMap (phiPinchScale ρ (WithLp.toLp 2 ![v₀ 0 + s * w 2, v₀ 1 + s * w 3]))
              (rotAngle2D (s * w 1) φ₀),
           normalStripMap α ρ (WithLp.toLp 2 ![v₀ 0 + s * w 2, v₀ 1 + s * w 3])) := by
      filter_upwards [hU_open.mem_nhds hU0] with s hs
      have hθs : ‖rotAngle2D (s * w 0) θ₀‖ = 1 := by rw [norm_rotAngle2D, hθ₀]
      have hφs : ‖rotAngle2D (s * w 1) φ₀‖ = 1 := by rw [norm_rotAngle2D, hφ₀]
      have hγ_c : γ s 0 = s * w 0 ∧ γ s 1 = s * w 1 ∧
          γ s 2 = v₀ 0 + s * w 2 ∧ γ s 3 = v₀ 1 + s * w 3 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [γ, q₀]
      have hPeq : P (γ s) = torusThickMap (rotAngle2D (s * w 0) θ₀) (rotAngle2D (s * w 1) φ₀)
          (WithLp.toLp 2 ![v₀ 0 + s * w 2, v₀ 1 + s * w 3]) := by
        unfold P; rw [hγ_c.1, hγ_c.2.1, hγ_c.2.2.1, hγ_c.2.2.2]
      rw [hPeq]
      set vs : Euc 2 := WithLp.toLp 2 ![v₀ 0 + s * w 2, v₀ 1 + s * w 3]
      obtain ⟨h1, h2, h3, hmem⟩ := torusThickInv_leftInverse_open hθs hφs
        (show |vs 0| < 2 by simpa [vs] using hs.1.trans (by norm_num))
        (show |vs 1| < 2 by simpa [vs] using hs.2.trans (by norm_num))
      have hS_mem' : swarmNarrowStrip4D α ρ (torusThickMap (rotAngle2D (s * w 0) θ₀) (rotAngle2D (s * w 1) φ₀) vs) ∈
          torusThickOpenDom :=
        swarmNarrowStrip4D_mem_openDom hα hρ0 hρ hmem (by rw [h3]; exact hs.1) (by rw [h3]; exact hs.2)
      unfold swarmNarrowStrip4D at hS_mem' ⊢
      rw [h1, h2, h3] at hS_mem' ⊢
      have hθs' : ‖swarmNarrowPinchMap (thetaPinchScale ρ vs) (rotAngle2D (s * w 0) θ₀)‖ = 1 := by
        rw [norm_swarmNarrowPinchMap, hθs]
      have hφs' : ‖swarmNarrowPinchMap (phiPinchScale ρ vs) (rotAngle2D (s * w 1) φ₀)‖ = 1 := by
        rw [norm_swarmNarrowPinchMap, hφs]
      have hsd := stripDeriv_bounds (vs 1)
      have hsq2 : Real.sqrt 2 < 3 / 2 := by
        have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
      have hvs0 : |(normalStripMap α ρ vs) 0| < 2 := by
        simp only [normalStripMap, Fin.isValue, Matrix.cons_val_zero]
        have hsd_abs : |stripDeriv (vs 1)| = stripDeriv (vs 1) := abs_of_pos (by linarith [hsd.1])
        rw [abs_mul, abs_mul, hsd_abs]
        have h1' : |vs 0| * |Real.cos (α + ρ * stripAngle (vs 1))| ≤ |vs 0| :=
          mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        have h2' : |vs 0| * |Real.cos (α + ρ * stripAngle (vs 1))| * stripDeriv (vs 1) ≤ (5 / 4 : ℝ) * (3 / 2) :=
          mul_le_mul (h1'.trans (by simpa [vs] using hs.1.le)) (hsd.2.trans hsq2.le) (by linarith [hsd.1]) (by norm_num)
        linarith
      have hvs1 : |(normalStripMap α ρ vs) 1| < 2 := by
        simp only [normalStripMap, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [Real.abs_sin_le_one (α + ρ * stripAngle (vs 1))]
      obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθs' hφs' hvs0 hvs1
      exact Prod.ext k1 (Prod.ext k2 k3)
    -- Step 1: `v`-component gives `w 2 = 0` and `w 3 = 0` via `normalStripMap_bijective_fderiv`.
    have hv_zero : HasDerivAt (fun s : ℝ => normalStripMap α ρ (v₀ + s • WithLp.toLp 2 ![w 2, w 3])) 0 0 := by
      have hv_d := (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt).comp_hasDerivAt 0 hInvγ
      rw [map_zero] at hv_d
      refine hv_d.congr_of_eventuallyEq (hInv_ev.mono fun s hs => ?_)
      change normalStripMap α ρ (v₀ + s • WithLp.toLp 2 ![w 2, w 3]) = (Tinv (swarmNarrowStrip4D α ρ (P (γ s)))).2.2
      rw [hs]; congr 1; ext i; fin_cases i <;> simp
    have hv_lin : HasDerivAt (fun s : ℝ => v₀ + s • WithLp.toLp 2 ![w 2, w 3]) (WithLp.toLp 2 ![w 2, w 3]) 0 := by
      have h0 := (hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![w 2, w 3] : Euc 2)
      rw [one_smul] at h0; exact h0.const_add v₀
    have hv_at0 : v₀ + (0 : ℝ) • WithLp.toLp 2 ![w 2, w 3] = v₀ := by simp
    have hv_chain := ((contDiff_normalStripMap α ρ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hv_lin
    rw [hv_at0] at hv_chain
    have hfd_v0 : fderiv ℝ (normalStripMap α ρ) v₀ (WithLp.toLp 2 ![w 2, w 3]) = 0 :=
      hv_chain.unique hv_zero
    have hw23 : WithLp.toLp 2 ![w 2, w 3] = (0 : Euc 2) :=
      (normalStripMap_bijective_fderiv hα hρ0 hρ (v := v₀) (by linarith [hv1])).1
        (by rw [hfd_v0, map_zero])
    have hw2 : w 2 = 0 := by have := congrArg (fun u : Euc 2 => u 0) hw23; simpa using this
    have hw3 : w 3 = 0 := by have := congrArg (fun u : Euc 2 => u 1) hw23; simpa using this
    -- Step 2: With `w 2 = w 3 = 0`, `θ`- and `φ`-components have strictly positive angular derivatives!
    have hθ_zero : HasDerivAt (fun s : ℝ =>
        swarmNarrowPinchMap (thetaPinchScale ρ v₀) (rotAngle2D (s * w 0) θ₀)) 0 0 := by
      have hθ_d := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2 × Euc 2)).hasFDerivAt.comp_hasDerivAt 0 hInvγ
      rw [map_zero] at hθ_d
      refine hθ_d.congr_of_eventuallyEq (hInv_ev.mono fun s hs => ?_)
      change swarmNarrowPinchMap (thetaPinchScale ρ v₀) (rotAngle2D (s * w 0) θ₀) =
        (Tinv (swarmNarrowStrip4D α ρ (P (γ s)))).1
      rw [hs, hw2, hw3]; congr 2; ext i; fin_cases i <;> simp
    have hφ_zero : HasDerivAt (fun s : ℝ =>
        swarmNarrowPinchMap (phiPinchScale ρ v₀) (rotAngle2D (s * w 1) φ₀)) 0 0 := by
      have hφ_d := (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt).comp_hasDerivAt 0 hInvγ
      rw [map_zero] at hφ_d
      refine hφ_d.congr_of_eventuallyEq (hInv_ev.mono fun s hs => ?_)
      change swarmNarrowPinchMap (phiPinchScale ρ v₀) (rotAngle2D (s * w 1) φ₀) =
        (Tinv (swarmNarrowStrip4D α ρ (P (γ s)))).2.1
      rw [hs, hw2, hw3]; congr 2; ext i; fin_cases i <;> simp
    have hlamθ_b := thetaPinchScale_bounds hρ0 (by linarith) v₀
    have hlamφ_b := phiPinchScale_bounds hρ0 (by linarith) v₀
    obtain ⟨cθ, hcθ, hdθ⟩ := swarmNarrowPinchMap_rot_deriv_ne_zero (lt_of_lt_of_le hρ0 hlamθ_b.1) hlamθ_b.2 hθ₀
    obtain ⟨cφ, hcφ, hdφ⟩ := swarmNarrowPinchMap_rot_deriv_ne_zero (lt_of_lt_of_le hρ0 hlamφ_b.1) hlamφ_b.2 hφ₀
    have hw0 : w 0 = 0 := by
      have hm : HasDerivAt (fun s : ℝ => s * w 0) (w 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 0)
      have hc := (show HasDerivAt (fun t : ℝ => swarmNarrowPinchMap (thetaPinchScale ρ v₀) (rotAngle2D t θ₀)) _ (0 * w 0)
        by simpa only [zero_mul] using hdθ).scomp (0 : ℝ) hm
      have hu := hc.unique hθ_zero
      rw [smul_smul] at hu
      have hne_v : (WithLp.toLp 2 ![-(swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀) 1,
          (swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀) 0] : Euc 2) ≠ 0 := by
        intro hz'
        have hn1 : ‖swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀‖ = 1 := by
          rw [norm_swarmNarrowPinchMap, hθ₀]
        have hsq : ‖(WithLp.toLp 2 ![-(swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀) 1,
            (swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀) 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h2 := EuclideanSpace.norm_sq_eq (swarmNarrowPinchMap (thetaPinchScale ρ v₀) θ₀)
          rw [Fin.sum_univ_two, hn1] at h2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, neg_sq] at h2 ⊢
          linarith
        rw [hz', norm_zero] at hsq; norm_num at hsq
      have hsc := (smul_eq_zero.mp hu).resolve_right hne_v
      exact (mul_eq_zero.mp hsc).resolve_right hcθ.ne'
    have hw1 : w 1 = 0 := by
      have hm : HasDerivAt (fun s : ℝ => s * w 1) (w 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w 1)
      have hc := (show HasDerivAt (fun t : ℝ => swarmNarrowPinchMap (phiPinchScale ρ v₀) (rotAngle2D t φ₀)) _ (0 * w 1)
        by simpa only [zero_mul] using hdφ).scomp (0 : ℝ) hm
      have hu := hc.unique hφ_zero
      rw [smul_smul] at hu
      have hne_v : (WithLp.toLp 2 ![-(swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀) 1,
          (swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀) 0] : Euc 2) ≠ 0 := by
        intro hz'
        have hn1 : ‖swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀‖ = 1 := by
          rw [norm_swarmNarrowPinchMap, hφ₀]
        have hsq : ‖(WithLp.toLp 2 ![-(swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀) 1,
            (swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀) 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h2 := EuclideanSpace.norm_sq_eq (swarmNarrowPinchMap (phiPinchScale ρ v₀) φ₀)
          rw [Fin.sum_univ_two, hn1] at h2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs, neg_sq] at h2 ⊢
          linarith
        rw [hz', norm_zero] at hsq; norm_num at hsq
      have hsc := (smul_eq_zero.mp hu).resolve_right hne_v
      exact (mul_eq_zero.mp hsc).resolve_right hcφ.ne'
    ext i; fin_cases i <;> assumption
  have hSP_surj : Function.Surjective (fderiv ℝ (swarmNarrowStrip4D α ρ ∘ P) q₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hSP_inj
  have hcomp : fderiv ℝ (swarmNarrowStrip4D α ρ ∘ P) q₀ =
      (fderiv ℝ (swarmNarrowStrip4D α ρ) z).comp (fderiv ℝ P q₀) := by
    rw [← hPq₀]; exact fderiv_comp q₀ (hPq₀ ▸ hS_diff) hP_diff
  have hsurj : Function.Surjective (fderiv ℝ (swarmNarrowStrip4D α ρ) z) := fun y => by
    obtain ⟨v, hv⟩ := hSP_surj y
    exact ⟨fderiv ℝ P q₀ v, by rw [← ContinuousLinearMap.comp_apply, ← hcomp, hv]⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

/-- Combined parallel-strip embedding on `torusThickOpenDom`: `swarmNarrowStrip4D α ρ ∘ swarmParPreMap sgnV1`. -/
def swarmParStrip4D (sgnV1 : Bool) (α ρ : ℝ) (z : Euc4) : Euc4 :=
  swarmNarrowStrip4D α ρ (swarmParPreMap sgnV1 z)

lemma swarmParStrip4D_on_thick (sgnV1 : Bool) (α ρ : ℝ) {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v) =
      torusThickMap
        (swarmNarrowPinchMap (thetaPinchScale ρ (swarmParFlipV1 sgnV1 v)) (swarmPuncDiskDiffeo2D.toEquiv θ))
        (swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v)) (swarmPuncDiskDiffeo2D.toEquiv φ))
        (normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) := by
  obtain ⟨h1, h2, h3⟩ := torusThickInv_leftInverse hθ hφ hv
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv θ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 := by rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hv' : ‖swarmParFlipV1 sgnV1 v‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hv
  obtain ⟨k1, k2, k3⟩ := torusThickInv_leftInverse hθ' hφ' hv'
  unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
  rw [h1, h2, h3, k1, k2, k3]

/-- **Main Shifted-Clifford Parallel Torus Map `swarmParTorusMap sgnV1 α ρ : Euc4 → Euc4`**:
Maps `torusThickOpenDom` smoothly, regularly, and injectively into the shifted Clifford model,
with `‖fst‖ - ‖snd‖ = sin(α + ρ * stripAngle(±v 1)) / 32 ≥ sin(α / 2) / 32 > 0` everywhere! -/
def swarmParTorusMap (sgnV1 : Bool) (α ρ : ℝ) (z : Euc4) : Euc4 :=
  swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z))

private lemma torusThickOpenDom_eq_a4Dom : torusThickOpenDom = a4TorusAnnulusDom := by
  ext z; rfl

lemma swarmParStrip4D_mem_a4Dom (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    swarmParStrip4D sgnV1 α ρ z ∈ a4TorusAnnulusDom := by
  rw [← torusThickOpenDom_eq_a4Dom]
  obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_unit_and_v hz
  have hθ' : ‖swarmPuncDiskDiffeo2D.toEquiv (torusThickInvTheta z)‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmPuncDiskDiffeo2D.toEquiv (torusThickInvPhi z)‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, hφ]
  have hv0' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 0| < 5 / 4 := by
    rwa [swarmParFlipV1_apply0]
  have hv1' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  obtain ⟨_, _, h3, hmem⟩ := torusThickInv_leftInverse_open hθ' hφ'
    (hv0'.trans (by norm_num)) (hv1'.trans (by norm_num))
  exact swarmNarrowStrip4D_mem_openDom hα hρ0 hρ hmem
    (by change |(torusThickInvV (torusThickMap _ _ _)) 0| < _; rw [h3]; exact hv0')
    (by change |(torusThickInvV (torusThickMap _ _ _)) 1| < _; rw [h3]; exact hv1')

/-- Open domain for `swarmParTorusMap` containing ALL of `T² × D²` (and `modelPuncturedTorus4D`). -/
def swarmParTorusOpenDom : Set Euc4 :=
  torusThickOpenDom ∩ {z | |(torusThickInvV z) 0| < 5 / 4 ∧ |(torusThickInvV z) 1| < 5 / 4}

lemma isOpen_swarmParTorusOpenDom : IsOpen swarmParTorusOpenDom := by
  have hV_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  exact hV_cont.isOpen_inter_preimage isOpen_torusThickOpenDom
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
     (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))

lemma torusThickMap_mem_swarmParTorusOpenDom {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusThickMap θ φ v ∈ swarmParTorusOpenDom := by
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  obtain ⟨_, _, h3, hmem⟩ := torusThickInv_leftInverse_open hθ hφ (by linarith) (by linarith)
  refine ⟨hmem, ?_⟩
  change |(torusThickInvV (torusThickMap θ φ v)) 0| < 5 / 4 ∧
    |(torusThickInvV (torusThickMap θ φ v)) 1| < 5 / 4
  rw [h3]; exact ⟨by linarith, by linarith⟩

lemma contDiffOn_swarmParTorusMap (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    ContDiffOn ℝ ∞ (swarmParTorusMap sgnV1 α ρ) swarmParTorusOpenDom := by
  have hpre : ContDiffOn ℝ ∞ (swarmParPreMap sgnV1) swarmParTorusOpenDom :=
    (contDiffOn_swarmParPreMap sgnV1).mono inter_subset_left
  have hstrip : ContDiffOn ℝ ∞ (swarmParStrip4D sgnV1 α ρ) swarmParTorusOpenDom :=
    (contDiffOn_swarmNarrowStrip4D α ρ).comp hpre fun z hz =>
      (swarmParPreMap_mem_and_leftInv sgnV1 hz.1).1
  have htwist : ContDiffOn ℝ ∞ (a4CliffordTwist ∘ swarmParStrip4D sgnV1 α ρ) swarmParTorusOpenDom :=
    a4CliffordTwist_smooth.comp hstrip fun z hz =>
      swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hz.1 hz.2.1 hz.2.2
  exact swarmPsiShift_smooth.comp htwist fun z hz =>
    a4CliffordTwist_mem_dom (swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hz.1 hz.2.1 hz.2.2)

lemma swarmParTorusMap_bijective_fderiv (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (swarmParTorusMap sgnV1 α ρ) z) := by
  have hpre_mem := (swarmParPreMap_mem_and_leftInv sgnV1 hz.1).1
  have hstrip_mem := swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hz.1 hz.2.1 hz.2.2
  have htwist_mem := a4CliffordTwist_mem_dom hstrip_mem
  have hpre_v : |(torusThickInvV (swarmParPreMap sgnV1 z)) 0| < 5 / 4 ∧
      |(torusThickInvV (swarmParPreMap sgnV1 z)) 1| < 5 / 4 := by
    obtain ⟨hθ, hφ, _, _⟩ := torusThickInv_unit_and_v hz.1
    have hv0' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 0| < 5 / 4 := by
      rw [swarmParFlipV1_apply0]; exact hz.2.1
    have hv1' : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 1| < 5 / 4 := by
      rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hz.2.2]
    obtain ⟨_, _, h3, _⟩ := torusThickInv_leftInverse_open
      (by rw [norm_swarmPuncDiskDiffeo2D, hθ]) (by rw [norm_swarmPuncDiskDiffeo2D, hφ])
      (hv0'.trans (by norm_num)) (hv1'.trans (by norm_num))
    change |(torusThickInvV _) 0| < _ ∧ _
    unfold swarmParPreMap; rw [h3]; exact ⟨hv0', hv1'⟩
  have hd_pre : DifferentiableAt ℝ (swarmParPreMap sgnV1) z :=
    ((contDiffOn_swarmParPreMap sgnV1).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hd_nar : DifferentiableAt ℝ (swarmNarrowStrip4D α ρ) (swarmParPreMap sgnV1 z) :=
    ((contDiffOn_swarmNarrowStrip4D α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hpre_mem)).differentiableAt (by simp)
  have hd_strip : DifferentiableAt ℝ (swarmParStrip4D sgnV1 α ρ) z := hd_nar.comp z hd_pre
  have hd_twist : DifferentiableAt ℝ a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z) :=
    (a4CliffordTwist_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hstrip_mem)).differentiableAt (by simp)
  have hd_psi : DifferentiableAt ℝ swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z)) :=
    (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds htwist_mem)).differentiableAt (by simp)
  have h1 : fderiv ℝ (swarmParTorusMap sgnV1 α ρ) z =
      (fderiv ℝ swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z))).comp
        ((fderiv ℝ a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z)).comp
          ((fderiv ℝ (swarmNarrowStrip4D α ρ) (swarmParPreMap sgnV1 z)).comp
            (fderiv ℝ (swarmParPreMap sgnV1) z))) := by
    have hcomp1 : fderiv ℝ (swarmParStrip4D sgnV1 α ρ) z =
        (fderiv ℝ (swarmNarrowStrip4D α ρ) (swarmParPreMap sgnV1 z)).comp
          (fderiv ℝ (swarmParPreMap sgnV1) z) :=
      fderiv_comp z hd_nar hd_pre
    have hcomp2 : fderiv ℝ (a4CliffordTwist ∘ swarmParStrip4D sgnV1 α ρ) z =
        (fderiv ℝ a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z)).comp
          (fderiv ℝ (swarmParStrip4D sgnV1 α ρ) z) :=
      fderiv_comp z hd_twist hd_strip
    have hcomp3 : fderiv ℝ (swarmParTorusMap sgnV1 α ρ) z =
        (fderiv ℝ swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ z))).comp
          (fderiv ℝ (a4CliffordTwist ∘ swarmParStrip4D sgnV1 α ρ) z) :=
      fderiv_comp z hd_psi (hd_twist.comp z hd_strip)
    rw [hcomp3, hcomp2, hcomp1]
  rw [h1]
  exact (swarmPsiShift_bijective_fderiv htwist_mem).comp
    ((a4CliffordTwist_bijective_fderiv hstrip_mem).comp
      ((swarmNarrowStrip4D_bijective_fderiv hα hρ0 hρ hpre_mem hpre_v.1 hpre_v.2).comp
        (swarmParPreMap_bijective_fderiv sgnV1 hz.1)))

/-- Full thickened `T² × D²` in `Euc4` (contains `modelPuncturedTorus4D` and the puncture disk!). -/
def swarmFullThickTorus4D : Set Euc4 :=
  {z : Euc4 | ∃ θ φ v : Euc 2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ ‖v‖ ≤ 1 ∧ z = torusThickMap θ φ v}

lemma modelPuncturedTorus4D_subset_swarmFullThickTorus4D :
    modelPuncturedTorus4D ⊆ swarmFullThickTorus4D := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
  exact ⟨θ.1, φ.1, v.1, mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2,
    mem_closedBall_zero_iff.mp v.2, rfl⟩

lemma swarmFullThickTorus4D_subset_openDom :
    swarmFullThickTorus4D ⊆ swarmParTorusOpenDom := by
  rintro _ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  exact torusThickMap_mem_swarmParTorusOpenDom hθ hφ hv

lemma swarmParTorusMap_injOn_full (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.InjOn (swarmParTorusMap sgnV1 α ρ) swarmFullThickTorus4D := by
  rintro z₁ ⟨θ₁, φ₁, v₁, hθ₁, hφ₁, hv₁, rfl⟩ z₂ ⟨θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂, rfl⟩ hEq
  have hd1 := swarmFullThickTorus4D_subset_openDom ⟨θ₁, φ₁, v₁, hθ₁, hφ₁, hv₁, rfl⟩
  have hd2 := swarmFullThickTorus4D_subset_openDom ⟨θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂, rfl⟩
  have hm1 := swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hd1.1 hd1.2.1 hd1.2.2
  have hm2 := swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hd2.1 hd2.2.1 hd2.2.2
  have htw : a4CliffordTwist (swarmParStrip4D sgnV1 α ρ (torusThickMap θ₁ φ₁ v₁)) =
      a4CliffordTwist (swarmParStrip4D sgnV1 α ρ (torusThickMap θ₂ φ₂ v₂)) :=
    swarmPsiShift_injOn (a4CliffordTwist_mem_dom hm1) (a4CliffordTwist_mem_dom hm2) hEq
  have hst : swarmParStrip4D sgnV1 α ρ (torusThickMap θ₁ φ₁ v₁) =
      swarmParStrip4D sgnV1 α ρ (torusThickMap θ₂ φ₂ v₂) :=
    a4CliffordTwist_injOn hm1 hm2 htw
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ₁ hφ₁ hv₁,
      swarmParStrip4D_on_thick sgnV1 α ρ hθ₂ hφ₂ hv₂] at hst
  set vf₁ := swarmParFlipV1 sgnV1 v₁
  set vf₂ := swarmParFlipV1 sgnV1 v₂
  have hvf₁ : ‖vf₁‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hv₁
  have hvf₂ : ‖vf₂‖ ≤ 1 := by rw [norm_swarmParFlipV1]; exact hv₂
  have hn1 := normalStripMap_maps_closedD2 hα hρ0 hρ hvf₁
  have hn2 := normalStripMap_maps_closedD2 hα hρ0 hρ hvf₂
  have hθ₁' : ‖swarmNarrowPinchMap (thetaPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv θ₁)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₁]
  have hφ₁' : ‖swarmNarrowPinchMap (phiPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv φ₁)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₁]
  have hθ₂' : ‖swarmNarrowPinchMap (thetaPinchScale ρ vf₂) (swarmPuncDiskDiffeo2D.toEquiv θ₂)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₂]
  have hφ₂' : ‖swarmNarrowPinchMap (phiPinchScale ρ vf₂) (swarmPuncDiskDiffeo2D.toEquiv φ₂)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₂]
  obtain ⟨a1, b1, c1⟩ := torusThickInv_leftInverse hθ₁' hφ₁' hn1
  obtain ⟨a2, b2, c2⟩ := torusThickInv_leftInverse hθ₂' hφ₂' hn2
  have hv_eq : normalStripMap α ρ vf₁ = normalStripMap α ρ vf₂ := by
    rw [← c1, ← c2, hst]
  have hvf_eq : vf₁ = vf₂ := normalStripMap_injOn hα hρ0 hρ
    (show |vf₁ 1| ≤ 3 / 2 from ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf₁ 1).trans hvf₁).trans (by norm_num))
    (show |vf₂ 1| ≤ 3 / 2 from ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf₂ 1).trans hvf₂).trans (by norm_num))
    hv_eq
  have hv12 : v₁ = v₂ := by
    have h := congrArg (swarmParFlipV1 sgnV1) hvf_eq
    rwa [swarmParFlipV1_involutive, swarmParFlipV1_involutive] at h
  have hθ_eq' : swarmNarrowPinchMap (thetaPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv θ₁) =
      swarmNarrowPinchMap (thetaPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv θ₂) := by
    rw [← a1, hst, a2, hvf_eq]
  have hφ_eq' : swarmNarrowPinchMap (phiPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv φ₁) =
      swarmNarrowPinchMap (phiPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv φ₂) := by
    rw [← b1, hst, b2, hvf_eq]
  have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) vf₁
  have hlamφ := phiPinchScale_bounds hρ0 (by linarith) vf₁
  have hθ12 : θ₁ = θ₂ := swarmPuncDiskDiffeo2D.toEquiv.injective
    (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2
      (show ‖swarmPuncDiskDiffeo2D.toEquiv θ₁‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hθ₁])
      (show ‖swarmPuncDiskDiffeo2D.toEquiv θ₂‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hθ₂]) hθ_eq')
  have hφ12 : φ₁ = φ₂ := swarmPuncDiskDiffeo2D.toEquiv.injective
    (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2
      (show ‖swarmPuncDiskDiffeo2D.toEquiv φ₁‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hφ₁])
      (show ‖swarmPuncDiskDiffeo2D.toEquiv φ₂‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hφ₂]) hφ_eq')
  rw [hθ12, hφ12, hv12]

/-- Exact radial norms of `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)`! -/
lemma swarmParTorusMap_norms (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    let vn := normalStripMap α ρ (swarmParFlipV1 sgnV1 v)
    ‖euc4FstCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ = 1 + (vn 0 + vn 1) / 64 ∧
    ‖euc4SndCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ = 1 + (vn 0 - vn 1) / 64 := by
  intro vn
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ hφ hv]
  have hθ' : ‖swarmNarrowPinchMap (thetaPinchScale ρ (swarmParFlipV1 sgnV1 v))
      (swarmPuncDiskDiffeo2D.toEquiv θ)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
      (swarmPuncDiskDiffeo2D.toEquiv φ)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
  have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
  rw [a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
  have hpsi := swarmPsiShift_norms (euc2ProdToEuc4
    ((1 + (vn 0 + vn 1) / 64) • (-swarmNarrowPinchMap (thetaPinchScale ρ (swarmParFlipV1 sgnV1 v))
        (swarmPuncDiskDiffeo2D.toEquiv θ)),
     (1 + (vn 0 - vn 1) / 64) • (-swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v))
        (swarmPuncDiskDiffeo2D.toEquiv φ))))
  rw [hpsi.1, hpsi.2]
  have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
  have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
  constructor
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp1.le, hθ', mul_one]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, Real.norm_of_nonneg hp2.le, hφ', mul_one]

/-- **Key Contraction & Meridian-B Disjointness Bounds**:
For `0 < α ≤ 1/200` and `0 < ρ ≤ α/8`, EVERY point `w ∈ swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D`
satisfies:
1. `sin(α - 2ρ) / 32 ≤ ‖fst w‖ - ‖snd w‖ ≤ sin(α + 2ρ) / 32` (with `sin(α - 2ρ) > 0`, so **`‖fst w‖ > ‖snd w‖`** —
   100% disjoint from `exists_swarmLiftContraction`'s neck!), AND
2. **`63 / 64 < ‖fst w‖`** (100% disjoint from `swarmModelMeridianB` at `w 1 = 0`!). -/
lemma swarmParTorusMap_norm_bounds (sgnV1 : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    let w := swarmParTorusMap sgnV1 α ρ z
    Real.sin (α - 2 * ρ) / 32 ≤ ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ∧
    ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ≤ Real.sin (α + 2 * ρ) / 32 ∧
    0 < Real.sin (α - 2 * ρ) ∧
    ‖euc4SndCLM w‖ < ‖euc4FstCLM w‖ ∧
    (63 / 64 : ℝ) < ‖euc4FstCLM w‖ := by
  rcases hz with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  obtain ⟨hn1, hn2⟩ := swarmParTorusMap_norms sgnV1 hα16 hρ0 hρ32 hθ hφ hv
  set vf := swarmParFlipV1 sgnV1 v
  set vn := normalStripMap α ρ vf
  set β := α + ρ * stripAngle (vf 1)
  have hvf1 : |vf 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1).trans (by rw [norm_swarmParFlipV1]; exact hv)
  have hsq2 : Real.sqrt 2 < 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  have hsa : |stripAngle (vf 1)| ≤ 2 := by
    have h1 := abs_stripAngle_le (vf 1)
    have h2 : Real.sqrt 2 * |vf 1| ≤ Real.sqrt 2 := mul_le_of_le_one_right (Real.sqrt_nonneg 2) hvf1
    linarith
  have hβ_lo : α - 2 * ρ ≤ β := by dsimp only [β]; nlinarith [(abs_le.mp hsa).1]
  have hβ_hi : β ≤ α + 2 * ρ := by dsimp only [β]; nlinarith [(abs_le.mp hsa).2]
  have hpi := Real.two_le_pi
  have hsin_lo : Real.sin (α - 2 * ρ) ≤ Real.sin β :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hβ_lo
  have hsin_hi : Real.sin β ≤ Real.sin (α + 2 * ρ) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hβ_hi
  have hsin_pos : 0 < Real.sin (α - 2 * ρ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hvn1_eq : vn 1 = Real.sin β := rfl
  have hdiff : ‖euc4FstCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ -
      ‖euc4SndCLM (swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v))‖ = Real.sin β / 32 := by
    rw [hn1, hn2, hvn1_eq]; ring
  have hvn_norm : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα16 hρ0 hρ32 (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn0_ge : -(1 : ℝ) ≤ vn 0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn_norm)).1
  have hvn_sum : -(1 : ℝ) < vn 0 + vn 1 := by
    rw [hvn1_eq]; linarith
  refine ⟨by rw [hdiff]; linarith, by rw [hdiff]; linarith, hsin_pos, by rw [← sub_pos, hdiff]; linarith, ?_⟩
  rw [hn1]; linarith

/-- **Pairwise Disjointness of Distinct Parallel Copies**:
If `α₁ + 2 ρ₁ < α₂ - 2 ρ₂`, the ENTIRE thickened tori (including punctures!) are disjoint! -/
lemma swarmParTorusMap_disjoint_bands (sgn₁ sgn₂ : Bool) {α₁ ρ₁ α₂ ρ₂ : ℝ}
    (hα₁0 : 0 < α₁) (hα₁ : α₁ ≤ 1 / 200) (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ α₁ / 8)
    (hα₂0 : 0 < α₂) (hα₂ : α₂ ≤ 1 / 200) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ α₂ / 8)
    (hsep : α₁ + 2 * ρ₁ < α₂ - 2 * ρ₂) :
    Disjoint (swarmParTorusMap sgn₁ α₁ ρ₁ '' swarmFullThickTorus4D)
      (swarmParTorusMap sgn₂ α₂ ρ₂ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have hb1 := swarmParTorusMap_norm_bounds sgn₁ hα₁0 hα₁ hρ₁0 hρ₁ hz₁
  have hb2 := swarmParTorusMap_norm_bounds sgn₂ hα₂0 hα₂ hρ₂0 hρ₂ hz₂
  dsimp only at hb1 hb2
  rw [← hEq] at hb1
  have hpi := Real.two_le_pi
  have hsin_lt : Real.sin (α₁ + 2 * ρ₁) < Real.sin (α₂ - 2 * ρ₂) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hsep
  linarith [hb1.2.1, hb2.1]

/-- Every point of `swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D` lies inside
`swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing` (and `Metric.ball 0 2`)! -/
lemma swarmParTorusMap_mem_stage_union_puncture (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    swarmParTorusMap sgnV1 α ρ z ∈
      swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
  rcases hz with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ hφ hv]
  set θ' := swarmNarrowPinchMap (thetaPinchScale ρ (swarmParFlipV1 sgnV1 v)) (swarmPuncDiskDiffeo2D.toEquiv θ)
  set φ' := swarmNarrowPinchMap (phiPinchScale ρ (swarmParFlipV1 sgnV1 v)) (swarmPuncDiskDiffeo2D.toEquiv φ)
  set vn := normalStripMap α ρ (swarmParFlipV1 sgnV1 v)
  have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
  let θS : BoundaryS1 := ⟨θ', mem_sphere_zero_iff_norm.mpr hθ'⟩
  let φS : BoundaryS1 := ⟨φ', mem_sphere_zero_iff_norm.mpr hφ'⟩
  let vD : ClosedD2 := ⟨vn, mem_closedBall_zero_iff.mpr hvn⟩
  by_cases h16 : (1 / 16 : ℝ) ≤ ‖θ' - torusBaseE0‖ ^ 2 + ‖φ' - torusBaseE0‖ ^ 2
  · left
    rw [swarmModelStage.thickening_eq]
    right
    refine mem_iUnion.mpr ⟨swarmModelIdx0, torusThickMap θ' φ' vn, ?_, rfl⟩
    exact ⟨((θS, φS), vD), ⟨h16, trivial⟩, rfl⟩
  · push Not at h16
    have hgt_neg1 : ∀ u : Euc 2, ‖u‖ = 1 → ‖u - torusBaseE0‖ ^ 2 < 1 / 16 → -1 < u 0 := by
      intro u hu hd
      have hcoord : |(u - torusBaseE0) 0| ≤ ‖u - torusBaseE0‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
      have hnorm : ‖u - torusBaseE0‖ < 1 / 4 := by nlinarith [norm_nonneg (u - torusBaseE0)]
      have hl := (abs_lt.mp (hcoord.trans_lt hnorm)).1
      change -(1 / 4 : ℝ) < u 0 - 1 at hl; linarith
    have hθ0 : -1 < θ' 0 := hgt_neg1 θ' hθ' (by nlinarith [sq_nonneg ‖φ' - torusBaseE0‖])
    have hφ0 : -1 < φ' 0 := hgt_neg1 φ' hφ' (by nlinarith [sq_nonneg ‖θ' - torusBaseE0‖])
    let q : Euc 2 := WithLp.toLp 2 ![chordInv θ', chordInv φ']
    have hchord_sq : ∀ u : Euc 2, ‖u‖ = 1 → -1 < u 0 → chordInv u ^ 2 = ‖u - torusBaseE0‖ ^ 2 := by
      intro u hu h0
      have hunit := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at hunit
      simp only [Real.norm_eq_abs, sq_abs] at hunit
      have hPos : 0 < (1 + u 0) / 2 := by linarith
      have hu1 : u 1 ^ 2 = (1 - u 0) * (1 + u 0) := by nlinarith
      rw [chordInv, div_pow, Real.sq_sqrt hPos.le, hu1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.norm_eq_abs, sq_abs]
      have hDiv : (1 - u 0) * (1 + u 0) / ((1 + u 0) / 2) = 2 * (1 - u 0) := by
        field_simp [show 1 + u 0 ≠ 0 by linarith]
      rw [hDiv]; nlinarith
    have hq_sq : ‖q‖ ^ 2 = ‖θ' - torusBaseE0‖ ^ 2 + ‖φ' - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [hchord_sq θ' hθ' hθ0, hchord_sq φ' hφ' hφ0]
    have hchord_inv : chordS1 (q 0) = θ' ∧ chordS1 (q 1) = φ' := by
      constructor
      · change chordS1 (chordInv θ') = θ'; exact chordS1_chordInv hθ' hθ0
      · change chordS1 (chordInv φ') = φ'; exact chordS1_chordInv hφ' hφ0
    by_cases h4096 : (1 / 4096 : ℝ) ≤ ‖q‖ ^ 2
    · -- In the annular base `a4RawBaseMap`: `u = inversion 0 (1/8) q` has `1/16 ≤ ‖u‖ ≤ 1`!
      left
      rw [swarmModelStage.thickening_eq]
      left
      let u : Euc 2 := EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) q
      have hq_pos : 0 < ‖q‖ := by nlinarith [norm_nonneg q]
      have hq_ge : 1 / 64 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
      have hq_lt : ‖q‖ < 1 / 4 := by nlinarith [norm_nonneg q]
      have hu_norm : ‖u‖ = (1 / 64 : ℝ) / ‖q‖ := by
        have h := EuclideanGeometry.dist_inversion_center (0 : Euc 2) q (1 / 8 : ℝ)
        rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
        exact h
      have hu_le1 : ‖u‖ ≤ 1 := by rw [hu_norm, div_le_one hq_pos]; exact hq_ge
      have hu_ge16 : 1 / 16 ≤ ‖u‖ := by
        rw [hu_norm, le_div_iff₀ hq_pos]; linarith
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le1⟩, vD)
      have hp_punc : p ∈ puncturedDiscBase swarmModelStage.toThickened.genus swarmModelStage.genus_pos := by
        intro j
        have hj0 : j.1 = 0 := by have h := j.2; change j.1 < 1 at h; omega
        have hrad : punctureRadius swarmModelStage.toThickened.genus = 1 / 16 := by
          unfold punctureRadius; rw [swarmModelStage_genus]; norm_num
        have hctr : punctureCenter swarmModelStage.toThickened.genus j = 0 := by
          ext i; fin_cases i
          · change -(1 / 8 : ℝ) + (2 * (j.1 : ℝ) + 1) / (8 * (swarmModelStage.toThickened.genus : ℝ)) = 0
            rw [hj0, swarmModelStage_genus]; norm_num
          · rfl
        change punctureRadius swarmModelStage.toThickened.genus ≤
          ‖u - punctureCenter swarmModelStage.toThickened.genus j‖
        rw [hrad, hctr, sub_zero]; linarith
      refine ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, ?_⟩
      change swarmPsiShift (a4CliffordTwist (a4RawBaseMap (handleToEuc4 p))) = _
      have hbase_eq : a4RawBaseMap (handleToEuc4 p) = torusThickMap θ' φ' vn := by
        change torusChordMap (euc2ProdToEuc4
          (EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) (euc4FstCLM (handleToEuc4 p)),
           euc4SndCLM (handleToEuc4 p))) = _
        have hf : euc4FstCLM (handleToEuc4 p) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, vn))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs : euc4SndCLM (handleToEuc4 p) = vn := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, vn))).2 = vn; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf, hs]
        have hinv_u : EuclideanGeometry.inversion (0 : Euc 2) (1 / 8) u = q :=
          EuclideanGeometry.inversion_inversion _ (by norm_num : (1 / 8 : ℝ) ≠ 0) q
        rw [hinv_u]
        unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hchord_inv.1, hchord_inv.2]
      rw [hbase_eq]
    · -- In `swarmModelPuncture`: `u = 64 • q` has `‖u‖ ≤ 1`!
      push Not at h4096
      right
      have hq_le : ‖q‖ ≤ 1 / 64 := by nlinarith [norm_nonneg q]
      let u : ClosedD2 := ⟨(64 : ℝ) • q, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
        linarith⟩
      refine ⟨(u, vD), ?_⟩
      rw [← swarmModelPuncture.extMap_eq]
      have hext : swarmModelPuncture.extMap (handleToEuc4 (u, vD)) =
          swarmModelPunctureExt (handleToEuc4 (u, vD)) := rfl
      have ha4ext : a4ModelPuncture.framing (u, vD) = a4ModelPunctureExt (handleToEuc4 (u, vD)) := rfl
      rw [hext, swarmModelPunctureExt_eq_a4 (u, vD), ha4ext, a4ModelPunctureExt_eq_twist (u, vD)]
      congr 2
      have h64 : (1 / 64 : ℝ) • (u : Euc 2) = q := by
        change (1 / 64 : ℝ) • ((64 : ℝ) • q) = q; rw [smul_smul]; norm_num
      rw [h64]
      unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hchord_inv.1, hchord_inv.2]
      rfl

/-- **Puncture Center & `ModelWhitneyQuarter` Localization**:
1. At `(θ, φ) = (torusBaseE0, torusBaseE0)`, `swarmParTorusMap sgnV1 α ρ` lands IN `DiffTop.ModelWhitneyQuarter`
   at `(1 + (vn 0 + vn 1)/64, 0, 1 + (vn 0 - vn 1)/64, 0)` (in particular at `v = 0`:
   `(1 + sin α / 64, 0, 1 - sin α / 64, 0)`!).
2. For ALL `(θ, φ) ≠ (torusBaseE0, torusBaseE0)` (hence ALL of `modelPuncturedTorus4D`!),
   `swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) ∉ DiffTop.ModelWhitneyQuarter`! -/
lemma swarmParTorusMap_mem_whitneyQuarter_iff (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) ∈ DiffTop.ModelWhitneyQuarter ↔
      θ = torusBaseE0 ∧ φ = torusBaseE0 := by
  set vf := swarmParFlipV1 sgnV1 v
  set vn := normalStripMap α ρ vf
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
  have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
  have hp1 : 0 < 1 + (vn 0 + vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).1]
  have hp2 : 0 < 1 + (vn 0 - vn 1) / 64 := by linarith [(abs_le.mp hvn0).1, (abs_le.mp hvn1).2]
  set θ' := swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ)
  set φ' := swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ)
  have hθ' : ‖θ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ]
  have hφ' : ‖φ'‖ = 1 := by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ]
  have hval : swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) =
      euc2ProdToEuc4
        ((1 + (vn 0 + vn 1) / 64) • swarmAngleShift2D (-θ'),
         (1 + (vn 0 - vn 1) / 64) • swarmAngleShift2D (-φ')) := by
    unfold swarmParTorusMap
    rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ hφ hv,
      a4CliffordTwist_torusThickMap hθ' hφ' (by linarith) (by linarith)]
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2]
  have hbase_img : ∀ lam : ℝ, swarmAngleShift2D (-(swarmNarrowPinchMap lam
      (swarmPuncDiskDiffeo2D.toEquiv torusBaseE0))) = torusBaseE0 := fun lam => by
    have h1 := swarmNarrowPinchMap_eq_id_on_punc_image lam (t := 0) (by norm_num)
    rw [rotAngle2D_zero] at h1
    rw [h1, swarmPuncDiskDiffeo2D_baseE0]
    have hneg : -(rotAngle2D swarmParBeta torusBaseE0) = rotAngle2D swarmParZeroAngle torusBaseE0 := by
      unfold swarmParBeta
      rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
    rw [hneg, swarmAngleShift2D_rotBase, swarmShiftAngle_swarmParZeroAngle, rotAngle2D_zero]
  constructor
  · intro hW
    rw [hval] at hW
    have hunit_e0 : ∀ u : Euc 2, ‖u‖ = 1 → ∀ r : ℝ, 0 < r →
        0 ≤ (r • u) 0 → (r • u) 1 = 0 → u = torusBaseE0 := by
      intro u hu r hr h0 h1
      have hu1 : u 1 = 0 := (mul_eq_zero.mp (by simpa [PiLp.smul_apply] using h1)).resolve_left hr.ne'
      have hu0_nn : 0 ≤ u 0 := nonneg_of_mul_nonneg_right (by simpa [PiLp.smul_apply] using h0) hr
      have hsq := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu, hu1] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      have hu0 : u 0 = 1 := by nlinarith
      ext i; fin_cases i <;> simp [torusBaseE0, hu0, hu1]
    have hs1 : swarmAngleShift2D (-θ') = torusBaseE0 :=
      hunit_e0 _ (by rw [norm_swarmAngleShift2D, norm_neg, hθ']) _ hp1 hW.1 hW.2.1
    have hs2 : swarmAngleShift2D (-φ') = torusBaseE0 :=
      hunit_e0 _ (by rw [norm_swarmAngleShift2D, norm_neg, hφ']) _ hp2 hW.2.2.1 hW.2.2.2
    have hshift_inj : ∀ a b : Euc 2, ‖a‖ = 1 → ‖b‖ = 1 →
        swarmAngleShift2D a = swarmAngleShift2D b → a = b := fun a b ha hb h => by
      have ha' : euc2ProdToEuc4 (a, torusBaseE0) ∈ a4TorusAnnulusDom := by
        have h1 : ‖euc4FstCLM (euc2ProdToEuc4 (a, torusBaseE0))‖ = 1 := by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (a, torusBaseE0))).1‖ = 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ha
        have h2 : ‖euc4SndCLM (euc2ProdToEuc4 (a, torusBaseE0))‖ = 1 := by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (a, torusBaseE0))).2‖ = 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact norm_torusBaseE0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hb' : euc2ProdToEuc4 (b, torusBaseE0) ∈ a4TorusAnnulusDom := by
        have h1 : ‖euc4FstCLM (euc2ProdToEuc4 (b, torusBaseE0))‖ = 1 := by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (b, torusBaseE0))).1‖ = 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hb
        have h2 : ‖euc4SndCLM (euc2ProdToEuc4 (b, torusBaseE0))‖ = 1 := by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (b, torusBaseE0))).2‖ = 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact norm_torusBaseE0
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hpsi : swarmPsiShift (euc2ProdToEuc4 (a, torusBaseE0)) =
          swarmPsiShift (euc2ProdToEuc4 (b, torusBaseE0)) := by
        unfold swarmPsiShift
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, h]
      have heq := swarmPsiShift_injOn ha' hb' hpsi
      have hfst := congrArg (fun z => (euc4ToEuc2Prod z).1) heq
      simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hfst
    have hθ'_eq : θ' = swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv torusBaseE0) :=
      neg_inj.mp (hshift_inj (-θ') _ (by rw [norm_neg, hθ'])
        (by rw [norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0])
        (hs1.trans (hbase_img _).symm))
    have hφ'_eq : φ' = swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv torusBaseE0) :=
      neg_inj.mp (hshift_inj (-φ') _ (by rw [norm_neg, hφ'])
        (by rw [norm_neg, norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0])
        (hs2.trans (hbase_img _).symm))
    have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) vf
    have hlamφ := phiPinchScale_bounds hρ0 (by linarith) vf
    constructor
    · exact swarmPuncDiskDiffeo2D.toEquiv.injective
        (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2
          (show ‖swarmPuncDiskDiffeo2D.toEquiv θ‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hθ])
          (show ‖swarmPuncDiskDiffeo2D.toEquiv torusBaseE0‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]) hθ'_eq)
    · exact swarmPuncDiskDiffeo2D.toEquiv.injective
        (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2
          (show ‖swarmPuncDiskDiffeo2D.toEquiv φ‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hφ])
          (show ‖swarmPuncDiskDiffeo2D.toEquiv torusBaseE0‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, norm_torusBaseE0]) hφ'_eq)
  · rintro ⟨rfl, rfl⟩
    rw [hval, hbase_img, hbase_img]
    exact ⟨by simp [euc2ProdToEuc4, torusBaseE0, hp1.le], by simp [euc2ProdToEuc4, torusBaseE0],
           by simp [euc2ProdToEuc4, torusBaseE0, hp2.le], by simp [euc2ProdToEuc4, torusBaseE0]⟩

set_option maxHeartbeats 1600000 in
lemma swarmParTorusMap_disjoint_whitneyQuarter (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Disjoint (swarmParTorusMap sgnV1 α ρ '' modelPuncturedTorus4D) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  intro x hx hW
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨p, hp, hpy⟩ := hy
  obtain ⟨⟨θ, φ⟩, v⟩ := p
  have hq : ((θ, φ) : BoundaryS1 × BoundaryS1) ∈ torusPunctured2D := hp.1
  have hvy : torusThickMap θ.1 φ.1 v.1 = y := hpy
  rw [← hyx, ← hvy] at hW
  have h12 := (swarmParTorusMap_mem_whitneyQuarter_iff sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (mem_closedBall_zero_iff.mp v.2)).mp hW
  have h1 := h12.1
  have h2 := h12.2
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hq
  rw [h1, h2, sub_self, norm_zero] at hq
  norm_num at hq

lemma swarmParTorusMap_puncture_center (sgnV1 : Bool) {α ρ : ℝ}
    (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32) :
    swarmParTorusMap sgnV1 α ρ (torusThickMap torusBaseE0 torusBaseE0 0) =
      WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := by
  have hvf : swarmParFlipV1 sgnV1 0 = 0 := by cases sgnV1 <;> (ext i; fin_cases i <;> simp [swarmParFlipV1])
  have hvn : normalStripMap α ρ 0 = WithLp.toLp 2 ![0, Real.sin α] := by
    unfold normalStripMap
    have h0 : stripAngle 0 = 0 := by unfold stripAngle; simp
    ext i; fin_cases i <;> simp [h0]
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick sgnV1 α ρ norm_torusBaseE0 norm_torusBaseE0 (by simp), hvf, hvn]
  have hbase_id : ∀ lam : ℝ, swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv torusBaseE0) =
      rotAngle2D swarmParBeta torusBaseE0 := fun lam => by
    have h1 := swarmNarrowPinchMap_eq_id_on_punc_image lam (t := (0 : ℝ)) (by norm_num)
    rw [rotAngle2D_zero] at h1
    rw [h1, swarmPuncDiskDiffeo2D_baseE0]
  rw [hbase_id, hbase_id]
  have hrot1 : ‖rotAngle2D swarmParBeta torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hsin_lt : |Real.sin α| < 2 := (Real.abs_sin_le_one α).trans_lt (by norm_num)
  rw [a4CliffordTwist_torusThickMap hrot1 hrot1 (by simp) (by simpa using hsin_lt)]
  have hneg : -(rotAngle2D swarmParBeta torusBaseE0) = rotAngle2D swarmParZeroAngle torusBaseE0 := by
    unfold swarmParBeta; rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
    ext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add]
  have hp1 : 0 < 1 + (0 + Real.sin α) / 64 := by linarith [(abs_le.mp (Real.abs_sin_le_one α)).1]
  have hp2 : 0 < 1 + (0 - Real.sin α) / 64 := by linarith [(abs_le.mp (Real.abs_sin_le_one α)).2]
  unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one, hneg]
  rw [swarmAngleShift2D_smul_pos hp1, swarmAngleShift2D_smul_pos hp2,
    swarmAngleShift2D_rotBase, swarmShiftAngle_swarmParZeroAngle, rotAngle2D_zero]
  ext i; fin_cases i <;> (simp [euc2ProdToEuc4, torusBaseE0]; try ring)

end ParallelTorusModel

/-! ## Section 4: Parallel Sub-Caps `SmoothCap4D.swarmParSubCap` Matching `basisA`/`basisB` -/

section ParallelSubCap

/-- Boundary reparameterization `(u, w) ↦ (swarmPuncDiskDiffeo2D u, (ρ * w 0, offset + sgn * ρ * w 1))`
for `|offset| ≤ 1/2`, `0 < ρ ≤ 1/32`! -/
def swarmParAttachingCoord (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (p : attachingRegion) :
    attachingRegion :=
  ⟨(⟨swarmPuncDiskDiffeo2D.toEquiv p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D, mem_sphere_zero_iff_norm.mp p.2]⟩,
    ⟨WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0, offset + (if sgnV1 then -ρ else ρ) * (p.1.2 : Euc 2) 1], by
      rw [mem_closedBall_zero_iff]
      have hw := mem_closedBall_zero_iff.mp p.1.2.2
      have hw0 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hw
      have hw1 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw
      have hsq : ‖(WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0,
          offset + (if sgnV1 then -ρ else ρ) * (p.1.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h1 : (ρ * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (p.1.2.1 0), (sq_le_one_iff_abs_le_one _).mpr hw0]
        have h2 : |offset + (if sgnV1 then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have hsgn : |if sgnV1 then -ρ else ρ| = ρ := by cases sgnV1 <;> simp [abs_of_pos hρ0]
          rw [hsgn]; nlinarith
        have h2sq : (offset + (if sgnV1 then -ρ else ρ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ (1 / 2 + 1 / 32 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (p.1.2 : Euc 2) 0,
        offset + (if sgnV1 then -ρ else ρ) * (p.1.2 : Euc 2) 1] : Euc 2)]⟩),
   mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp p.2)⟩

/-- Exact `basisA` boundary identity for `swarmParTorusMap sgnV1 α ρ`:
`swarmParTorusMap sgnV1 α ρ (torusBasisAMap p) = (swarmModelStage.toThickened.basisA 0).map (swarmParAttachingCoord sgnV1 (8*α) ρ p)`! -/
lemma swarmParTorusMap_basisA (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (p : attachingRegion) :
    swarmParTorusMap sgnV1 α ρ (torusBasisAMap p) =
      (swarmModelStage.toThickened.basisA swarmModelIdx0).map
        (swarmParAttachingCoord sgnV1 (show |8 * α| ≤ 1 / 2 by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith) hρ0 hρ p) := by
  change swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ (torusBasisAMap p))) =
    swarmPsiShift (a4CliffordTwist (torusBasisAMap _))
  congr 2
  unfold torusBasisAMap
  have hθ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ hφ hv]
  have hw := mem_closedBall_zero_iff.mp p.1.2.2
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hw]
  have hw1 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw]
  have hv0_ge : (1 / 2 : ℝ) ≤ (swarmParFlipV1 sgnV1 (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)) 0 := by
    rw [swarmParFlipV1_apply0, rotAngle2D_torusBaseE0]
    simp only [Matrix.cons_val_zero]
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
    linarith
  rw [thetaPinchScale_eq_one (by linarith), phiPinchScale_eq_rho hv0_ge,
    swarmNarrowPinchMap_one,
    swarmPuncDiskDiffeo2D_eq_id_near_anti (by linarith),
    swarmNarrowPinchMap_rotAntiE0 ρ hw0,
    swarmParFlipV1_rotBaseE0]
  have hflip1 : |if sgnV1 then -((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) else (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4 := by
    cases sgnV1
    · change |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4; linarith
    · change |-((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)| ≤ 1 / 4; rw [abs_neg]; linarith
  rw [normalStripMap_rotBaseE0 α ρ hflip1]
  unfold swarmParAttachingCoord
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · congr 1; ring
  · congr 1; cases sgnV1 <;> simp <;> ring

/-- Exact `basisB` boundary identity for `swarmParTorusMap sgnV1 α ρ`:
`swarmParTorusMap sgnV1 α ρ (torusBasisBMap p) = (swarmModelStage.toThickened.basisB 0).map (swarmParAttachingCoord sgnV1 (-8*α) ρ p)`! -/
lemma swarmParTorusMap_basisB (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (p : attachingRegion) :
    swarmParTorusMap sgnV1 α ρ (torusBasisBMap p) =
      (swarmModelStage.toThickened.basisB swarmModelIdx0).map
        (swarmParAttachingCoord sgnV1 (show |-(8 * α)| ≤ 1 / 2 by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith) hρ0 hρ p) := by
  change swarmPsiShift (a4CliffordTwist (swarmParStrip4D sgnV1 α ρ (torusBasisBMap p))) =
    swarmPsiShift (a4CliffordTwist (torusBasisBMap _))
  congr 2
  unfold torusBasisBMap
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ ≤ 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ hφ hv]
  have hw := mem_closedBall_zero_iff.mp p.1.2.2
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans hw]
  have hw1 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans hw]
  have hv0_le : (swarmParFlipV1 sgnV1 (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)) 0 ≤ -(1 / 2 : ℝ) := by
    rw [swarmParFlipV1_apply0, rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero]
    have h := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
    linarith
  rw [thetaPinchScale_eq_rho hv0_le, phiPinchScale_eq_one (by linarith),
    swarmNarrowPinchMap_one,
    swarmPuncDiskDiffeo2D_eq_id_near_anti (by linarith),
    swarmNarrowPinchMap_rotAntiE0 ρ hw0,
    swarmParFlipV1_rotAntiE0]
  have hflip1 : |if sgnV1 then -((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) else (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4 := by
    cases sgnV1
    · change |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 1| ≤ 1 / 4; linarith
    · change |-((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)| ≤ 1 / 4; rw [abs_neg]; linarith
  rw [normalStripMap_rotAntiE0 α ρ hflip1]
  unfold swarmParAttachingCoord
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · congr 1; ring
  · congr 1; cases sgnV1 <;> simp <;> ring

/-- Restricted `FramedDiskBoundary` along `swarmParAttachingCoord`. -/
def FramedDiskBoundary.swarmParSubDisc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) : FramedDiskBoundary M K where
  map := b.map ∘ swarmParAttachingCoord sgnV1 hoff hρ0 hρ
  isEmbedding := by
    have : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hcl : IsClosed attachingRegion :=
        (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    have hcont : Continuous (swarmParAttachingCoord sgnV1 hoff hρ0 hρ) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact Continuous.subtype_mk (swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _
      · refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _
        have hv : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        fin_cases i
        · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)
        · exact continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
    have hinj : Function.Injective (swarmParAttachingCoord sgnV1 hoff hρ0 hρ) := by
      intro p q hEq
      have hu : swarmPuncDiskDiffeo2D.toEquiv p.1.1.1 = swarmPuncDiskDiffeo2D.toEquiv q.1.1.1 :=
        congrArg (fun r : attachingRegion => (r.1.1 : Euc 2)) hEq
      have hu' : p.1.1 = q.1.1 := Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hu)
      have hw := congrArg (fun r : attachingRegion => (r.1.2 : Euc 2)) hEq
      have hw0 : (p.1.2 : Euc 2) 0 = (q.1.2 : Euc 2) 0 := by
        have h := congrArg (fun v : Euc 2 => v 0) hw
        simp only [swarmParAttachingCoord, Matrix.cons_val_zero] at h
        exact mul_left_cancel₀ hρ0.ne' h
      have hw1 : (p.1.2 : Euc 2) 1 = (q.1.2 : Euc 2) 1 := by
        have h := congrArg (fun v : Euc 2 => v 1) hw
        simp only [swarmParAttachingCoord, Matrix.cons_val_one] at h
        have hne : (if sgnV1 then -ρ else ρ) ≠ 0 := by cases sgnV1 <;> simp [hρ0.ne']
        exact mul_left_cancel₀ hne (add_left_cancel h)
      exact Subtype.ext (Prod.ext hu' (Subtype.ext (by ext i; fin_cases i <;> assumption)))
    exact b.isEmbedding.comp (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _)

/-- **Parallel Sub-Cap `SmoothCap4D.swarmParSubCap`**:
Restricts ANY `C : SmoothCap4D b` to `b.swarmParSubDisc sgnV1 hoff hρ0 hρ` via
`(u, w) ↦ (swarmPuncDiskDiffeo2D u, (ρ * w 0, offset + sgn * ρ * w 1))`!
- `Set.range ⊆ Set.range C.disc.framing`
- On `‖u‖ ≤ 1/2`, `u` is FIXED IDENTICALLY (`swarmPuncDiskDiffeo2D u = u`), so the core is a
  PURE parallel normal offset `u ↦ C.disc.extMap (u, (0, offset))`! -/
def SmoothCap4D.swarmParSubCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    SmoothCap4D (b.swarmParSubDisc sgnV1 hoff hρ0 hρ) := by
  let sgnρ : ℝ := if sgnV1 then -ρ else ρ
  have hsgnρ_ne : sgnρ ≠ 0 := by dsimp only [sgnρ]; cases sgnV1 <;> simp [hρ0.ne']
  let A : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv p.1,
      WithLp.toLp 2 ![ρ * p.2 0, offset + sgnρ * p.2 1])
  let Ainv : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv.symm p.1,
      WithLp.toLp 2 ![ρ⁻¹ * p.2 0, sgnρ⁻¹ * (p.2 1 - offset)])
  have hA_cd : ContDiff ℝ ∞ A := by
    have hp1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![ρ * (euc4ToEuc2Prod z).2 0, offset + sgnρ * (euc4ToEuc2Prod z).2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)
      · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2))
    exact contDiff_euc2ProdToEuc4.comp
      ((swarmPuncDiskDiffeo2D.contDiff_toFun.comp hp1).prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
  have hAinv_cd : ContDiff ℝ ∞ Ainv := by
    have hp1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
        ![ρ⁻¹ * (euc4ToEuc2Prod z).2 0, sgnρ⁻¹ * ((euc4ToEuc2Prod z).2 1 - offset)] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hp2)
      · exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hp2).sub contDiff_const)
    exact contDiff_euc2ProdToEuc4.comp
      ((swarmPuncDiskDiffeo2D.contDiff_invFun.comp hp1).prodMk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi))
  have hA_left : ∀ z : Euc4, Ainv (A z) = z := fun z => by
    unfold Ainv A; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, Equiv.symm_apply_apply]
    have hv : (WithLp.toLp 2 ![ρ⁻¹ * (WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0,
        offset + sgnρ * (euc4ToEuc2Prod z).2 1] : Euc 2) 0,
        sgnρ⁻¹ * ((WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0,
        offset + sgnρ * (euc4ToEuc2Prod z).2 1] : Euc 2) 1 - offset)] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [hρ0.ne', hsgnρ_ne]
    rw [hv]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hA_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ A z) := fun z => by
    have hfd : (fderiv ℝ Ainv (A z)).comp (fderiv ℝ A z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hAinv_cd.differentiable (by simp) _) (hA_cd.differentiable (by simp) _),
        show Ainv ∘ A = id from funext hA_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ A z) := fun x y h => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
      calc x = fderiv ℝ Ainv (A z) (fderiv ℝ A z x) := by simpa using hx.symm
        _ = fderiv ℝ Ainv (A z) (fderiv ℝ A z y) := by rw [h]
        _ = y := by simpa using hy
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH : StandardHandle → StandardHandle := fun p =>
    (⟨swarmPuncDiskDiffeo2D.toEquiv p.1.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
        exact mem_closedBall_zero_iff.mp p.1.2⟩,
     ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, offset + sgnρ * (p.2 : Euc 2) 1], by
        rw [mem_closedBall_zero_iff]
        have hw := mem_closedBall_zero_iff.mp p.2.2
        have hw0 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans hw
        have hw1 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans hw
        have hsq : ‖(WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, offset + sgnρ * (p.2 : Euc 2) 1] : Euc 2)‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have h1 : (ρ * (p.2 : Euc 2) 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg (p.2.1 0), (sq_le_one_iff_abs_le_one _).mpr hw0]
          have h2 : |offset + sgnρ * (p.2 : Euc 2) 1| ≤ 1 / 2 + 1 / 32 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, show |sgnρ| = ρ by dsimp only [sgnρ]; cases sgnV1 <;> simp [abs_of_pos hρ0]]; nlinarith
          have h2sq : (offset + sgnρ * (p.2 : Euc 2) 1) ^ 2 ≤ (1 / 2 + 1 / 32 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * (p.2 : Euc 2) 0, offset + sgnρ * (p.2 : Euc 2) 1] : Euc 2)]⟩)
  have hmapH_eq : ∀ p : StandardHandle, A (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    unfold A mapH handleToEuc4; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    refine Continuous.prodMk
      (Continuous.subtype_mk (swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp
        (continuous_subtype_val.comp continuous_fst)) _)
      (Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)) _)
    have hv : Continuous (fun p : StandardHandle => (p.2 : Euc 2)) := continuous_subtype_val.comp continuous_snd
    fin_cases i
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv)
    · exact continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))
  have hmapH_inj : Function.Injective mapH := fun p q h => by
    have h1 := congrArg (fun x => Ainv (handleToEuc4 x)) h
    rw [← hmapH_eq, ← hmapH_eq, hA_left, hA_left] at h1
    exact isEmbedding_handleToEuc4.injective h1
  let D : CInfFramedDisc (b.swarmParSubDisc sgnV1 hoff hρ0 hρ) :=
    { framing := ⟨C.disc.framing ∘ mapH, C.disc.framing.continuous.comp hmapH_cont⟩
      agrees_boundary := fun p => by
        change C.disc.framing (mapH p.1) = b.map (swarmParAttachingCoord sgnV1 hoff hρ0 hρ p)
        exact C.disc.agrees_boundary (swarmParAttachingCoord sgnV1 hoff hρ0 hρ p)
      disjoint_K := C.disc.disjoint_K.mono_left (Set.range_comp_subset_range mapH C.disc.framing)
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := C.disc.locally_injective (mapH p)
        exact ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hU,
          fun x hx y hy hEq => hmapH_inj (hU_inj hx hy hEq)⟩
      extMap := C.disc.extMap ∘ A
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hA_cd.contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (A (handleToEuc4 p)) = C.disc.framing (mapH p)
        rw [hmapH_eq, C.disc.extMap_eq] }
  have hD_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)) := fun p => by
    let e := chartAt Euc4 (C.disc.extMap (handleToEuc4 (mapH p)))
    have he_eq : chartAt Euc4 (D.extMap (handleToEuc4 p)) = e := by
      dsimp only [D, e]; rw [Function.comp_apply, hmapH_eq]
    rw [he_eq]
    have h1_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (A (handleToEuc4 p)) := by
      rw [hmapH_eq]
      exact contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (handleToEuc4 (mapH p))
          C.disc.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ A) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (h1_cd.differentiableAt (by simp)) (hA_cd.differentiable (by simp) _), hmapH_eq]
    exact (C.bij_fderiv (mapH p)).comp (hA_bij (handleToEuc4 p))
  exact
    { disc := D
      bij_fderiv := hD_bij
      open_disj_bdy := C.open_disj_bdy.mono
        (by
          rintro _ ⟨p, hp, rfl⟩
          refine ⟨mapH p, ?_, rfl⟩
          change swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∈ OpenD2
          rw [mem_ball_zero_iff, norm_swarmPuncDiskDiffeo2D]
          exact mem_ball_zero_iff.mp hp)
        (Set.range_comp_subset_range (swarmParAttachingCoord sgnV1 hoff hρ0 hρ) b.map) }

lemma SmoothCap4D.swarmParSubCap_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Set.range (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma SmoothCap4D.swarmParSubCap_open_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  unfold SmoothCap4D.swarmParSubCap; dsimp only
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨_, ?_, rfl⟩
  change swarmPuncDiskDiffeo2D.toEquiv p.1.1 ∈ OpenD2
  rw [mem_ball_zero_iff, norm_swarmPuncDiskDiffeo2D]
  exact mem_ball_zero_iff.mp hp

/-- On `‖u‖ ≤ 1/2`, `swarmParSubCap` fixes `u` identically and applies the pure normal offset! -/
lemma SmoothCap4D.swarmParSubCap_extMap_central
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {u w : Euc 2} (hu : ‖u‖ ≤ 1 / 2) :
    (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.extMap (euc2ProdToEuc4 (u, w)) =
      C.disc.extMap (euc2ProdToEuc4 (u,
        WithLp.toLp 2 ![ρ * w 0, offset + (if sgnV1 then -ρ else ρ) * w 1])) := by
  unfold SmoothCap4D.swarmParSubCap; dsimp only [Function.comp_apply]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmPuncDiskDiffeo2D_eq_id_of_norm_le hu]

/-- Core formula on `‖u‖ ≤ 1/2`: PURE normal offset `(0, offset)` with ZERO change to `u`! -/
lemma SmoothCap4D.swarmParSubCap_core_central
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
    (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {u : ClosedD2} (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
    (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.core u =
      C.disc.extMap (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![0, offset])) := by
  change (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [← (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.extMap_eq]
  change (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.extMap (euc2ProdToEuc4 (u.1, 0)) = _
  rw [C.swarmParSubCap_extMap_central sgnV1 hoff hρ0 hρ hu]
  apply congrArg C.disc.extMap
  apply congrArg euc2ProdToEuc4
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp

end ParallelSubCap

end Poincare4DModern.Core
