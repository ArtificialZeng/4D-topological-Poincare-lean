import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# SwBBPush Module 03: Universal 4D Local Normal-Bundle Re-Framing (`SmoothCap4D b` → Exact Local Chart)

Directly discharges the normal-bundle alignment seam highlighted by `GPT-V3B-37` (`#276`):
given ANY smooth cap `C : SmoothCap4D b` whose **2D core** agrees on a small ball `ball c R_out`
with the 2D core of a regular 4D chart `F_wall : Euc4 → M` (such as `SwCaseAAlt_05` / `SwBBPush_02`'s
real-chart `signedWallFrame`), constructs a new **`C' : SmoothCap4D b`** with:
1. the **EXACT SAME boundary `b`** and **EXACT SAME 2D core `C'.disc.core = C.disc.core`**;
2. **POINTWISE 4D normal alignment** on `closedBall c D × ClosedD2`:
   `∀ u ∈ closedBall c D, ∀ v : ClosedD2, C'.disc.framing (u, v) = F_wall (u, (sgn_n * ε • v 0, ε • v 1))`;
3. **radial normal scaling outside `ball c R_mid`** (`C'.disc.framing (u, v) = C.disc.framing (u, ρ(u) • v)`
   with `ε ≤ ρ(u) ≤ 1` and `ρ(u) = 1` on `{R_bdy ≤ ‖u‖}`), preserving ALL exterior fiberwise
   wall-avoidance (including `{3/4 ≤ ‖u‖ < 1}` and all other crossing patches) verbatim;
4. **automatic blending-collar wall clearance** on `closedBall c R_mid \ ball c D` against any
   closed `wall : Set M` disjoint from `C.disc.core '' (closedBall c R_mid \ ball c D)`.

Built via:
- Section 1: Explicit 2×2 `GL⁺(2, ℝ)` `C^∞` polar-decomposition path `swBBPush03PolarMat`
  (`M(0, u) = A(u)`, `M(1, u) = I₂`, `det > 0` everywhere, zero eigenvalues/branch cuts);
- Section 2: Openness of `{z ∈ U | Function.Bijective (fderiv ℝ f z)}` on `Euc4`;
- Section 3: Unscaled tubular linearization + polar alignment `swBBPush03_local_reframe_euc4`;
- Section 4: Two-open-set global `ContMDiff` gluing into `SmoothCap4D b`
  (`swBBPush03_reframe_smoothCap_to_localChart`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 800000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Explicit `C^∞` `GL⁺(2, ℝ)` Polar Path & Smooth Radial Cutoffs -/

section PolarPath2D

/-- Smooth radial cutoff equal to `1` for `r ≤ a` and `0` for `r ≥ b` (`0 < a < b`). -/
def swBBPush03RadCut (a b : ℝ) (u : Euc 2) : ℝ :=
  1 - Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

lemma swBBPush03RadCut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (swBBPush03RadCut a b) := by
  unfold swBBPush03RadCut
  have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _))

lemma swBBPush03RadCut_bounds (a b : ℝ) (u : Euc 2) :
    0 ≤ swBBPush03RadCut a b u ∧ swBBPush03RadCut a b u ≤ 1 := by
  unfold swBBPush03RadCut
  exact ⟨by linarith [Real.smoothTransition.le_one ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))],
    by linarith [Real.smoothTransition.nonneg ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))]⟩

lemma swBBPush03RadCut_one_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : ‖u‖ ≤ a) :
    swBBPush03RadCut a b u = 1 := by
  unfold swBBPush03RadCut
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hle : (‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma swBBPush03RadCut_zero_of_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : b ≤ ‖u‖) :
    swBBPush03RadCut a b u = 0 := by
  unfold swBBPush03RadCut
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hge : 1 ≤ (‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) :=
    (one_le_div hden).mpr (by nlinarith [norm_nonneg u])
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Apply a 2×2 matrix `(Fin 2 → Fin 2 → ℝ)` to `w : Euc 2`. -/
def swBBPush03MatApply (M : Fin 2 → Fin 2 → ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![M 0 0 * w 0 + M 0 1 * w 1, M 1 0 * w 0 + M 1 1 * w 1]

/-- Determinant of a 2×2 matrix. -/
def swBBPush03Det2 (M : Fin 2 → Fin 2 → ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

lemma swBBPush03_matApply_bijective_of_det_ne_zero {M : Fin 2 → Fin 2 → ℝ}
    (hdet : swBBPush03Det2 M ≠ 0) : Function.Bijective (swBBPush03MatApply M) := by
  set d := swBBPush03Det2 M
  have hd0 : d ≠ 0 := hdet
  let Minv : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i, j with
    | 0, 0 => M 1 1 / d
    | 0, 1 => -M 0 1 / d
    | 1, 0 => -M 1 0 / d
    | 1, 1 => M 0 0 / d
  have hl : ∀ w : Euc 2, swBBPush03MatApply Minv (swBBPush03MatApply M w) = w := fun w => by
    ext i
    fin_cases i
    · change (M 1 1 / d) * (M 0 0 * w 0 + M 0 1 * w 1) +
          (-M 0 1 / d) * (M 1 0 * w 0 + M 1 1 * w 1) = w 0
      field_simp [hd0]; dsimp only [d, swBBPush03Det2]; ring
    · change (-M 1 0 / d) * (M 0 0 * w 0 + M 0 1 * w 1) +
          (M 0 0 / d) * (M 1 0 * w 0 + M 1 1 * w 1) = w 1
      field_simp [hd0]; dsimp only [d, swBBPush03Det2]; ring
  have hr : ∀ w : Euc 2, swBBPush03MatApply M (swBBPush03MatApply Minv w) = w := fun w => by
    ext i
    fin_cases i
    · change M 0 0 * ((M 1 1 / d) * w 0 + (-M 0 1 / d) * w 1) +
          M 0 1 * ((-M 1 0 / d) * w 0 + (M 0 0 / d) * w 1) = w 0
      field_simp [hd0]; dsimp only [d, swBBPush03Det2]; ring
    · change M 1 0 * ((M 1 1 / d) * w 0 + (-M 0 1 / d) * w 1) +
          M 1 1 * ((-M 1 0 / d) * w 0 + (M 0 0 / d) * w 1) = w 1
      field_simp [hd0]; dsimp only [d, swBBPush03Det2]; ring
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

/-- Real angle `φ₀` with `(cos φ₀, sin φ₀) = (cs, sn)` for any unit pair `cs² + sn² = 1`. -/
lemma swBBPush03_exists_angle_of_unit {cs sn : ℝ} (hunit : cs ^ 2 + sn ^ 2 = 1) :
    ∃ φ₀ : ℝ, Real.cos φ₀ = cs ∧ Real.sin φ₀ = sn := by
  have hcs1 : -1 ≤ cs ∧ cs ≤ 1 := by
    have : cs ^ 2 ≤ 1 := by nlinarith [sq_nonneg sn]
    exact abs_le.mp (abs_le_of_sq_le_sq (by simpa using this) zero_le_one)
  have hsqrt : Real.sqrt (1 - cs ^ 2) = |sn| := by
    have : 1 - cs ^ 2 = sn ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases hsn : 0 ≤ sn
  · refine ⟨Real.arccos cs, Real.cos_arccos hcs1.1 hcs1.2, ?_⟩
    rw [Real.sin_arccos, hsqrt, abs_of_nonneg hsn]
  · push Not at hsn
    refine ⟨-Real.arccos cs, by rw [Real.cos_neg, Real.cos_arccos hcs1.1 hcs1.2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hsqrt, abs_of_neg hsn, neg_neg]

/-- Explicit 2×2 polar path `M(t, u) = R((1 - t) φ(u)) · ((1 - t) S(u) + t I₂)` from `A(u)` (`t = 0`)
to `I₂` (`t = 1`), smooth wherever `0 < det(A u)` and `0 < cos φ₀ * p(u) + sin φ₀ * q(u)`. -/
def swBBPush03PolarMat (φ₀ : ℝ) (A : Euc 2 → Fin 2 → Fin 2 → ℝ) (t : ℝ) (u : Euc 2) :
    Fin 2 → Fin 2 → ℝ :=
  let a := A u 0 0; let b := A u 0 1; let c := A u 1 0; let d := A u 1 1
  let p := a + d; let q := c - b
  let ρ := Real.sqrt (p ^ 2 + q ^ 2)
  let w₀ := Real.cos φ₀ * p + Real.sin φ₀ * q
  let w₁ := -Real.sin φ₀ * p + Real.cos φ₀ * q
  let φ := φ₀ + Real.arctan (w₁ / w₀)
  let s00 := (p * a + q * c) / ρ
  let s01 := (p * b + q * d) / ρ
  let s10 := (-q * a + p * c) / ρ
  let s11 := (-q * b + p * d) / ρ
  let m00 := (1 - t) * s00 + t
  let m01 := (1 - t) * s01
  let m10 := (1 - t) * s10
  let m11 := (1 - t) * s11 + t
  let ct := Real.cos ((1 - t) * φ)
  let st := Real.sin ((1 - t) * φ)
  fun i j =>
    match i, j with
    | 0, 0 => ct * m00 - st * m10
    | 0, 1 => ct * m01 - st * m11
    | 1, 0 => st * m00 + ct * m10
    | 1, 1 => st * m01 + ct * m11

lemma swBBPush03_polar_pq_pos {M : Fin 2 → Fin 2 → ℝ} (hdet : 0 < swBBPush03Det2 M) :
    0 < (M 0 0 + M 1 1) ^ 2 + (M 1 0 - M 0 1) ^ 2 := by
  have hEq : (M 0 0 + M 1 1) ^ 2 + (M 1 0 - M 0 1) ^ 2 =
      M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 + 2 * swBBPush03Det2 M := by
    unfold swBBPush03Det2; ring
  rw [hEq]
  nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]

lemma swBBPush03_polarMat_zero {φ₀ : ℝ} {A : Euc 2 → Fin 2 → Fin 2 → ℝ} {u : Euc 2}
    (hdet : 0 < swBBPush03Det2 (A u))
    (hw₀ : 0 < Real.cos φ₀ * (A u 0 0 + A u 1 1) + Real.sin φ₀ * (A u 1 0 - A u 0 1)) :
    swBBPush03PolarMat φ₀ A 0 u = A u := by
  set a := A u 0 0; set b := A u 0 1; set c := A u 1 0; set d := A u 1 1
  set p := a + d; set q := c - b
  have hpq : 0 < p ^ 2 + q ^ 2 := swBBPush03_polar_pq_pos hdet
  set ρ := Real.sqrt (p ^ 2 + q ^ 2)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hpq
  set w₀ := Real.cos φ₀ * p + Real.sin φ₀ * q
  set w₁ := -Real.sin φ₀ * p + Real.cos φ₀ * q
  have hcs0 : Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₀
  have hwsq : w₀ ^ 2 + w₁ ^ 2 = p ^ 2 + q ^ 2 := by
    dsimp only [w₀, w₁]
    linear_combination (p ^ 2 + q ^ 2) * hcs0
  have hden_sq : Real.sqrt (1 + (w₁ / w₀) ^ 2) = ρ / w₀ := by
    have h1 : 1 + (w₁ / w₀) ^ 2 = (p ^ 2 + q ^ 2) / w₀ ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hw₀.ne'), hwsq]
    rw [h1, Real.sqrt_div hpq.le, Real.sqrt_sq hw₀.le]
  have hcos_at : Real.cos (Real.arctan (w₁ / w₀)) = w₀ / ρ := by
    rw [Real.cos_arctan, hden_sq, one_div_div]
  have hsin_at : Real.sin (Real.arctan (w₁ / w₀)) = w₁ / ρ := by
    rw [Real.sin_arctan, hden_sq]; field_simp [hw₀.ne', hρ0.ne']
  have hcos_φ : Real.cos (φ₀ + Real.arctan (w₁ / w₀)) = p / ρ := by
    rw [Real.cos_add, hcos_at, hsin_at]
    dsimp only [w₀, w₁]; field_simp [hρ0.ne']; linear_combination p * hcs0
  have hsin_φ : Real.sin (φ₀ + Real.arctan (w₁ / w₀)) = q / ρ := by
    rw [Real.sin_add, hcos_at, hsin_at]
    dsimp only [w₀, w₁]; field_simp [hρ0.ne']; linear_combination q * hcs0
  have hρ_sq : ρ ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hpq.le
  funext i j
  fin_cases i <;> fin_cases j
  · change Real.cos ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((p * a + q * c) / ρ) + 0) -
        Real.sin ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((-q * a + p * c) / ρ)) = a
    rw [sub_zero, one_mul, one_mul, one_mul, add_zero, hcos_φ, hsin_φ]
    field_simp [hρ0.ne']; rw [hρ_sq]; ring
  · change Real.cos ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((p * b + q * d) / ρ)) -
        Real.sin ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((-q * b + p * d) / ρ) + 0) = b
    rw [sub_zero, one_mul, one_mul, one_mul, add_zero, hcos_φ, hsin_φ]
    field_simp [hρ0.ne']; rw [hρ_sq]; ring
  · change Real.sin ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((p * a + q * c) / ρ) + 0) +
        Real.cos ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((-q * a + p * c) / ρ)) = c
    rw [sub_zero, one_mul, one_mul, one_mul, add_zero, hcos_φ, hsin_φ]
    field_simp [hρ0.ne']; rw [hρ_sq]; ring
  · change Real.sin ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((p * b + q * d) / ρ)) +
        Real.cos ((1 - 0) * (φ₀ + Real.arctan (w₁ / w₀))) * ((1 - 0) * ((-q * b + p * d) / ρ) + 0) = d
    rw [sub_zero, one_mul, one_mul, one_mul, add_zero, hcos_φ, hsin_φ]
    field_simp [hρ0.ne']; rw [hρ_sq]; ring

lemma swBBPush03_polarMat_one (φ₀ : ℝ) (A : Euc 2 → Fin 2 → Fin 2 → ℝ) (u : Euc 2) :
    ∀ w : Euc 2, swBBPush03MatApply (swBBPush03PolarMat φ₀ A 1 u) w = w := fun w => by
  ext i; fin_cases i <;> simp [swBBPush03MatApply, swBBPush03PolarMat]

lemma swBBPush03_polarMat_det_pos {φ₀ : ℝ} {A : Euc 2 → Fin 2 → Fin 2 → ℝ} {t : ℝ} {u : Euc 2}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hdet : 0 < swBBPush03Det2 (A u)) :
    0 < swBBPush03Det2 (swBBPush03PolarMat φ₀ A t u) := by
  set a := A u 0 0; set b := A u 0 1; set c := A u 1 0; set d := A u 1 1
  set p := a + d; set q := c - b
  have hpq : 0 < p ^ 2 + q ^ 2 := swBBPush03_polar_pq_pos hdet
  set ρ := Real.sqrt (p ^ 2 + q ^ 2)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hpq
  have hρ_sq : ρ ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hpq.le
  set φ := φ₀ + Real.arctan ((-Real.sin φ₀ * p + Real.cos φ₀ * q) / (Real.cos φ₀ * p + Real.sin φ₀ * q))
  have hcs : Real.cos ((1 - t) * φ) ^ 2 + Real.sin ((1 - t) * φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hdet_eq : swBBPush03Det2 (swBBPush03PolarMat φ₀ A t u) =
      (1 - t) ^ 2 * swBBPush03Det2 (A u) + t * (1 - t) * ρ + t ^ 2 := by
    unfold swBBPush03Det2 swBBPush03PolarMat
    dsimp only
    have hmul :
        (Real.cos ((1 - t) * φ) * ((1 - t) * ((p * a + q * c) / ρ) + t) -
          Real.sin ((1 - t) * φ) * ((1 - t) * ((-q * a + p * c) / ρ))) *
        (Real.sin ((1 - t) * φ) * ((1 - t) * ((p * b + q * d) / ρ)) +
          Real.cos ((1 - t) * φ) * ((1 - t) * ((-q * b + p * d) / ρ) + t)) -
        (Real.cos ((1 - t) * φ) * ((1 - t) * ((p * b + q * d) / ρ)) -
          Real.sin ((1 - t) * φ) * ((1 - t) * ((-q * b + p * d) / ρ) + t)) *
        (Real.sin ((1 - t) * φ) * ((1 - t) * ((p * a + q * c) / ρ) + t) +
          Real.cos ((1 - t) * φ) * ((1 - t) * ((-q * a + p * c) / ρ))) =
        (Real.cos ((1 - t) * φ) ^ 2 + Real.sin ((1 - t) * φ) ^ 2) *
          (((1 - t) * ((p * a + q * c) / ρ) + t) * ((1 - t) * ((-q * b + p * d) / ρ) + t) -
            ((1 - t) * ((p * b + q * d) / ρ)) * ((1 - t) * ((-q * a + p * c) / ρ))) := by ring
    change _ = (1 - t) ^ 2 * (a * d - b * c) + t * (1 - t) * ρ + t ^ 2
    rw [hmul, hcs, one_mul]
    field_simp [hρ0.ne']
    have h1 : (p * a + q * c) * (-q * b + p * d) - (p * b + q * d) * (-q * a + p * c) =
        (p ^ 2 + q ^ 2) * (a * d - b * c) := by ring
    have h2 : (p * a + q * c) + (-q * b + p * d) = p ^ 2 + q ^ 2 := by
      dsimp only [p, q]; ring
    linear_combination (1 - t) ^ 2 * h1 + t * (1 - t) * ρ * h2 +
      ((1 - t) ^ 2 * (a * d - b * c) + t * (1 - t) * ρ) * hρ_sq.symm
  rw [hdet_eq]
  have h1 : 0 ≤ (1 - t) ^ 2 * swBBPush03Det2 (A u) := mul_nonneg (sq_nonneg _) hdet.le
  have h2 : 0 ≤ t * (1 - t) * ρ := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hρ0.le
  by_cases ht_z : t = 0
  · subst ht_z; simp [hdet]
  · exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) (sq_pos_of_pos (lt_of_le_of_ne ht0 (Ne.symm ht_z)))

lemma swBBPush03_polarMat_contDiffOn {φ₀ : ℝ} {A : Euc 2 → Fin 2 → Fin 2 → ℝ} {U : Set (Euc 2)}
    {T : Euc 2 → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun u => A u i j) U)
    (hT : ContDiffOn ℝ ∞ T U)
    (hdet : ∀ u ∈ U, 0 < swBBPush03Det2 (A u))
    (hw₀ : ∀ u ∈ U, 0 < Real.cos φ₀ * (A u 0 0 + A u 1 1) + Real.sin φ₀ * (A u 1 0 - A u 0 1)) :
    ∀ i j, ContDiffOn ℝ ∞ (fun u => swBBPush03PolarMat φ₀ A (T u) u i j) U := by
  have hp : ContDiffOn ℝ ∞ (fun u => A u 0 0 + A u 1 1) U := (hA 0 0).add (hA 1 1)
  have hq : ContDiffOn ℝ ∞ (fun u => A u 1 0 - A u 0 1) U := (hA 1 0).sub (hA 0 1)
  have hρ : ContDiffOn ℝ ∞ (fun u => Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) U :=
    ((hp.pow 2).add (hq.pow 2)).sqrt fun u hu => (swBBPush03_polar_pq_pos (hdet u hu)).ne'
  have hρ_ne : ∀ u ∈ U, Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2) ≠ 0 :=
    fun u hu => (Real.sqrt_pos.mpr (swBBPush03_polar_pq_pos (hdet u hu))).ne'
  have hw₀_cd : ContDiffOn ℝ ∞ (fun u => Real.cos φ₀ * (A u 0 0 + A u 1 1) +
      Real.sin φ₀ * (A u 1 0 - A u 0 1)) U :=
    (contDiffOn_const.mul hp).add (contDiffOn_const.mul hq)
  have hw₁_cd : ContDiffOn ℝ ∞ (fun u => -Real.sin φ₀ * (A u 0 0 + A u 1 1) +
      Real.cos φ₀ * (A u 1 0 - A u 0 1)) U :=
    (contDiffOn_const.mul hp).add (contDiffOn_const.mul hq)
  have hφ : ContDiffOn ℝ ∞ (fun u => φ₀ + Real.arctan
      ((-Real.sin φ₀ * (A u 0 0 + A u 1 1) + Real.cos φ₀ * (A u 1 0 - A u 0 1)) /
        (Real.cos φ₀ * (A u 0 0 + A u 1 1) + Real.sin φ₀ * (A u 1 0 - A u 0 1)))) U :=
    contDiffOn_const.add (Real.contDiff_arctan.comp_contDiffOn
      (hw₁_cd.div hw₀_cd fun u hu => (hw₀ u hu).ne'))
  have hs00 : ContDiffOn ℝ ∞ (fun u => ((A u 0 0 + A u 1 1) * A u 0 0 + (A u 1 0 - A u 0 1) * A u 1 0) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) U :=
    ((hp.mul (hA 0 0)).add (hq.mul (hA 1 0))).div hρ hρ_ne
  have hs01 : ContDiffOn ℝ ∞ (fun u => ((A u 0 0 + A u 1 1) * A u 0 1 + (A u 1 0 - A u 0 1) * A u 1 1) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) U :=
    ((hp.mul (hA 0 1)).add (hq.mul (hA 1 1))).div hρ hρ_ne
  have hs10 : ContDiffOn ℝ ∞ (fun u => (-(A u 1 0 - A u 0 1) * A u 0 0 + (A u 0 0 + A u 1 1) * A u 1 0) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) U :=
    ((hq.neg.mul (hA 0 0)).add (hp.mul (hA 1 0))).div hρ hρ_ne
  have hs11 : ContDiffOn ℝ ∞ (fun u => (-(A u 1 0 - A u 0 1) * A u 0 1 + (A u 0 0 + A u 1 1) * A u 1 1) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) U :=
    ((hq.neg.mul (hA 0 1)).add (hp.mul (hA 1 1))).div hρ hρ_ne
  have h1mT : ContDiffOn ℝ ∞ (fun u => 1 - T u) U := contDiffOn_const.sub hT
  have hm00 : ContDiffOn ℝ ∞ (fun u => (1 - T u) * (((A u 0 0 + A u 1 1) * A u 0 0 + (A u 1 0 - A u 0 1) * A u 1 0) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) + T u) U :=
    (h1mT.mul hs00).add hT
  have hm01 : ContDiffOn ℝ ∞ (fun u => (1 - T u) * (((A u 0 0 + A u 1 1) * A u 0 1 + (A u 1 0 - A u 0 1) * A u 1 1) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2))) U := h1mT.mul hs01
  have hm10 : ContDiffOn ℝ ∞ (fun u => (1 - T u) * ((-(A u 1 0 - A u 0 1) * A u 0 0 + (A u 0 0 + A u 1 1) * A u 1 0) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2))) U := h1mT.mul hs10
  have hm11 : ContDiffOn ℝ ∞ (fun u => (1 - T u) * ((-(A u 1 0 - A u 0 1) * A u 0 1 + (A u 0 0 + A u 1 1) * A u 1 1) /
      Real.sqrt ((A u 0 0 + A u 1 1) ^ 2 + (A u 1 0 - A u 0 1) ^ 2)) + T u) U :=
    (h1mT.mul hs11).add hT
  have hct : ContDiffOn ℝ ∞ (fun u => Real.cos ((1 - T u) * (φ₀ + Real.arctan
      ((-Real.sin φ₀ * (A u 0 0 + A u 1 1) + Real.cos φ₀ * (A u 1 0 - A u 0 1)) /
        (Real.cos φ₀ * (A u 0 0 + A u 1 1) + Real.sin φ₀ * (A u 1 0 - A u 0 1)))))) U :=
    Real.contDiff_cos.comp_contDiffOn (h1mT.mul hφ)
  have hst : ContDiffOn ℝ ∞ (fun u => Real.sin ((1 - T u) * (φ₀ + Real.arctan
      ((-Real.sin φ₀ * (A u 0 0 + A u 1 1) + Real.cos φ₀ * (A u 1 0 - A u 0 1)) /
        (Real.cos φ₀ * (A u 0 0 + A u 1 1) + Real.sin φ₀ * (A u 1 0 - A u 0 1)))))) U :=
    Real.contDiff_sin.comp_contDiffOn (h1mT.mul hφ)
  intro i j
  fin_cases i <;> fin_cases j
  · exact (hct.mul hm00).sub (hst.mul hm10)
  · exact (hct.mul hm01).sub (hst.mul hm11)
  · exact (hst.mul hm00).add (hct.mul hm10)
  · exact (hst.mul hm01).add (hct.mul hm11)

end PolarPath2D

/-! ## Section 2: Openness of Bijective `fderiv` on `Euc4` -/

section OpenBijectiveFDeriv

private def swBBPush03Mat4 (L : Euc4 →L[ℝ] Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (L (EuclideanSpace.single j (1 : ℝ))) i

private lemma swBBPush03_mat4_mulVec (L : Euc4 →L[ℝ] Euc4) (v : Euc4) (i : Fin 4) :
    (L v) i = (swBBPush03Mat4 L).mulVec (fun j => v j) i := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) + v 3 • EuclideanSpace.single 3 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, swBBPush03Mat4, Matrix.of_apply]
  ring

private lemma swBBPush03_bijective_iff_det_ne_zero (L : Euc4 →L[ℝ] Euc4) :
    Function.Bijective L ↔ (swBBPush03Mat4 L).det ≠ 0 := by
  have hmul : Function.Bijective L ↔ Function.Bijective (swBBPush03Mat4 L).mulVecLin := by
    let e := (EuclideanSpace.equiv (Fin 4) ℝ)
    have hcomm : ∀ v : Euc4, e (L v) = (swBBPush03Mat4 L).mulVecLin (e v) := fun v => by
      ext i; exact swBBPush03_mat4_mulVec L v i
    constructor
    · intro hL
      have : (swBBPush03Mat4 L).mulVecLin = fun x => e (L (e.symm x)) := by
        funext x; rw [hcomm]; simp
      rw [this]; exact e.bijective.comp (hL.comp e.symm.bijective)
    · intro hM
      have : (L : Euc4 → Euc4) = fun v => e.symm ((swBBPush03Mat4 L).mulVecLin (e v)) := by
        funext v; rw [← hcomm]; simp
      rw [this]; exact e.symm.bijective.comp (hM.comp e.bijective)
  rw [hmul]
  constructor
  · intro hbij
    have hinj : Function.Injective (swBBPush03Mat4 L).mulVecLin := hbij.1
    intro h0
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hx_ne (hinj (hx0.trans (map_zero _).symm))
  · intro hne
    have hinj : Function.Injective (swBBPush03Mat4 L).mulVecLin := fun x y hEq => by
      have h0 : (swBBPush03Mat4 L).mulVec (x - y) = 0 := by
        change (swBBPush03Mat4 L).mulVecLin (x - y) = 0; rw [map_sub, hEq, sub_self]
      by_contra hxy
      exact hne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, sub_ne_zero.mpr hxy, h0⟩)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma swBBPush03_isOpen_bijective_fderiv {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsOpen {z ∈ U | Function.Bijective (fderiv ℝ f z)} := by
  have hcont_fd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcont_mat : Continuous (fun L : Euc4 →L[ℝ] Euc4 => (swBBPush03Mat4 L).det) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have h1 : Continuous (fun L : Euc4 →L[ℝ] Euc4 => L (EuclideanSpace.single j (1 : ℝ))) :=
      ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ)) |>.continuous
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1
  have hcont : ContinuousOn (fun z => (swBBPush03Mat4 (fderiv ℝ f z)).det) U :=
    hcont_mat.comp_continuousOn hcont_fd
  have hEq : {z ∈ U | Function.Bijective (fderiv ℝ f z)} =
      U ∩ (fun z => (swBBPush03Mat4 (fderiv ℝ f z)).det) ⁻¹' {x : ℝ | x ≠ 0} := by
    ext z; simp [swBBPush03_bijective_iff_det_ne_zero]
  rw [hEq]
  exact hcont.isOpen_inter_preimage hU isOpen_ne

end OpenBijectiveFDeriv

/-! ## Section 3: Local Normal-Bundle Alignment in `Euc4` (`swBBPush03_local_reframe_euc4`) -/

section LocalReframeEuc4

private lemma swBBPush03_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush03_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush03_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swBBPush03_fst p.1.1 p.2.1

private lemma swBBPush03_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swBBPush03_snd p.1.1 p.2.1

private def swBBPush03FlipCLM (s : ℝ) : Euc4 →L[ℝ] Euc4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 1, s * z 2, z 3]
      map_add' := fun x y => by ext k; fin_cases k <;> (simp; try ring)
      map_smul' := fun r x => by ext k; fin_cases k <;> (simp; try ring) }

private lemma swBBPush03FlipCLM_euc2Prod (s : ℝ) (u w : Euc 2) :
    swBBPush03FlipCLM s (euc2ProdToEuc4 (u, w)) =
      euc2ProdToEuc4 (u, WithLp.toLp 2 ![s * w 0, w 1]) := by
  ext k; fin_cases k <;> simp [swBBPush03FlipCLM, euc2ProdToEuc4]

private lemma swBBPush03FlipCLM_core (s : ℝ) (u : Euc 2) :
    swBBPush03FlipCLM s (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
  ext k; fin_cases k <;> simp [swBBPush03FlipCLM, euc2ProdToEuc4]

private lemma swBBPush03FlipCLM_invol {s : ℝ} (hs : s ^ 2 = 1) (z : Euc4) :
    swBBPush03FlipCLM s (swBBPush03FlipCLM s z) = z := by
  ext k; fin_cases k
  · simp [swBBPush03FlipCLM]
  · simp [swBBPush03FlipCLM]
  · change s * (s * z 2) = z 2; rw [← mul_assoc, ← sq, hs, one_mul]
  · simp [swBBPush03FlipCLM]

private lemma swBBPush03FlipCLM_snd_apply (s : ℝ) (z : Euc4) :
    euc4SndCLM (swBBPush03FlipCLM s z) 0 = s * euc4SndCLM z 0 ∧
    euc4SndCLM (swBBPush03FlipCLM s z) 1 = euc4SndCLM z 1 :=
  ⟨rfl, rfl⟩

/-- Normal-block `2 × 2` derivative `∂_v G₂(u, 0)` of a core-fixing map `G : Euc4 → Euc4`. -/
def swBBPush03NormJac (G : Euc4 → Euc4) (u : Euc 2) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    (euc4SndCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0))
      (euc2ProdToEuc4 (0, EuclideanSpace.single j (1 : ℝ))))) i

lemma swBBPush03_normJac_contDiffOn {G : Euc4 → Euc4} {U : Set Euc4} {V : Set (Euc 2)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hV : ∀ u ∈ V, euc2ProdToEuc4 (u, 0) ∈ U) :
    ∀ i j, ContDiffOn ℝ ∞ (fun u => swBBPush03NormJac G u i j) V := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hemb : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) :=
    euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
  intro i j
  have happ : ContDiff ℝ ∞ (fun L : Euc4 →L[ℝ] Euc4 =>
      (euc4SndCLM (L (euc2ProdToEuc4 (0, EuclideanSpace.single j (1 : ℝ))))) i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp euc4SndCLM).contDiff.comp
      (ContinuousLinearMap.apply ℝ Euc4 (euc2ProdToEuc4 (0, EuclideanSpace.single j (1 : ℝ)))).contDiff
  exact happ.comp_contDiffOn (hfd.comp hemb.contDiffOn hV)

lemma swBBPush03_normJac_det_ne_zero {G : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    {u : Euc 2} (hu : euc2ProdToEuc4 (u, 0) ∈ U)
    (hcore : ∀ u' : Euc 2, euc2ProdToEuc4 (u', 0) ∈ U → G (euc2ProdToEuc4 (u', 0)) = euc2ProdToEuc4 (u', 0))
    (hbij : Function.Bijective (fderiv ℝ G (euc2ProdToEuc4 (u, 0)))) :
    swBBPush03Det2 (swBBPush03NormJac G u) ≠ 0 := by
  -- Show `L = fderiv ℝ G (u, 0)` maps `(du, 0) ↦ (du, 0)`, so `A(u)` must be surjective/bijective!
  have hG_diff : DifferentiableAt ℝ G (euc2ProdToEuc4 (u, 0)) :=
    (hG.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have hdu_eq : ∀ du : Euc 2,
      fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0) := by
    intro du
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u + t • du, 0)
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (du, 0)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • du) du (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u).congr_deriv (one_smul ℝ du)
      have h2 := h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : Euc 2))
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have hγ0 : γ 0 = euc2ProdToEuc4 (u, 0) := by simp [γ]
    have hEv : (G ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ :=
      Filter.eventually_of_mem ((hγ_d.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hU.mem_nhds hu)))
        fun t ht => hcore (u + t • du) ht
    have hGd' : HasFDerivAt G (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) (γ 0) := by rw [hγ0]; exact hG_diff.hasFDerivAt
    have h1 := hGd'.comp_hasDerivAt (0 : ℝ) hγ_d
    have h2 : HasDerivAt (G ∘ γ) (euc2ProdToEuc4 (du, 0)) (0 : ℝ) := hγ_d.congr_of_eventuallyEq hEv
    exact h1.unique h2
  have hinj_A : Function.Injective (swBBPush03MatApply (swBBPush03NormJac G u)) := by
    intro w₁ w₂ hEq
    set w : Euc 2 := w₁ - w₂
    have hw_z : swBBPush03MatApply (swBBPush03NormJac G u) w = 0 := by
      have : ∀ x y : Euc 2, swBBPush03MatApply (swBBPush03NormJac G u) (x - y) =
          swBBPush03MatApply (swBBPush03NormJac G u) x - swBBPush03MatApply (swBBPush03NormJac G u) y := by
        intro x y; ext i; fin_cases i <;> (simp [swBBPush03MatApply]; ring)
      rw [this, hEq, sub_self]
    have hLw_snd : euc4SndCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w))) = 0 := by
      have hw_dec : euc2ProdToEuc4 (0, w) =
          w 0 • euc2ProdToEuc4 (0, EuclideanSpace.single 0 (1 : ℝ)) +
          w 1 • euc2ProdToEuc4 (0, EuclideanSpace.single 1 (1 : ℝ)) := by
        ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
      rw [hw_dec, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      ext i
      have hi := congrArg (fun x : Euc 2 => x i) hw_z
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        simp only [swBBPush03MatApply, swBBPush03NormJac, WithLp.ofLp_toLp, Matrix.cons_val_zero] at hi
        linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        simp only [swBBPush03MatApply, swBBPush03NormJac, WithLp.ofLp_toLp, Matrix.cons_val_one,
          Matrix.cons_val_zero] at hi
        linarith
    set du : Euc 2 := euc4FstCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w)))
    have hEqL : fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (0, w)) =
        fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) := by
      rw [hdu_eq du, ← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ G _ _)]
      exact congrArg euc2ProdToEuc4 (Prod.ext rfl hLw_snd)
    have h0w := hbij.1 hEqL
    have hw0 : w = 0 := by
      have := congrArg euc4SndCLM h0w
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    exact sub_eq_zero.mp hw0
  intro h0
  -- If `det = 0`, exhibit a nonzero kernel vector of `swBBPush03MatApply`:
  set A := swBBPush03NormJac G u
  by_cases hrow0 : A 0 0 = 0 ∧ A 0 1 = 0
  · by_cases hrow1 : A 1 0 = 0 ∧ A 1 1 = 0
    · have : swBBPush03MatApply A (WithLp.toLp 2 ![1, 0]) = swBBPush03MatApply A 0 := by
        ext i; fin_cases i <;> simp [swBBPush03MatApply, hrow0.1, hrow0.2, hrow1.1, hrow1.2]
      have h10 := hinj_A this
      have := congrArg (fun x : Euc 2 => x 0) h10; norm_num at this
    · have : swBBPush03MatApply A (WithLp.toLp 2 ![-A 1 1, A 1 0]) = swBBPush03MatApply A 0 := by
        ext i; fin_cases i <;> (simp [swBBPush03MatApply, hrow0.1, hrow0.2]; try ring)
      have hv := hinj_A this
      exact hrow1 ⟨by have := congrArg (fun x : Euc 2 => x 1) hv; simpa using this,
        by have := congrArg (fun x : Euc 2 => x 0) hv; simpa using this⟩
  · have : swBBPush03MatApply A (WithLp.toLp 2 ![-A 0 1, A 0 0]) = swBBPush03MatApply A 0 := by
      ext i; fin_cases i
      · simp [swBBPush03MatApply]; ring
      · simp only [Fin.mk_one, swBBPush03MatApply, WithLp.ofLp_toLp, Matrix.cons_val_one,
          Matrix.cons_val_zero, PiLp.zero_apply, mul_zero, add_zero]
        unfold swBBPush03Det2 at h0; linarith
    have hv := hinj_A this
    exact hrow0 ⟨by have := congrArg (fun x : Euc 2 => x 1) hv; simpa using this,
      by have := congrArg (fun x : Euc 2 => x 0) hv; simpa using this⟩

/-- **Unscaled Local Normal-Bundle Linearization & Polar Alignment (`swBBPush03_local_reframe_euc4`)**:
Given a core-fixing `C^∞` map `G : Euc4 → Euc4` on `ball c R_out ×ˢ ball 0 r_G` with positive
normal-block determinant and positive reference-angle inner product on `closedBall c R_mid`,
builds `H₁ : Euc4 → Euc4` (`ContDiffOn ℝ ∞`) and `ε₀ > 0` such that:
- `H₁ (u, w) = (u, w)` on `closedBall c D × closedBall 0 ε₀`,
- `H₁ (u, w) = G (u, w)` for `R_mid' ≤ ‖u - c‖` (`D < R_mid' < R_mid`),
- `H₁ (u, 0) = (u, 0)` everywhere,
- `Function.Bijective (fderiv ℝ H₁ (u, w))` for ALL `u ∈ closedBall c R_mid`, `‖w‖ ≤ ε₀`,
- `H₁ (u, w) ∈ W_open` for ALL `u ∈ closedBall c R_mid`, `‖w‖ ≤ ε₀` (for any open `W_open ⊇ closedBall c R_mid × {0}`). -/
theorem swBBPush03_local_reframe_euc4
    {c : Euc 2} {D R_mid R_out r_G : ℝ}
    (hD0 : 0 < D) (hDR : D < R_mid) (hRo : R_mid < R_out) (hrG : 0 < r_G)
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    (hcore : ∀ u : Euc 2, ‖u - c‖ < R_out → G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    {φ₀ : ℝ}
    (hdet : ∀ u : Euc 2, ‖u - c‖ < R_out → 0 < swBBPush03Det2 (swBBPush03NormJac G u))
    (hw₀ : ∀ u : Euc 2, ‖u - c‖ < R_out →
      0 < Real.cos φ₀ * (swBBPush03NormJac G u 0 0 + swBBPush03NormJac G u 1 1) +
        Real.sin φ₀ * (swBBPush03NormJac G u 1 0 - swBBPush03NormJac G u 0 1))
    {W_open : Set Euc4} (hW_open : IsOpen W_open)
    (hW_core : ∀ u ∈ closedBall c R_mid, euc2ProdToEuc4 (u, 0) ∈ W_open) :
    let R₁ := (D + R_mid) / 2
    let R_cut := (R₁ + R_mid) / 2
    ∃ (H₁ : Euc4 → Euc4) (ε₀ : ℝ),
      0 < ε₀ ∧ 2 * ε₀ < r_G ∧
      ContDiffOn ℝ ∞ H₁ {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} ∧
      (∀ u : Euc 2, ‖u - c‖ < R_out → H₁ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ u : Euc 2, ‖u - c‖ ≤ D → ∀ w : Euc 2, H₁ (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, w)) ∧
      (∀ u : Euc 2, R_cut ≤ ‖u - c‖ → ∀ w : Euc 2, H₁ (euc2ProdToEuc4 (u, w)) = G (euc2ProdToEuc4 (u, w))) ∧
      (∀ u ∈ closedBall c R_mid, ∀ w : Euc 2, ‖w‖ ≤ ε₀ →
        Function.Bijective (fderiv ℝ H₁ (euc2ProdToEuc4 (u, w))) ∧
        H₁ (euc2ProdToEuc4 (u, w)) ∈ W_open) := by
  intro R₁ R_cut
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G}
  have hU_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hDR₁ : D < R₁ := by dsimp only [R₁]; linarith
  have hR₁c : R₁ < R_cut := by dsimp only [R₁, R_cut]; linarith
  have hRcM : R_cut < R_mid := by dsimp only [R₁, R_cut]; linarith
  let χ₁ : Euc 2 → ℝ := fun u => swBBPush03RadCut R₁ R_cut (u - c)
  let χ₂ : Euc 2 → ℝ := fun u => swBBPush03RadCut D R₁ (u - c)
  let A := swBBPush03NormJac G
  let M : Euc 2 → Fin 2 → Fin 2 → ℝ := fun u => swBBPush03PolarMat φ₀ A (χ₂ u) u
  let H₁ : Euc4 → Euc4 := fun z =>
    let u := euc4FstCLM z
    let w := euc4SndCLM z
    euc2ProdToEuc4
      (u + (1 - χ₁ u) • (euc4FstCLM (G z) - u),
       (1 - χ₁ u) • euc4SndCLM (G z) + χ₁ u • swBBPush03MatApply (M u) w)
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := (swBBPush03RadCut_contDiff R₁ R_cut).comp (contDiff_id.sub contDiff_const)
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := (swBBPush03RadCut_contDiff D R₁).comp (contDiff_id.sub contDiff_const)
  have hA_cd : ∀ i j, ContDiffOn ℝ ∞ (fun u => A u i j) (Metric.ball c R_out) :=
    swBBPush03_normJac_contDiffOn hU_open hG_cd fun u hu =>
      ⟨by rw [swBBPush03_fst]; simpa [Metric.mem_ball, dist_eq_norm] using hu,
       by rw [swBBPush03_snd, norm_zero]; exact hrG⟩
  have hM_cd : ∀ i j, ContDiffOn ℝ ∞ (fun u => M u i j) (Metric.ball c R_out) :=
    swBBPush03_polarMat_contDiffOn hA_cd hχ₂_cd.contDiffOn
      (fun u hu => hdet u (by simpa [Metric.mem_ball, dist_eq_norm] using hu))
      (fun u hu => hw₀ u (by simpa [Metric.mem_ball, dist_eq_norm] using hu))
  have hH₁_cd : ContDiffOn ℝ ∞ H₁ U_dom := by
    have hfst : ContDiffOn ℝ ∞ (fun z : Euc4 =>
        euc4FstCLM z + (1 - χ₁ (euc4FstCLM z)) • (euc4FstCLM (G z) - euc4FstCLM z)) U_dom :=
      euc4FstCLM.contDiff.contDiffOn.add
        ((contDiffOn_const.sub (hχ₁_cd.comp euc4FstCLM.contDiff).contDiffOn).smul
          ((euc4FstCLM.contDiff.comp_contDiffOn hG_cd).sub euc4FstCLM.contDiff.contDiffOn))
    have hMu : ∀ i j, ContDiffOn ℝ ∞ (fun z : Euc4 => M (euc4FstCLM z) i j) U_dom := fun i j =>
      (hM_cd i j).comp euc4FstCLM.contDiff.contDiffOn fun z hz => by
        simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hMw : ContDiffOn ℝ ∞ (fun z : Euc4 => swBBPush03MatApply (M (euc4FstCLM z)) (euc4SndCLM z)) U_dom := by
      have hw0 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4SndCLM z 0) U_dom :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
      have hw1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4SndCLM z 1) U_dom :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        exact ((hMu 0 0).mul hw0).add ((hMu 0 1).mul hw1)
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        exact ((hMu 1 0).mul hw0).add ((hMu 1 1).mul hw1)
    have hsnd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
        (1 - χ₁ (euc4FstCLM z)) • euc4SndCLM (G z) +
          χ₁ (euc4FstCLM z) • swBBPush03MatApply (M (euc4FstCLM z)) (euc4SndCLM z)) U_dom :=
      ((contDiffOn_const.sub (hχ₁_cd.comp euc4FstCLM.contDiff).contDiffOn).smul
        (euc4SndCLM.contDiff.comp_contDiffOn hG_cd)).add
        ((hχ₁_cd.comp euc4FstCLM.contDiff).contDiffOn.smul hMw)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hfst.prodMk hsnd)
  have hH₁_core : ∀ u : Euc 2, ‖u - c‖ < R_out → H₁ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    intro u hu
    have hGu := hcore u hu
    dsimp only [H₁]
    rw [hGu, swBBPush03_fst, swBBPush03_snd]
    ext k; fin_cases k <;> simp [euc2ProdToEuc4, swBBPush03MatApply]
  have hH₁_inner : ∀ u : Euc 2, ‖u - c‖ ≤ D → ∀ w : Euc 2,
      H₁ (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, w) := by
    intro u hu w
    have h1 : χ₁ u = 1 := swBBPush03RadCut_one_of_le (by linarith) hR₁c (hu.trans hDR₁.le)
    have h2 : χ₂ u = 1 := swBBPush03RadCut_one_of_le hD0.le hDR₁ hu
    dsimp only [H₁, M]
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, h1, h2, sub_self, zero_smul, add_zero, zero_add, one_smul,
      swBBPush03_polarMat_one]
  have hH₁_outer : ∀ u : Euc 2, R_cut ≤ ‖u - c‖ → ∀ w : Euc 2,
      H₁ (euc2ProdToEuc4 (u, w)) = G (euc2ProdToEuc4 (u, w)) := by
    intro u hu w
    have h1 : χ₁ u = 0 := swBBPush03RadCut_zero_of_ge (by linarith) hR₁c hu
    dsimp only [H₁]
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, h1, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  -- Check `Bijective (fderiv ℝ H₁ (u, 0))` for every `u ∈ closedBall c R_mid`:
  have hbij_core : ∀ u ∈ closedBall c R_mid,
      Function.Bijective (fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    have hu_out : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hRo
    have hz_in : euc2ProdToEuc4 (u, 0) ∈ U_dom :=
      ⟨by rw [swBBPush03_fst]; exact hu_out, by rw [swBBPush03_snd, norm_zero]; exact hrG⟩
    have hH_diff : DifferentiableAt ℝ H₁ (euc2ProdToEuc4 (u, 0)) :=
      (hH₁_cd.contDiffAt (hU_open.mem_nhds hz_in)).differentiableAt (by simp)
    have hG_diff : DifferentiableAt ℝ G (euc2ProdToEuc4 (u, 0)) :=
      (hG_cd.contDiffAt (hU_open.mem_nhds hz_in)).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0))) := by
      intro v₁ v₂ hEq
      set v : Euc4 := v₁ - v₂
      set du : Euc 2 := euc4FstCLM v
      set dw : Euc 2 := euc4SndCLM v
      have hv0 : (fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0))) v = 0 := by
        dsimp only [v]; rw [map_sub, hEq, sub_self]
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, 0) + t • v
      have hγ_d : HasDerivAt γ v (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (euc2ProdToEuc4 (u, 0))).congr_deriv (one_smul ℝ v)
      have hγ0 : γ 0 = euc2ProdToEuc4 (u, 0) := by simp [γ]
      have hHd' : HasFDerivAt H₁ (fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0))) (γ 0) := by
        rw [hγ0]; exact hH_diff.hasFDerivAt
      have hHγ : HasDerivAt (fun t => H₁ (γ t)) 0 (0 : ℝ) :=
        (hHd'.comp_hasDerivAt (0 : ℝ) hγ_d).congr_deriv hv0
      have hGd' : HasFDerivAt G (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) (γ 0) := by rw [hγ0]; exact hG_diff.hasFDerivAt
      have hGγ : HasDerivAt (fun t => G (γ t)) (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) v) (0 : ℝ) :=
        hGd'.comp_hasDerivAt (0 : ℝ) hγ_d
      have hu_d : HasDerivAt (fun t => euc4FstCLM (γ t)) du (0 : ℝ) :=
        euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_d
      have hw_d : HasDerivAt (fun t => euc4SndCLM (γ t)) dw (0 : ℝ) :=
        euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_d
      have hχ₁_d : DifferentiableAt ℝ (fun t => χ₁ (euc4FstCLM (γ t))) (0 : ℝ) :=
        (hχ₁_cd.differentiable (by simp) _).comp (0 : ℝ) hu_d.differentiableAt
      -- Compute `d/dt (euc4SndCLM (H₁ (γ t)))` at `t = 0`:
      have hMw_d : HasDerivAt (fun t => swBBPush03MatApply (M (euc4FstCLM (γ t))) (euc4SndCLM (γ t)))
          (swBBPush03MatApply (M u) dw) (0 : ℝ) := by
        have hM0 : ∀ i j, DifferentiableAt ℝ (fun t => M (euc4FstCLM (γ t)) i j) (0 : ℝ) := fun i j =>
          ((hM_cd i j).contDiffAt (Metric.isOpen_ball.mem_nhds
            (by rw [hγ0, swBBPush03_fst]; simpa [Metric.mem_ball, dist_eq_norm] using hu_out))).differentiableAt (by simp)
            |>.comp (0 : ℝ) hu_d.differentiableAt
        have hw0_d : HasDerivAt (fun t => euc4SndCLM (γ t) 0) (dw 0) (0 : ℝ) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw_d
        have hw1_d : HasDerivAt (fun t => euc4SndCLM (γ t) 1) (dw 1) (0 : ℝ) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw_d
        have hpi : HasDerivAt (fun t =>
            ![M (euc4FstCLM (γ t)) 0 0 * euc4SndCLM (γ t) 0 + M (euc4FstCLM (γ t)) 0 1 * euc4SndCLM (γ t) 1,
              M (euc4FstCLM (γ t)) 1 0 * euc4SndCLM (γ t) 0 + M (euc4FstCLM (γ t)) 1 1 * euc4SndCLM (γ t) 1])
            ![M u 0 0 * dw 0 + M u 0 1 * dw 1, M u 1 0 * dw 0 + M u 1 1 * dw 1] (0 : ℝ) := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · exact (((hM0 0 0).hasDerivAt.fun_mul hw0_d).fun_add ((hM0 0 1).hasDerivAt.fun_mul hw1_d)).congr_deriv
              (by simp [hγ0, swBBPush03_fst, swBBPush03_snd])
          · exact (((hM0 1 0).hasDerivAt.fun_mul hw0_d).fun_add ((hM0 1 1).hasDerivAt.fun_mul hw1_d)).congr_deriv
              (by simp [hγ0, swBBPush03_fst, swBBPush03_snd])
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
      have hG_snd_d : HasDerivAt (fun t => euc4SndCLM (G (γ t)))
          (euc4SndCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) v)) (0 : ℝ) :=
        euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hGγ
      have hG_snd_eq : euc4SndCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) v) =
          swBBPush03MatApply (A u) dw := by
        have hv_split : v = euc2ProdToEuc4 (du, 0) + euc2ProdToEuc4 (0, dw) := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]; ext k; fin_cases k <;> simp [du, dw, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM]
        have hdu_zero : fderiv ℝ G (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0) := by
          let β : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u + t • du, 0)
          have hβ_d : HasDerivAt β (euc2ProdToEuc4 (du, 0)) (0 : ℝ) :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (((((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u).congr_deriv (one_smul ℝ du)).prodMk
                (hasDerivAt_const (0 : ℝ) (0 : Euc 2)))
          have hβ0 : β 0 = euc2ProdToEuc4 (u, 0) := by simp [β]
          have hEv : (G ∘ β) =ᶠ[𝓝 (0 : ℝ)] β :=
            Filter.eventually_of_mem (hβ_d.continuousAt.preimage_mem_nhds (by rw [hβ0]; exact hU_open.mem_nhds hz_in))
              fun t ht => hcore (u + t • du) (by simpa [β, swBBPush03_fst] using ht.1)
          have hGd'' : HasFDerivAt G (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) (β 0) := by
            rw [hβ0]; exact hG_diff.hasFDerivAt
          have h1 := hGd''.comp_hasDerivAt (0 : ℝ) hβ_d
          have h2 : HasDerivAt (G ∘ β) (euc2ProdToEuc4 (du, 0)) (0 : ℝ) := hβ_d.congr_of_eventuallyEq hEv
          exact h1.unique h2
        rw [hv_split, map_add, hdu_zero, map_add]
        have h00 : euc4SndCLM (euc2ProdToEuc4 (du, 0)) = 0 := by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h00, zero_add]
        have hw_dec : euc2ProdToEuc4 (0, dw) =
            dw 0 • euc2ProdToEuc4 (0, EuclideanSpace.single 0 (1 : ℝ)) +
            dw 1 • euc2ProdToEuc4 (0, EuclideanSpace.single 1 (1 : ℝ)) := by
          ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
        rw [hw_dec, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        ext i; fin_cases i <;> (simp [swBBPush03MatApply, A, swBBPush03NormJac]; ring)
      have hsnd_d := ((hχ₁_d.hasDerivAt.const_sub (1 : ℝ)).fun_smul hG_snd_d).fun_add
        (hχ₁_d.hasDerivAt.fun_smul hMw_d)
      have hsnd_z : HasDerivAt (fun t => euc4SndCLM (H₁ (γ t))) 0 (0 : ℝ) :=
        (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hHγ).congr_deriv (map_zero _)
      have hsnd_eq : (fun t => euc4SndCLM (H₁ (γ t))) = fun t =>
          (1 - χ₁ (euc4FstCLM (γ t))) • euc4SndCLM (G (γ t)) +
          χ₁ (euc4FstCLM (γ t)) • swBBPush03MatApply (M (euc4FstCLM (γ t))) (euc4SndCLM (γ t)) := by
        funext t; simp [H₁, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [← hsnd_eq] at hsnd_d
      have hcomb_z : (1 - χ₁ u) • swBBPush03MatApply (A u) dw + χ₁ u • swBBPush03MatApply (M u) dw = 0 := by
        have h := hsnd_d.unique hsnd_z
        have hG0 : euc4SndCLM (G (γ 0)) = 0 := by rw [hγ0, hcore u hu_out, swBBPush03_snd]
        have hu0 : euc4FstCLM (γ 0) = u := by rw [hγ0, swBBPush03_fst]
        have hw0z : euc4SndCLM (γ 0) = 0 := by rw [hγ0, swBBPush03_snd]
        have hM0z : swBBPush03MatApply (M u) 0 = 0 := by
          ext i; fin_cases i <;> simp [swBBPush03MatApply]
        simpa [hG0, hu0, hw0z, hM0z, hG_snd_eq] using h
      -- Because `supp(χ₂) ⊆ {χ₁ = 1}`, `(1 - χ₁ u) • A u dw + χ₁ u • M u dw = M u dw` ALWAYS!
      have hM_dw_z : swBBPush03MatApply (M u) dw = 0 := by
        by_cases hle : ‖u - c‖ ≤ R₁
        · have h1 : χ₁ u = 1 := swBBPush03RadCut_one_of_le (by linarith) hR₁c hle
          simpa [h1] using hcomb_z
        · push Not at hle
          have h2 : χ₂ u = 0 := swBBPush03RadCut_zero_of_ge hD0.le hDR₁ hle.le
          have hMA : M u = A u := by
            dsimp only [M]; rw [h2]
            exact swBBPush03_polarMat_zero (hdet u hu_out) (hw₀ u hu_out)
          rw [hMA, ← add_smul, sub_add_cancel, one_smul] at hcomb_z
          rw [hMA]; exact hcomb_z
      have hdetM : 0 < swBBPush03Det2 (M u) :=
        swBBPush03_polarMat_det_pos (swBBPush03RadCut_bounds D R₁ (u - c)).1
          (swBBPush03RadCut_bounds D R₁ (u - c)).2 (hdet u hu_out)
      have hdw_z : dw = 0 :=
        (swBBPush03_matApply_bijective_of_det_ne_zero hdetM.ne').1
          (hM_dw_z.trans (by ext i; fin_cases i <;> simp [swBBPush03MatApply]))
      -- With `dw = 0`, `v = (du, 0)` lies in the 2D core direction where `H₁(u', 0) = (u', 0)`!
      have hv_du : v = euc2ProdToEuc4 (du, 0) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]; exact congrArg euc2ProdToEuc4 (Prod.ext rfl hdw_z)
      have hHdu : fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (du, 0)) = euc2ProdToEuc4 (du, 0) := by
        let β : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u + t • du, 0)
        have hβ_d : HasDerivAt β (euc2ProdToEuc4 (du, 0)) (0 : ℝ) :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (((((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u).congr_deriv (one_smul ℝ du)).prodMk
              (hasDerivAt_const (0 : ℝ) (0 : Euc 2)))
        have hβ0 : β 0 = euc2ProdToEuc4 (u, 0) := by simp [β]
        have hEv : (H₁ ∘ β) =ᶠ[𝓝 (0 : ℝ)] β :=
          Filter.eventually_of_mem (hβ_d.continuousAt.preimage_mem_nhds (by rw [hβ0]; exact hU_open.mem_nhds hz_in))
            fun t ht => hH₁_core (u + t • du) (by simpa [β, swBBPush03_fst] using ht.1)
        have hHd'' : HasFDerivAt H₁ (fderiv ℝ H₁ (euc2ProdToEuc4 (u, 0))) (β 0) := by
          rw [hβ0]; exact hH_diff.hasFDerivAt
        have h1 := hHd''.comp_hasDerivAt (0 : ℝ) hβ_d
        have h2 : HasDerivAt (H₁ ∘ β) (euc2ProdToEuc4 (du, 0)) (0 : ℝ) := hβ_d.congr_of_eventuallyEq hEv
        exact h1.unique h2
      rw [hv_du, hHdu] at hv0
      exact sub_eq_zero.mp (hv_du.trans hv0)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Openness + compactness of `closedBall c R_mid × {0}` gives uniform `ε₀ > 0`!
  let K_core : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' closedBall c R_mid
  have hK_cpt : IsCompact K_core :=
    (isCompact_closedBall c R_mid).image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  let O_good : Set Euc4 :=
    {z ∈ U_dom | Function.Bijective (fderiv ℝ H₁ z)} ∩ (U_dom ∩ H₁ ⁻¹' W_open)
  have hO_open : IsOpen O_good :=
    (swBBPush03_isOpen_bijective_fderiv hU_open hH₁_cd).inter
      (hH₁_cd.continuousOn.isOpen_inter_preimage hU_open hW_open)
  have hK_sub : K_core ⊆ O_good := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hu_out : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hRo
    have hz : euc2ProdToEuc4 (u, 0) ∈ U_dom :=
      ⟨by rw [swBBPush03_fst]; exact hu_out, by rw [swBBPush03_snd, norm_zero]; exact hrG⟩
    refine ⟨⟨hz, hbij_core u hu⟩, hz, ?_⟩
    change H₁ (euc2ProdToEuc4 (u, 0)) ∈ W_open
    rw [hH₁_core u hu_out]
    exact hW_core u hu
  obtain ⟨δ, hδ0, hδsub⟩ := hK_cpt.exists_thickening_subset_open hO_open hK_sub
  let ε₀ : ℝ := min (δ / 2) (r_G / 4)
  have hε₀0 : 0 < ε₀ := lt_min (half_pos hδ0) (by linarith)
  refine ⟨H₁, ε₀, hε₀0, by linarith [min_le_right (δ / 2) (r_G / 4)],
    hH₁_cd, hH₁_core, hH₁_inner, hH₁_outer, fun u hu w hw => ?_⟩
  have hmem_th : euc2ProdToEuc4 (u, w) ∈ Metric.thickening δ K_core := by
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨u, hu, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
      ext k; fin_cases k <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hn : ‖euc2ProdToEuc4 (0, w)‖ = ‖w‖ := by
      have hsq : ‖euc2ProdToEuc4 (0, w)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, w)), norm_nonneg w]
    rw [hn]; linarith [min_le_left (δ / 2) (r_G / 4)]
  have hO := hδsub hmem_th
  exact ⟨hO.1.2, hO.2.2⟩

end LocalReframeEuc4

/-! ## Section 4: Global `SmoothCap4D b` Local Normal-Bundle Re-Framing Theorem -/

section SmoothCapReframe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Global `C^∞` radial normal scaling `S_rad (u, v) = (u, (ε + (1 - ε) * (1 - χ_bdy u)) • v)`,
equal to `(u, ε • v)` on `‖u‖ ≤ R_in`, `(u, v)` on `‖u‖ ≥ R_bdy`, and bijective `fderiv` everywhere. -/
private def swBBPush03RadScale (ε R_in R_bdy : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let v := euc4SndCLM z
  let ρ := ε + (1 - ε) * (1 - swBBPush03RadCut R_in R_bdy u)
  euc2ProdToEuc4 (u, ρ • v)

private lemma swBBPush03RadScale_contDiff (ε R_in R_bdy : ℝ) :
    ContDiff ℝ ∞ (swBBPush03RadScale ε R_in R_bdy) := by
  unfold swBBPush03RadScale
  have hρ : ContDiff ℝ ∞ (fun z : Euc4 =>
      ε + (1 - ε) * (1 - swBBPush03RadCut R_in R_bdy (euc4FstCLM z))) :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      ((swBBPush03RadCut_contDiff R_in R_bdy).comp euc4FstCLM.contDiff)))
  exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hρ.smul euc4SndCLM.contDiff))

private lemma swBBPush03RadScale_bij_fderiv {ε R_in R_bdy : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (z : Euc4) : Function.Bijective (fderiv ℝ (swBBPush03RadScale ε R_in R_bdy) z) := by
  let S := swBBPush03RadScale ε R_in R_bdy
  let ρfn : Euc 2 → ℝ := fun u => ε + (1 - ε) * (1 - swBBPush03RadCut R_in R_bdy u)
  have hρ_pos : ∀ u : Euc 2, 0 < ρfn u := fun u => by
    have hb := swBBPush03RadCut_bounds R_in R_bdy u
    dsimp only [ρfn]; nlinarith
  let Sinv : Euc4 → Euc4 := fun y => euc2ProdToEuc4 (euc4FstCLM y, (ρfn (euc4FstCLM y))⁻¹ • euc4SndCLM y)
  have hleft : ∀ y : Euc4, Sinv (S y) = y := fun y => by
    change Sinv (euc2ProdToEuc4 (euc4FstCLM y, ρfn (euc4FstCLM y) • euc4SndCLM y)) = y
    dsimp only [Sinv]
    rw [swBBPush03_fst, swBBPush03_snd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hS_diff : DifferentiableAt ℝ S z := (swBBPush03RadScale_contDiff ε R_in R_bdy).differentiable (by simp) z
  have hSinv_diff : DifferentiableAt ℝ Sinv (S z) := by
    have hρ_cd : ContDiff ℝ ∞ (fun y : Euc4 => ρfn (euc4FstCLM y)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.sub
        ((swBBPush03RadCut_contDiff R_in R_bdy).comp euc4FstCLM.contDiff)))
    have hcd : ContDiff ℝ ∞ Sinv :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
        ((hρ_cd.inv fun y => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
    exact hcd.differentiable (by simp) (S z)
  have hcomp : (fderiv ℝ Sinv (S z)).comp (fderiv ℝ S z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hSinv_diff hS_diff]
    have hEq : (Sinv ∘ S) = id := funext hleft
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ S z) := fun v₁ v₂ h => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    have h3 := congrArg (fderiv ℝ Sinv (S z)) h
    simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **UNIVERSAL LOCAL NORMAL-BUNDLE RE-FRAMING THEOREM (`swBBPush03_reframe_smoothCap_to_localChart`)**:
Given ANY `C : SmoothCap4D b`, ANY local regular chart `F_wall : Euc4 → M` on open `U_wall`
matching `C.disc.core` on `ball c R_out` (`closedBall c R_out ⊂ ball 0 R_bdy`, `R_bdy < 1`)
via a local coordinate pull-back `G : Euc4 → Euc4` (`F_wall (G z) = C.disc.extMap z`, `G (u, 0) = (u, 0)`),
and ANY closed `wall : Set M` disjoint from `C.disc.core '' (closedBall c R_mid \ ball c D)`:
automatically chooses normal sign `sgn_n ∈ {1, -1}` (matching orientation), scale `0 < ε ≤ 1`,
and a **new `C' : SmoothCap4D b`** such that:
1. **`C'.disc.core = C.disc.core`** (2D core 100% unchanged);
2. **POINTWISE 4D normal alignment on `closedBall c D × ClosedD2`**:
   `∀ u ∈ closedBall c D, ∀ v : ClosedD2, C'.disc.framing (u, v) = F_wall (euc2ProdToEuc4 (u, WithLp.toLp 2 ![sgn_n * (ε * v.1 0), ε * v.1 1]))`;
3. **Blending-collar clearance**:
   `∀ u ∈ closedBall c R_mid \ ball c D, ∀ v : ClosedD2, C'.disc.framing (u, v) ∉ wall`;
4. **Exterior radial scaling**: for all `u ∉ ball c R_mid` and all `v : ClosedD2`,
   `∃ ρ ∈ Set.Icc ε 1, C'.disc.framing (u, v) = C.disc.framing (u, ⟨ρ • v.1, ...⟩)` with `ρ = 1` on `R_bdy ≤ ‖u‖`! -/
theorem swBBPush03_reframe_smoothCap_to_localChart
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {c : Euc 2} {D R_mid R_out R_bdy r_G : ℝ}
    (hD0 : 0 < D) (hDR : D < R_mid) (hRo : R_mid < R_out)
    (hR_in : ‖c‖ + R_out < R_bdy) (hRb1 : R_bdy < 1) (hrG : 0 < r_G)
    {U_wall : Set Euc4} {F_wall : Euc4 → M}
    (hUw_open : IsOpen U_wall)
    (hFw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_wall U_wall)
    (hFw_bij : ∀ z ∈ U_wall, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall z) ∘ F_wall) z))
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    (hG_maps : ∀ z, ‖euc4FstCLM z - c‖ < R_out → ‖euc4SndCLM z‖ < r_G → G z ∈ U_wall)
    (hG_eq : ∀ z, ‖euc4FstCLM z - c‖ < R_out → ‖euc4SndCLM z‖ < r_G → F_wall (G z) = C.disc.extMap z)
    (hG_core : ∀ u : Euc 2, ‖u - c‖ < R_out → G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    {sgn_n φ₀ : ℝ} (hsgn : sgn_n = 1 ∨ sgn_n = -1)
    (hdet : ∀ u : Euc 2, ‖u - c‖ < R_out →
      0 < sgn_n * swBBPush03Det2 (swBBPush03NormJac G u))
    (hw₀ : ∀ u : Euc 2, ‖u - c‖ < R_out →
      let A := swBBPush03NormJac G u
      0 < Real.cos φ₀ * (sgn_n * A 0 0 + A 1 1) + Real.sin φ₀ * (A 1 0 - sgn_n * A 0 1))
    {wall : Set M} (hwall_cl : IsClosed wall)
    (hwall_collar : ∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (ε : ℝ) (ρ : Euc 2 → ℝ),
      0 < ε ∧ ε ≤ 1 ∧
      ContDiff ℝ ∞ ρ ∧
      (∀ u : Euc 2, ε ≤ ρ u ∧ ρ u ≤ 1) ∧
      (∀ u : Euc 2, R_bdy ≤ ‖u‖ → ρ u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![sgn_n * (ε * v.1 0), ε * v.1 1]))) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ z : Euc4, R_mid ≤ ‖euc4FstCLM z - c‖ →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z))) := by
  -- Pre-flip normal `v 0` by `sgn_n` so `G_pos` has positive normal determinant everywhere:
  let flip : Euc4 →L[ℝ] Euc4 := swBBPush03FlipCLM sgn_n
  have hsgn_sq : sgn_n ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hflip_inv : ∀ z : Euc4, flip (flip z) = z := swBBPush03FlipCLM_invol hsgn_sq
  let G_pos : Euc4 → Euc4 := flip ∘ G
  have hGpos_cd : ContDiffOn ℝ ∞ G_pos {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
    flip.contDiff.comp_contDiffOn hG_cd
  have hGpos_core : ∀ u : Euc 2, ‖u - c‖ < R_out → G_pos (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    intro u hu
    change flip (G (euc2ProdToEuc4 (u, 0))) = euc2ProdToEuc4 (u, 0)
    rw [hG_core u hu]
    exact swBBPush03FlipCLM_core sgn_n u
  have hGpos_jac : ∀ u : Euc 2, ‖u - c‖ < R_out →
      swBBPush03NormJac G_pos u 0 0 = sgn_n * swBBPush03NormJac G u 0 0 ∧
      swBBPush03NormJac G_pos u 0 1 = sgn_n * swBBPush03NormJac G u 0 1 ∧
      swBBPush03NormJac G_pos u 1 0 = swBBPush03NormJac G u 1 0 ∧
      swBBPush03NormJac G_pos u 1 1 = swBBPush03NormJac G u 1 1 := by
    intro u hu
    have hU_open : IsOpen {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
      (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
    have hz_in : euc2ProdToEuc4 (u, 0) ∈ {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
      ⟨by rw [swBBPush03_fst]; exact hu, by rw [swBBPush03_snd, norm_zero]; exact hrG⟩
    have hGd : DifferentiableAt ℝ G (euc2ProdToEuc4 (u, 0)) :=
      (hG_cd.contDiffAt (hU_open.mem_nhds hz_in)).differentiableAt (by simp)
    have hfc : fderiv ℝ G_pos (euc2ProdToEuc4 (u, 0)) = flip.comp (fderiv ℝ G (euc2ProdToEuc4 (u, 0))) := by
      dsimp only [G_pos]; rw [fderiv_comp _ flip.differentiableAt hGd, flip.fderiv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [swBBPush03NormJac, hfc, ContinuousLinearMap.comp_apply]
      exact (swBBPush03FlipCLM_snd_apply sgn_n _).1
    · simp only [swBBPush03NormJac, hfc, ContinuousLinearMap.comp_apply]
      exact (swBBPush03FlipCLM_snd_apply sgn_n _).1
    · simp only [swBBPush03NormJac, hfc, ContinuousLinearMap.comp_apply]
      exact (swBBPush03FlipCLM_snd_apply sgn_n _).2
    · simp only [swBBPush03NormJac, hfc, ContinuousLinearMap.comp_apply]
      exact (swBBPush03FlipCLM_snd_apply sgn_n _).2
  have hGpos_det : ∀ u : Euc 2, ‖u - c‖ < R_out → 0 < swBBPush03Det2 (swBBPush03NormJac G_pos u) := by
    intro u hu
    obtain ⟨h00, h01, h10, h11⟩ := hGpos_jac u hu
    have hEq : swBBPush03Det2 (swBBPush03NormJac G_pos u) = sgn_n * swBBPush03Det2 (swBBPush03NormJac G u) := by
      unfold swBBPush03Det2; rw [h00, h01, h10, h11]; ring
    rw [hEq]; exact hdet u hu
  have hGpos_w₀ : ∀ u : Euc 2, ‖u - c‖ < R_out →
      0 < Real.cos φ₀ * (swBBPush03NormJac G_pos u 0 0 + swBBPush03NormJac G_pos u 1 1) +
        Real.sin φ₀ * (swBBPush03NormJac G_pos u 1 0 - swBBPush03NormJac G_pos u 0 1) := by
    intro u hu
    obtain ⟨h00, h01, h10, h11⟩ := hGpos_jac u hu
    rw [h00, h01, h10, h11]; exact hw₀ u hu
  -- Build open target room `W_open ⊆ flip ⁻¹' U_wall` avoiding `Set.range b.map` and avoiding `wall` off `ball c D`:
  let F_pos : Euc4 → M := F_wall ∘ flip
  let U_pos : Set Euc4 := flip ⁻¹' U_wall
  have hUp_open : IsOpen U_pos := hUw_open.preimage flip.continuous
  have hFp_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pos U_pos :=
    hFw_cd.comp flip.contDiff.contMDiff.contMDiffOn fun _ hz => hz
  have hBdy_cl : IsClosed (Set.range b.map) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hAtt_cl : IsClosed (attachingRegion : Set StandardHandle) :=
      isClosed_eq (continuous_fst.subtype_val.dist continuous_const) continuous_const
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAtt_cl.isCompact
    exact (isCompact_range b.isEmbedding.continuous).isClosed
  let W_open : Set Euc4 := U_pos ∩ F_pos ⁻¹' ((Set.range b.map)ᶜ ∩ Kᶜ)
  have hW_open : IsOpen W_open :=
    hFp_cd.continuousOn.isOpen_inter_preimage hUp_open (hBdy_cl.isOpen_compl.inter hK_cl.isOpen_compl)
  have hW_core : ∀ u ∈ closedBall c R_mid, euc2ProdToEuc4 (u, 0) ∈ W_open := by
    intro u hu
    have hu_out : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hRo
    have hu_lt1 : ‖u‖ < 1 := by
      have h1 := norm_add_le (u - c) c; rw [sub_add_cancel] at h1; linarith
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
    have hup : euc2ProdToEuc4 (u, 0) ∈ U_pos := by
      have hGm := hG_maps (euc2ProdToEuc4 (u, 0))
        (by rw [swBBPush03_fst]; exact hu_out) (by rw [swBBPush03_snd, norm_zero]; exact hrG)
      rw [hG_core u hu_out] at hGm
      change flip (euc2ProdToEuc4 (u, 0)) ∈ U_wall
      rwa [swBBPush03FlipCLM_core]
    have hFpu : F_pos (euc2ProdToEuc4 (u, 0)) = C.disc.core uD := by
      have hGe := hG_eq (euc2ProdToEuc4 (u, 0))
        (by rw [swBBPush03_fst]; exact hu_out) (by rw [swBBPush03_snd, norm_zero]; exact hrG)
      rw [hG_core u hu_out] at hGe
      change F_wall (flip (euc2ProdToEuc4 (u, 0))) = C.disc.framing (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [swBBPush03FlipCLM_core, hGe,
        show euc2ProdToEuc4 (u, 0) = handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
        C.disc.extMap_eq]
    have hnot_bdy : F_pos (euc2ProdToEuc4 (u, 0)) ∉ Set.range b.map := by
      rw [hFpu]
      exact Set.disjoint_left.mp C.open_disj_bdy ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr hu_lt1, rfl⟩
    have hnot_K : F_pos (euc2ProdToEuc4 (u, 0)) ∉ K := by
      rw [hFpu]
      exact Set.disjoint_left.mp C.disc.disjoint_K ⟨(uD, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact ⟨hup, hnot_bdy, hnot_K⟩
  -- Apply Section 3 local normal-bundle re-framing to `G_pos`!
  obtain ⟨H₁, ε₀, hε₀0, h2ε₀, hH₁_cd, hH₁_core, hH₁_in, hH₁_out, hH₁_good⟩ :=
    swBBPush03_local_reframe_euc4 hD0 hDR hRo hrG hGpos_cd hGpos_core hGpos_det hGpos_w₀ hW_open hW_core
  -- Separate compact blending-collar wall clearance (ZERO `hltD` spillover!):
  have hUdom_open : IsOpen {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  let K_collar : Set Euc4 :=
    (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' (closedBall c R_mid \ ball c D)
  have hKcol_cpt : IsCompact K_collar :=
    ((isCompact_closedBall c R_mid).diff Metric.isOpen_ball).image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  let O_wall : Set Euc4 :=
    {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} ∩
      H₁ ⁻¹' (U_pos ∩ F_pos ⁻¹' wallᶜ)
  have hOwall_open : IsOpen O_wall :=
    hH₁_cd.continuousOn.isOpen_inter_preimage hUdom_open
      (hFp_cd.continuousOn.isOpen_inter_preimage hUp_open hwall_cl.isOpen_compl)
  have hKcol_sub : K_collar ⊆ O_wall := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hu_out : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) hRo
    have hu_lt1 : ‖u‖ < 1 := by
      have h1 := norm_add_le (u - c) c; rw [sub_add_cancel] at h1; linarith
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
    refine ⟨⟨by rw [swBBPush03_fst]; exact hu_out, by rw [swBBPush03_snd, norm_zero]; exact hrG⟩, ?_⟩
    change H₁ (euc2ProdToEuc4 (u, 0)) ∈ U_pos ∩ F_pos ⁻¹' wallᶜ
    rw [hH₁_core u hu_out]
    refine ⟨(hW_core u hu.1).1, ?_⟩
    have hGe := hG_eq (euc2ProdToEuc4 (u, 0))
      (by rw [swBBPush03_fst]; exact hu_out) (by rw [swBBPush03_snd, norm_zero]; exact hrG)
    rw [hG_core u hu_out] at hGe
    change F_wall (flip (euc2ProdToEuc4 (u, 0))) ∉ wall
    rw [swBBPush03FlipCLM_core, hGe,
      show euc2ProdToEuc4 (u, 0) = handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
      C.disc.extMap_eq]
    exact hwall_collar uD hu
  obtain ⟨δ_w, hδw0, hδw_sub⟩ := hKcol_cpt.exists_thickening_subset_open hOwall_open hKcol_sub
  let ε : ℝ := min (min (ε₀ / 2) (1 / 2)) (δ_w / 2)
  have hε0 : 0 < ε := lt_min (lt_min (half_pos hε₀0) (by norm_num)) (half_pos hδw0)
  have hε_le_1 : ε ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
  have h2ε_lt : 2 * ε ≤ ε₀ := by
    have h1 : ε ≤ ε₀ / 2 :=
      (min_le_left (min (ε₀ / 2) (1 / 2)) (δ_w / 2)).trans (min_le_left (ε₀ / 2) (1 / 2))
    linarith
  have hε_lt_dw : ε < δ_w := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδw0)
  -- Build global `C^∞` extension `extNew : Euc4 → M` gluing `F_pos ∘ H_cut ∘ S_rad` and `C.disc.extMap ∘ S_rad`:
  let R_in : ℝ := (‖c‖ + R_out + R_bdy) / 2
  have hRin_gt : ‖c‖ + R_out < R_in := by dsimp only [R_in]; linarith
  have hRin_lt : R_in < R_bdy := by dsimp only [R_in]; linarith
  let χ_v : Euc 2 → ℝ := fun v => swBBPush03RadCut (5 / 4) (3 / 2) v
  let R₁ := (D + R_mid) / 2
  let R_cut := (R₁ + R_mid) / 2
  let K_core : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' closedBall c R_mid
  have hK_cpt : IsCompact K_core :=
    (isCompact_closedBall c R_mid).image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hK_Up : K_core ⊆ U_pos := by
    rintro _ ⟨u, hu, rfl⟩; exact (hW_core u hu).1
  obtain ⟨δ_u, hδu0, hδu_sub⟩ := hK_cpt.exists_thickening_subset_open hUp_open hK_Up
  let O_cvx : Set Euc4 :=
    {z ∈ {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} |
      ‖G_pos z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖ < δ_u ∧
      ‖H₁ z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖ < δ_u}
  have hOcvx_open : IsOpen O_cvx := by
    have hsub1 : ContinuousOn (fun z => ‖G_pos z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖)
        {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
      (hGpos_cd.continuousOn.sub
        (euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousOn).norm
    have hsub2 : ContinuousOn (fun z => ‖H₁ z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖)
        {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} :=
      (hH₁_cd.continuousOn.sub
        (euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousOn).norm
    have hEq : O_cvx =
        ({z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} ∩
          (fun z => ‖G_pos z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖) ⁻¹' Set.Iio δ_u) ∩
        ({z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} ∩
          (fun z => ‖H₁ z - euc2ProdToEuc4 (euc4FstCLM z, 0)‖) ⁻¹' Set.Iio δ_u) := by
      ext z
      exact ⟨fun ⟨hz, h1, h2⟩ => ⟨⟨hz, h1⟩, ⟨hz, h2⟩⟩, fun ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩ => ⟨hz, h1, h2⟩⟩
    rw [hEq]
    exact (hsub1.isOpen_inter_preimage hUdom_open isOpen_Iio).inter
      (hsub2.isOpen_inter_preimage hUdom_open isOpen_Iio)
  have hK_Ocvx : K_core ⊆ O_cvx := by
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    have hu_out : ‖u - c‖ < R_out :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) hRo
    refine ⟨⟨by rw [swBBPush03_fst]; exact hu_out, by rw [swBBPush03_snd, norm_zero]; exact hrG⟩, ?_, ?_⟩
    · rw [hGpos_core u hu_out, swBBPush03_fst, sub_self, norm_zero]; exact hδu0
    · rw [hH₁_core u hu_out, swBBPush03_fst, sub_self, norm_zero]; exact hδu0
  obtain ⟨δ_c, hδc0, hδc_sub⟩ := hK_cpt.exists_thickening_subset_open hOcvx_open hK_Ocvx
  let ε' : ℝ := min ε (δ_c / 4)
  have hε'0 : 0 < ε' := lt_min hε0 (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_1 : ε' ≤ 1 := hε'_le_ε.trans hε_le_1
  have h2ε'_le : 2 * ε' ≤ ε₀ := by linarith
  have h2ε'_lt_rG : 2 * ε' < r_G := by linarith
  -- Define final smooth global map `extFinal : Euc4 → M` using `S_rad'` (with `ε'`) and `H_blend'`:
  let S_rad' := swBBPush03RadScale ε' R_in R_bdy
  let H_blend : Euc4 → Euc4 := fun z =>
    let u := euc4FstCLM z
    let v := euc4SndCLM z
    let w := ε' • v
    let s := χ_v v
    (1 - s) • G_pos (euc2ProdToEuc4 (u, w)) + s • H₁ (euc2ProdToEuc4 (u, w))
  let extFinal : Euc4 → M := fun z =>
    if ‖euc4FstCLM z - c‖ < R_mid ∧ ‖euc4SndCLM z‖ < 2 then F_pos (H_blend z)
    else C.disc.extMap (S_rad' z)
  have hSrad'_on_ball : ∀ z : Euc4, ‖euc4FstCLM z - c‖ < R_out →
      S_rad' z = euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z) := by
    intro z hz
    have hnorm : ‖euc4FstCLM z‖ ≤ R_in := by
      have h1 := norm_add_le (euc4FstCLM z - c) c; rw [sub_add_cancel] at h1; linarith
    have hcut : swBBPush03RadCut R_in R_bdy (euc4FstCLM z) = 1 :=
      swBBPush03RadCut_one_of_le (by linarith [norm_nonneg c]) hRin_lt hnorm
    simp [S_rad', swBBPush03RadScale, hcut]
  have hHb_in_Up : ∀ z : Euc4, ‖euc4FstCLM z - c‖ < R_mid → ‖euc4SndCLM z‖ < 2 →
      H_blend z ∈ U_pos := by
    intro z hu hv
    have hu_cb : euc4FstCLM z ∈ closedBall c R_mid := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.le
    have hw_norm : ‖ε' • euc4SndCLM z‖ < δ_c := by
      rw [norm_smul, Real.norm_of_nonneg hε'0.le]
      have : ε' ≤ δ_c / 4 := min_le_right _ _
      nlinarith [norm_nonneg (euc4SndCLM z)]
    have hmem_th : euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z) ∈ Metric.thickening δ_c K_core := by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (euc4FstCLM z, 0), ⟨euc4FstCLM z, hu_cb, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z) - euc2ProdToEuc4 (euc4FstCLM z, 0) =
          euc2ProdToEuc4 (0, ε' • euc4SndCLM z) := by ext k; fin_cases k <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (0, ε' • euc4SndCLM z)‖ = ‖ε' • euc4SndCLM z‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, ε' • euc4SndCLM z)‖ ^ 2 = ‖ε' • euc4SndCLM z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, ε' • euc4SndCLM z)), norm_nonneg (ε' • euc4SndCLM z)]
      rwa [hn]
    have hOc := hδc_sub hmem_th
    have hball_G : G_pos (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z)) ∈
        Metric.ball (euc2ProdToEuc4 (euc4FstCLM z, 0)) δ_u := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := hOc.2.1
      rwa [swBBPush03_fst] at h1
    have hball_H : H₁ (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z)) ∈
        Metric.ball (euc2ProdToEuc4 (euc4FstCLM z, 0)) δ_u := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := hOc.2.2
      rwa [swBBPush03_fst] at h1
    have hsb := swBBPush03RadCut_bounds (5 / 4) (3 / 2) (euc4SndCLM z)
    have hcvx := (convex_ball (euc2ProdToEuc4 (euc4FstCLM z, 0)) δ_u) hball_G hball_H
      (sub_nonneg.mpr hsb.2) hsb.1 (by ring)
    exact hδu_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (euc4FstCLM z, 0),
      ⟨euc4FstCLM z, hu_cb, rfl⟩, by simpa [Metric.mem_ball, H_blend, χ_v] using hcvx⟩)
  -- Check agreement on the overlap `R_cut < ‖u - c‖ < R_mid ∨ 3/2 < ‖v‖ < 2`:
  have hext_eq_outer : ∀ z : Euc4, (R_cut < ‖euc4FstCLM z - c‖ ∨ 3 / 2 < ‖euc4SndCLM z‖) →
      extFinal z = C.disc.extMap (S_rad' z) := by
    intro z hout
    by_cases hcond : ‖euc4FstCLM z - c‖ < R_mid ∧ ‖euc4SndCLM z‖ < 2
    · rw [show extFinal z = F_pos (H_blend z) by simp [extFinal, hcond]]
      have hHb_G : H_blend z = G_pos (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z)) := by
        rcases hout with hu_out | hv_out
        · dsimp only [H_blend]
          rw [hH₁_out _ hu_out.le, ← add_smul, sub_add_cancel, one_smul]
        · have hs0 : χ_v (euc4SndCLM z) = 0 :=
            swBBPush03RadCut_zero_of_ge (by norm_num) (by norm_num) hv_out.le
          simp [H_blend, hs0]
      rw [hHb_G]
      dsimp only [F_pos, G_pos, Function.comp]
      rw [hflip_inv, hSrad'_on_ball z (hcond.1.trans hRo)]
      have hw_lt : ‖ε' • euc4SndCLM z‖ < r_G := by
        rw [norm_smul, Real.norm_of_nonneg hε'0.le]; nlinarith [norm_nonneg (euc4SndCLM z)]
      exact hG_eq _ (by rw [swBBPush03_fst]; exact hcond.1.trans hRo)
        (by rw [swBBPush03_snd]; exact hw_lt)
    · simp [extFinal, hcond]
  -- Global `ContMDiff ∞` by two-open-set cover `O₁ ∪ O₂ = univ`!
  let O₁ : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_mid ∧ ‖euc4SndCLM z‖ < 2}
  let O₂ : Set Euc4 := {z : Euc4 | R_cut < ‖euc4FstCLM z - c‖ ∨ 3 / 2 < ‖euc4SndCLM z‖}
  have hO₁_open : IsOpen O₁ :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hO₂_open : IsOpen O₂ :=
    (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).union
      (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
  have hRcM : R_cut < R_mid := by dsimp only [R₁, R_cut]; linarith
  have hHb_cd : ContDiffOn ℝ ∞ H_blend O₁ := by
    have hmap : ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z)) :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.const_smul ε'))
    have hsub : ∀ z ∈ O₁, euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z) ∈
        {y : Euc4 | ‖euc4FstCLM y - c‖ < R_out ∧ ‖euc4SndCLM y‖ < r_G} := fun z hz => by
      refine ⟨by rw [swBBPush03_fst]; exact hz.1.trans hRo, ?_⟩
      rw [swBBPush03_snd, norm_smul, Real.norm_of_nonneg hε'0.le]
      nlinarith [hz.2, norm_nonneg (euc4SndCLM z)]
    have hχv_cd : ContDiff ℝ ∞ (fun z : Euc4 => χ_v (euc4SndCLM z)) :=
      (swBBPush03RadCut_contDiff (5 / 4) (3 / 2)).comp euc4SndCLM.contDiff
    exact ((contDiffOn_const.sub hχv_cd.contDiffOn).smul (hGpos_cd.comp hmap.contDiffOn hsub)).add
      (hχv_cd.contDiffOn.smul (hH₁_cd.comp hmap.contDiffOn hsub))
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extFinal := by
    intro z
    by_cases hz₁ : z ∈ O₁
    · have hEv : extFinal =ᶠ[𝓝 z] (F_pos ∘ H_blend) :=
        Filter.eventually_of_mem (hO₁_open.mem_nhds hz₁) fun y hy => by simp [extFinal, hy.1, hy.2]
      exact ((hFp_cd.comp hHb_cd.contMDiffOn fun y hy => hHb_in_Up y hy.1 hy.2).contMDiffAt
        (hO₁_open.mem_nhds hz₁)).congr_of_eventuallyEq hEv
    · have hz₂ : z ∈ O₂ := by
        by_cases h1 : ‖euc4FstCLM z - c‖ < R_mid
        · have h2 : ¬ (‖euc4SndCLM z‖ < 2) := fun h2 => hz₁ ⟨h1, h2⟩
          exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      have hEv : extFinal =ᶠ[𝓝 z] (C.disc.extMap ∘ S_rad') :=
        Filter.eventually_of_mem (hO₂_open.mem_nhds hz₂) fun y hy => hext_eq_outer y hy
      exact ((C.disc.contMDiff_extMap.comp (swBBPush03RadScale_contDiff ε' R_in R_bdy).contMDiff).contMDiffAt).congr_of_eventuallyEq hEv
  -- Exact evaluation on `StandardHandle` (`‖v‖ ≤ 1 < 5/4`):
  have hext_on_inner : ∀ z : Euc4, ‖euc4FstCLM z - c‖ < R_mid → ‖euc4SndCLM z‖ < 5 / 4 →
      extFinal z = F_pos (H₁ (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z))) := by
    intro z hu hv
    have hcond : ‖euc4FstCLM z - c‖ < R_mid ∧ ‖euc4SndCLM z‖ < 2 := ⟨hu, by linarith⟩
    have hs1 : χ_v (euc4SndCLM z) = 1 :=
      swBBPush03RadCut_one_of_le (by norm_num) (by norm_num) hv.le
    simp [extFinal, hcond, H_blend, hs1]
  have hbij_new : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extFinal (handleToEuc4 p)) ∘ extFinal) (handleToEuc4 p)) := by
    intro p
    let z := handleToEuc4 p
    have hv1 : ‖euc4SndCLM z‖ ≤ 1 := by
      rw [swBBPush03_snd_handle]; exact mem_closedBall_zero_iff.mp p.2.2
    by_cases hu : ‖euc4FstCLM z - c‖ < R_mid
    · let O_in : Set Euc4 := {y : Euc4 | ‖euc4FstCLM y - c‖ < R_mid ∧ ‖euc4SndCLM y‖ < 5 / 4}
      have hOin_open : IsOpen O_in :=
        (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
      have hz_in : z ∈ O_in := ⟨hu, by linarith⟩
      let sc : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ε' • euc4SndCLM))
      have hEv : (chartAt Euc4 (extFinal z) ∘ extFinal) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_pos (H₁ (sc z))) ∘ F_pos) ∘ (H₁ ∘ sc)) :=
        Filter.eventually_of_mem (hOin_open.mem_nhds hz_in) fun y hy => by
          have hy_eq := hext_on_inner y hy.1 hy.2
          have hz_eq := hext_on_inner z hz_in.1 hz_in.2
          simp only [Function.comp, hy_eq, hz_eq]
          rfl
      rw [hEv.fderiv_eq]
      have hsc_bij : Function.Bijective sc := by
        let sc_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ε'⁻¹ • euc4SndCLM))
        have hl : ∀ x, sc_inv (sc x) = x := fun x => by
          change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM x, ε' • euc4SndCLM x)),
            ε'⁻¹ • euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM x, ε' • euc4SndCLM x))) = x
          rw [swBBPush03_fst, swBBPush03_snd, smul_smul, inv_mul_cancel₀ hε'0.ne', one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod x
        have hr : ∀ x, sc (sc_inv x) = x := fun x => by
          change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM x, ε'⁻¹ • euc4SndCLM x)),
            ε' • euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM x, ε'⁻¹ • euc4SndCLM x))) = x
          rw [swBBPush03_fst, swBBPush03_snd, smul_smul, mul_inv_cancel₀ hε'0.ne', one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod x
        exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩
      have hu_cb : euc4FstCLM z ∈ closedBall c R_mid := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.le
      have hw_le : ‖ε' • euc4SndCLM z‖ ≤ ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg hε'0.le]; nlinarith [hv1, hε'0, h2ε'_le]
      have hgood := hH₁_good (euc4FstCLM z) hu_cb (ε' • euc4SndCLM z) hw_le
      have hH₁_in_Up : H₁ (sc z) ∈ U_pos := hgood.2.1
      have hH₁_diff : DifferentiableAt ℝ H₁ (sc z) :=
        (hH₁_cd.contDiffAt (hUdom_open.mem_nhds
          ⟨by change ‖euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z)) - c‖ < R_out
              rw [swBBPush03_fst]; exact hu.trans hRo,
           by change ‖euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, ε' • euc4SndCLM z))‖ < r_G
              rw [swBBPush03_snd]; exact lt_of_le_of_lt hw_le (by linarith)⟩)).differentiableAt (by simp)
      have hFp_diff : DifferentiableAt ℝ (chartAt Euc4 (F_pos (H₁ (sc z))) ∘ F_pos) (H₁ (sc z)) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFp_cd.contMDiffAt (hUp_open.mem_nhds hH₁_in_Up)))).differentiableAt (by simp)
      have hFp_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_pos (H₁ (sc z))) ∘ F_pos) (H₁ (sc z))) := by
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_wall (flip (H₁ (sc z)))) ∘ F_wall) ∘ flip) (H₁ (sc z)))
        have hFw_d : DifferentiableAt ℝ (chartAt Euc4 (F_wall (flip (H₁ (sc z)))) ∘ F_wall) (flip (H₁ (sc z))) :=
          (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFw_cd.contMDiffAt (hUw_open.mem_nhds hH₁_in_Up)))).differentiableAt (by simp)
        rw [fderiv_comp _ hFw_d flip.differentiableAt, flip.fderiv]
        exact (hFw_bij _ hH₁_in_Up).comp ⟨Function.LeftInverse.injective hflip_inv, Function.RightInverse.surjective hflip_inv⟩
      rw [fderiv_comp z hFp_diff (hH₁_diff.comp z sc.differentiableAt),
        fderiv_comp z hH₁_diff sc.differentiableAt, sc.fderiv]
      exact hFp_bij.comp (hgood.1.comp hsc_bij)
    · push Not at hu
      have hz₂ : z ∈ O₂ := Or.inl (lt_of_lt_of_le hRcM hu)
      have hEv : (chartAt Euc4 (extFinal z) ∘ extFinal) =ᶠ[𝓝 z]
          ((chartAt Euc4 (C.disc.extMap (S_rad' z)) ∘ C.disc.extMap) ∘ S_rad') :=
        Filter.eventually_of_mem (hO₂_open.mem_nhds hz₂) fun y hy => by
          simp only [Function.comp, hext_eq_outer y hy, hext_eq_outer z hz₂]
      rw [hEv.fderiv_eq]
      -- `S_rad' z` is a `StandardHandle` point (scaled normal `ρ • p.2`, `0 ≤ ρ ≤ 1`):
      let ρ := ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy p.1.1)
      have hρb : 0 ≤ ρ ∧ ρ ≤ 1 := by
        have hb := swBBPush03RadCut_bounds R_in R_bdy p.1.1
        dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
      let q : StandardHandle := (p.1, ⟨ρ • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρb.1]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
      have hSq : S_rad' z = handleToEuc4 q := by
        change euc2ProdToEuc4 (euc4FstCLM z,
          (ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy (euc4FstCLM z))) • euc4SndCLM z) =
          euc2ProdToEuc4 (p.1.1, ρ • p.2.1)
        rw [swBBPush03_fst_handle, swBBPush03_snd_handle]
      have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S_rad' z)) ∘ C.disc.extMap) (S_rad' z) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hS_diff : DifferentiableAt ℝ S_rad' z :=
        (swBBPush03RadScale_contDiff ε' R_in R_bdy).differentiable (by simp) z
      rw [fderiv_comp z hC_diff hS_diff, hSq]
      exact (C.bij_fderiv q).comp (swBBPush03RadScale_bij_fderiv hε'0 hε'_le_1 z)
  -- Construct `C' : SmoothCap4D b`!
  let framing' : C(StandardHandle, M) :=
    ⟨fun p => extFinal (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  have hagree : ∀ p : attachingRegion, framing' p.1 = b.map p := fun p => by
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hdist : R_cut < ‖(p.1.1 : Euc 2) - c‖ := by
      have h1 := norm_add_le ((p.1.1 : Euc 2) - c) c; rw [sub_add_cancel, hnorm] at h1; linarith
    have hout : handleToEuc4 p.1 ∈ O₂ :=
      Or.inl (by rw [swBBPush03_fst_handle]; exact hdist)
    change extFinal (handleToEuc4 p.1) = b.map p
    rw [hext_eq_outer _ hout]
    have hcut : swBBPush03RadCut R_in R_bdy (p.1.1 : Euc 2) = 0 :=
      swBBPush03RadCut_zero_of_ge (by linarith [norm_nonneg c]) hRin_lt (by linarith)
    have hSeq : S_rad' (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      change euc2ProdToEuc4 (euc4FstCLM (handleToEuc4 p.1),
        (ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy (euc4FstCLM (handleToEuc4 p.1)))) •
          euc4SndCLM (handleToEuc4 p.1)) = handleToEuc4 p.1
      rw [swBBPush03_fst_handle, swBBPush03_snd_handle, hcut]
      have h1 : ε' + (1 - ε') * (1 - 0) = 1 := by ring
      rw [h1, one_smul]; rfl
    rw [hSeq, C.disc.extMap_eq, C.disc.agrees_boundary]
  have hopen_disj : Disjoint (framing' '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hb_mem
    let z := handleToEuc4 p
    have hv1 : ‖euc4SndCLM z‖ ≤ 1 := by
      rw [swBBPush03_snd_handle]; exact mem_closedBall_zero_iff.mp p.2.2
    by_cases hu : ‖euc4FstCLM z - c‖ < R_mid
    · have heq := hext_on_inner z hu (by linarith)
      change extFinal z ∈ Set.range b.map at hb_mem
      rw [heq] at hb_mem
      have hgood := hH₁_good (euc4FstCLM z) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.le)
        (ε' • euc4SndCLM z) (by rw [norm_smul, Real.norm_of_nonneg hε'0.le]; nlinarith [hv1, hε'0, h2ε'_le])
      exact hgood.2.2.1 hb_mem
    · push Not at hu
      have hz₂ : z ∈ O₂ := Or.inl (lt_of_lt_of_le hRcM hu)
      change extFinal z ∈ Set.range b.map at hb_mem
      rw [hext_eq_outer z hz₂] at hb_mem
      let ρ := ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy p.1.1)
      have hρb : 0 ≤ ρ ∧ ρ ≤ 1 := by
        have hb := swBBPush03RadCut_bounds R_in R_bdy p.1.1
        dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
      let q : StandardHandle := (p.1, ⟨ρ • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρb.1]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
      have hSq : S_rad' z = handleToEuc4 q := by
        change euc2ProdToEuc4 (euc4FstCLM z,
          (ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy (euc4FstCLM z))) • euc4SndCLM z) =
          euc2ProdToEuc4 (p.1.1, ρ • p.2.1)
        rw [swBBPush03_fst_handle, swBBPush03_snd_handle]
      rw [hSq, C.disc.extMap_eq] at hb_mem
      exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, hp, rfl⟩ hb_mem
  have hdisj_K : Disjoint (Set.range framing') K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK_mem
    let z := handleToEuc4 p
    have hv1 : ‖euc4SndCLM z‖ ≤ 1 := by
      rw [swBBPush03_snd_handle]; exact mem_closedBall_zero_iff.mp p.2.2
    by_cases hu : ‖euc4FstCLM z - c‖ < R_mid
    · have heq := hext_on_inner z hu (by linarith)
      change extFinal z ∈ K at hK_mem
      rw [heq] at hK_mem
      have hgood := hH₁_good (euc4FstCLM z) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.le)
        (ε' • euc4SndCLM z) (by rw [norm_smul, Real.norm_of_nonneg hε'0.le]; nlinarith [hv1, hε'0, h2ε'_le])
      exact hgood.2.2.2 hK_mem
    · push Not at hu
      have hz₂ : z ∈ O₂ := Or.inl (lt_of_lt_of_le hRcM hu)
      change extFinal z ∈ K at hK_mem
      rw [hext_eq_outer z hz₂] at hK_mem
      let ρ := ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy p.1.1)
      have hρb : 0 ≤ ρ ∧ ρ ≤ 1 := by
        have hb := swBBPush03RadCut_bounds R_in R_bdy p.1.1
        dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
      let q : StandardHandle := (p.1, ⟨ρ • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρb.1]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
      have hSq : S_rad' z = handleToEuc4 q := by
        change euc2ProdToEuc4 (euc4FstCLM z,
          (ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy (euc4FstCLM z))) • euc4SndCLM z) =
          euc2ProdToEuc4 (p.1.1, ρ • p.2.1)
        rw [swBBPush03_fst_handle, swBBPush03_snd_handle]
      rw [hSq, C.disc.extMap_eq] at hK_mem
      exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK_mem
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn framing' U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (extFinal z₀)
    have hcomp_at : ContDiffAt ℝ ∞ (e ∘ extFinal) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (extFinal z₀))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 (extFinal z₀)))).comp z₀ hext_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ extFinal) z₀).toLinearMap (hbij_new p)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ extFinal) (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ extFinal) z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ extFinal) hfd (by simp)
    refine ⟨handleToEuc4 ⁻¹' ph.source,
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
        (ph.open_source.mem_nhds (hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp))),
      fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective
      (ph.injOn hq₁ hq₂ (by change e (extFinal (handleToEuc4 q₁)) = e (extFinal (handleToEuc4 q₂)); exact congrArg e hEq))
  let C' : SmoothCap4D b :=
    { disc := ⟨⟨framing', hagree, hdisj_K, hloc_inj⟩, extFinal, hext_cd, fun _ => rfl⟩
      bij_fderiv := hbij_new
      open_disj_bdy := hopen_disj }
  let ρ_fn : Euc 2 → ℝ := fun u => ε' + (1 - ε') * (1 - swBBPush03RadCut R_in R_bdy u)
  have hρ_cd : ContDiff ℝ ∞ ρ_fn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub (swBBPush03RadCut_contDiff R_in R_bdy)))
  have hρ_bounds : ∀ u : Euc 2, ε' ≤ ρ_fn u ∧ ρ_fn u ≤ 1 := fun u => by
    have hb := swBBPush03RadCut_bounds R_in R_bdy u
    dsimp only [ρ_fn]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_bdy : ∀ u : Euc 2, R_bdy ≤ ‖u‖ → ρ_fn u = 1 := fun u hRb => by
    have hcut : swBBPush03RadCut R_in R_bdy u = 0 :=
      swBBPush03RadCut_zero_of_ge (by linarith [norm_nonneg c]) hRin_lt hRb
    dsimp only [ρ_fn]; rw [hcut]; ring
  refine ⟨C', ε', ρ_fn, hε'0, hε'_le_1, hρ_cd, hρ_bounds, hρ_bdy, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact same 2D core:
    intro u
    let z := handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change extFinal z = C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h0 : euc4SndCLM z = 0 := swBBPush03_snd_handle _
    have hu0 : euc4FstCLM z = u.1 := swBBPush03_fst_handle _
    by_cases hu : ‖u.1 - c‖ < R_mid
    · rw [hext_on_inner z (by rwa [hu0]) (by rw [h0, norm_zero]; norm_num)]
      rw [h0, smul_zero, hu0, hH₁_core u.1 (hu.trans hRo)]
      dsimp only [F_pos, Function.comp]
      rw [swBBPush03FlipCLM_core, ← hG_core u.1 (hu.trans hRo),
        hG_eq _ (by rw [swBBPush03_fst]; exact hu.trans hRo)
          (by rw [swBBPush03_snd, norm_zero]; exact hrG),
        show euc2ProdToEuc4 (u.1, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
        C.disc.extMap_eq]
    · push Not at hu
      rw [hext_eq_outer z (Or.inl (by rw [hu0]; exact lt_of_lt_of_le hRcM hu))]
      have hSz : S_rad' z = z := by
        change euc2ProdToEuc4 (euc4FstCLM z, ρ_fn (euc4FstCLM z) • euc4SndCLM z) = z
        rw [hu0, h0, smul_zero]; rfl
      rw [hSz, C.disc.extMap_eq]
  · -- (2) Pointwise 4D normal alignment on `closedBall c D × ClosedD2`:
    intro u hu v
    let z := handleToEuc4 (u, v)
    have hu_le : ‖u.1 - c‖ ≤ D := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hu0 : euc4FstCLM z = u.1 := swBBPush03_fst_handle _
    have hv0 : euc4SndCLM z = v.1 := swBBPush03_snd_handle _
    change extFinal z = _
    rw [hext_on_inner z (by rw [hu0]; exact hu_le.trans_lt hDR)
      (by rw [hv0]; exact lt_of_le_of_lt hv1 (by norm_num : (1 : ℝ) < 5 / 4))]
    rw [hu0, hv0, hH₁_in u.1 hu_le]
    dsimp only [F_pos, Function.comp]
    rw [swBBPush03FlipCLM_euc2Prod]
    simp only [PiLp.smul_apply, smul_eq_mul]
  · -- (3) Blending-collar clearance on `closedBall c R_mid \ ball c D × ClosedD2`:
    intro u hu v
    let z := handleToEuc4 (u, v)
    have hu_le : ‖u.1 - c‖ ≤ R_mid := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hu0 : euc4FstCLM z = u.1 := swBBPush03_fst_handle _
    have hv0 : euc4SndCLM z = v.1 := swBBPush03_snd_handle _
    have hmem_col : euc2ProdToEuc4 (u.1, ε' • v.1) ∈ Metric.thickening δ_w K_collar := by
      rw [Metric.mem_thickening_iff]
      refine ⟨euc2ProdToEuc4 (u.1, 0), ⟨u.1, hu, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u.1, ε' • v.1) - euc2ProdToEuc4 (u.1, 0) = euc2ProdToEuc4 (0, ε' • v.1) := by
        ext k; fin_cases k <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hn : ‖euc2ProdToEuc4 (0, ε' • v.1)‖ = ‖ε' • v.1‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, ε' • v.1)‖ ^ 2 = ‖ε' • v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, ε' • v.1)), norm_nonneg (ε' • v.1)]
      rw [hn, norm_smul, Real.norm_of_nonneg hε'0.le]
      have : ε' * ‖v.1‖ ≤ ε' := by nlinarith
      linarith [hε'_le_ε, hε_lt_dw]
    have hOw : F_pos (H₁ (euc2ProdToEuc4 (u.1, ε' • v.1))) ∉ wall := (hδw_sub hmem_col).2.2
    by_cases hlt : ‖u.1 - c‖ < R_mid
    · change extFinal z ∉ wall
      rw [hext_on_inner z (by rwa [hu0])
        (by rw [hv0]; exact lt_of_le_of_lt hv1 (by norm_num : (1 : ℝ) < 5 / 4))]
      rwa [hu0, hv0]
    · push Not at hlt
      change extFinal z ∉ wall
      rw [hext_eq_outer z (Or.inl (by rw [hu0]; exact lt_of_lt_of_le hRcM hlt))]
      have hSz : S_rad' z = euc2ProdToEuc4 (u.1, ε' • v.1) := by
        simpa [hu0, hv0] using hSrad'_on_ball z (by rw [hu0]; exact hu_le.trans_lt hRo)
      rw [hSz, ← hG_eq _ (by rw [swBBPush03_fst]; exact hu_le.trans_lt hRo)
        (by rw [swBBPush03_snd, norm_smul, Real.norm_of_nonneg hε'0.le]; nlinarith [h2ε'_lt_rG, hε'0])]
      rw [hH₁_out u.1 (lt_of_lt_of_le hRcM hlt).le (ε' • v.1)] at hOw
      dsimp only [F_pos, G_pos, Function.comp] at hOw
      rwa [hflip_inv] at hOw
  · -- (4) Exterior radial scaling outside `ball c R_mid` on ALL of `Euc4`:
    intro z hu_ge
    exact hext_eq_outer z (Or.inl (lt_of_lt_of_le hRcM hu_ge))

end SmoothCapReframe

#print axioms swBBPush03_polarMat_det_pos
#print axioms swBBPush03_isOpen_bijective_fderiv
#print axioms swBBPush03_local_reframe_euc4
#print axioms swBBPush03_reframe_smoothCap_to_localChart

end Poincare4DModern.Core
