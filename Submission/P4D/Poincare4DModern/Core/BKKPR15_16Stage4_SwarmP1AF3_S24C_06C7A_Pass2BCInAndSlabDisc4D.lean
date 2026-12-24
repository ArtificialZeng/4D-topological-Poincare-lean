import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02C_Pass2BFullClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C7A: Smooth Narrow Slab-Disc & `c_in`-Guarded Pass 2B Driver
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C7A_Pass2BCInAndSlabDisc4D`)

Self-contained geometric primitives built strictly over already-compiled `.olean` modules:
1. **`s24c_06c7a_exists_narrowSlab_disc`**: explicit closed-form `C^∞` `EmbeddedDisc2D` inside
   `D_q.openImg` covering `{((w 0 + w 1)/2)² + ((w 0 - w 1)/2)² ≤ R_0², 0 ≤ (w 0 - w 1)/2 ≤ h}`
   strictly inside `D_nar.φ '' ball 0 1`, landing in `{s² + y² < ((R_0 + R_1)/2)², -δ < y < h + δ}`,
   and dodging any finite point set `pts : Fin g → Euc 2` from `D_nar.φ '' sphere 0 1`.
2. **`s24c_06c7a_narrowSlab_subset_thickening`**: places `D_nar.openImg` inside
   `D_q.φ '' Metric.thickening d cdx24P2ConvexQuarterGuard` for any `0 < d ≤ 1 / 32`.
3. **`s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn`**: two-tier Pass 2B driver (`< 7/20 * R → < 2/5 * R`)
   requiring `Sub24TrimConvexBaseGuard` only at the inner shell threshold `c_in` (e.g. `1 / 512`),
   outputting literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Explicit Closed-Form `C^∞` Narrow Slab-Disc -/

section NarrowSlabDisc

private def s24cSquash (t : ℝ) : ℝ := t / Real.sqrt (1 + t ^ 2)

private def s24cSquashInv (s : ℝ) : ℝ := s / Real.sqrt (1 - s ^ 2)

private lemma s24cSquash_abs_lt_one (t : ℝ) : |s24cSquash t| < 1 := by
  unfold s24cSquash
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  have hsq : |t| ^ 2 < Real.sqrt (1 + t ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [abs_nonneg t]

private lemma s24cSquash_leftInv (t : ℝ) : s24cSquashInv (s24cSquash t) = t := by
  unfold s24cSquash s24cSquashInv
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden
  have h1 : 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt.ne']

private lemma s24cSquash_rightInv {s : ℝ} (hs : |s| < 1) : s24cSquash (s24cSquashInv s) = s := by
  unfold s24cSquash s24cSquashInv
  have hden : 0 < 1 - s ^ 2 := by
    have : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  have hsqrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hden
  have h1 : 1 + (s / Real.sqrt (1 - s ^ 2)) ^ 2 = 1 / (1 - s ^ 2) := by
    rw [div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt.ne']

private lemma contDiff_s24cSquash : ContDiff ℝ ∞ s24cSquash := by
  unfold s24cSquash
  refine contDiff_id.div ?_ (fun t => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2)).ne')
  rw [contDiff_iff_contDiffAt]; intro t
  exact (Real.contDiffAt_sqrt (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)).comp t
    ((contDiff_const.add (contDiff_id.pow 2)).contDiffAt)

private lemma contDiffOn_s24cSquashInv : ContDiffOn ℝ ∞ s24cSquashInv (Set.Ioo (-1 : ℝ) 1) := by
  unfold s24cSquashInv
  have hden : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1 - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  refine contDiffOn_id.div ?_ (fun s hs => (Real.sqrt_pos.mpr (hden s hs)).ne')
  intro s hs
  exact ((Real.contDiffAt_sqrt (hden s hs).ne').comp s
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt)).contDiffWithinAt

private lemma s24cSquashInv_abs_le {s r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : |s| ≤ r) :
    |s24cSquashInv s| ≤ r / Real.sqrt (1 - r ^ 2) := by
  unfold s24cSquashInv
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 1 - r ^ 2 ≤ 1 - s ^ 2 := by
    have : s ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  have hs1 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1
  rw [abs_div, abs_of_pos hs1]
  exact div_le_div₀ hr0 hs hr_sq (Real.sqrt_le_sqrt h2)

private lemma s24c_contDiff_euc2_pair {f₀ f₁ : Euc 2 → ℝ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun v : Euc 2 => (WithLp.toLp 2 ![f₀ v, f₁ v] : Euc 2)) := by
  have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => (fun i : Fin 2 => ![f₀ v, f₁ v] i)) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma s24c_contDiffOn_euc2_pair {S : Set (Euc 2)} {f₀ f₁ : Euc 2 → ℝ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hf₁ : ContDiffOn ℝ ∞ f₁ S) :
    ContDiffOn ℝ ∞ (fun v : Euc 2 => (WithLp.toLp 2 ![f₀ v, f₁ v] : Euc 2)) S := by
  have hpi : ContDiffOn ℝ ∞ (fun v : Euc 2 => (fun i : Fin 2 => ![f₀ v, f₁ v] i)) S := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

set_option maxHeartbeats 1200000 in
/-- Explicit closed-form `C^∞` narrow slab-disc inside `D_q.openImg` dodging any finite point list
from its unit boundary circle `D_nar.φ '' sphere 0 1`. -/
theorem s24c_06c7a_exists_narrowSlab_disc
    (D_q : EmbeddedDisc2D)
    {R_0 R_1 h δ : ℝ}
    (hR0 : 0 < R_0) (hR01 : R_0 < R_1) (hR1 : R_1 ≤ 1 / 2)
    (hh0 : 0 < h) (hδ0 : 0 < δ) (hhδ : h + δ ≤ (R_0 + R_1) / 4)
    {g : ℕ} (pts : Fin g → Euc 2) :
    ∃ D_nar : EmbeddedDisc2D,
      D_nar.openImg ⊆ D_q.openImg ∧
      (∀ u ∈ D_nar.openImg,
        let w := D_q.φ_inv u
        ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 < ((R_0 + R_1) / 2) ^ 2 ∧
        -δ < (w 0 - w 1) / 2 ∧ (w 0 - w 1) / 2 < h + δ) ∧
      (∀ w : Euc 2,
        ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 ≤ R_0 ^ 2 →
        0 ≤ (w 0 - w 1) / 2 → (w 0 - w 1) / 2 ≤ h →
        D_q.φ w ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1) ∧
      (∀ j : Fin g, pts j ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1 ∨ pts j ∉ D_nar.disc) := by
  let A : ℝ := (R_0 + R_1) / 2
  have hA_gt : R_0 < A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := hR0.trans hA_gt
  have hA_le : A ≤ 1 / 2 := by dsimp only [A]; linarith
  have hhd_A : h + δ ≤ A / 2 := by dsimp only [A]; linarith
  let r_max : ℝ := max (R_0 / A) ((h / 2) / (h / 2 + δ))
  have hr_pos : 0 < r_max := lt_of_lt_of_le (div_pos hR0 hA_pos) (le_max_left _ _)
  have hr_lt1 : r_max < 1 :=
    max_lt ((div_lt_one hA_pos).mpr hA_gt) ((div_lt_one (by linarith)).mpr (by linarith))
  have h1mr : 0 < 1 - r_max ^ 2 := by nlinarith
  let M : ℝ := 4 * (r_max / Real.sqrt (1 - r_max ^ 2)) + 1
  have hM_pos : 0 < M := by positivity
  let U_slab : Set (Euc 2) :=
    {w : Euc 2 | ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 < A ^ 2 ∧
      -δ < (w 0 - w 1) / 2 ∧ (w 0 - w 1) / 2 < h + δ}
  have hUslab_open : IsOpen U_slab := by
    have hc0 : Continuous (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hc1 : Continuous (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hs : Continuous (fun w : Euc 2 => (w 0 + w 1) / 2) := (hc0.add hc1).div_const 2
    have hy : Continuous (fun w : Euc 2 => (w 0 - w 1) / 2) := (hc0.sub hc1).div_const 2
    exact (isOpen_lt ((hs.pow 2).add (hy.pow 2)) continuous_const).inter
      ((isOpen_lt continuous_const hy).inter (isOpen_lt hy continuous_const))
  have hUslab_ball2 : U_slab ⊆ Metric.ball (0 : Euc 2) 2 := fun w hw => by
    rw [mem_ball_zero_iff]
    have hsq : ‖w‖ ^ 2 = 2 * (((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hlt : ‖w‖ ^ 2 < 4 := by nlinarith [hw.1]
    nlinarith [norm_nonneg w]
  let slabFwd : ℝ → Euc 2 → Euc 2 := fun τ v =>
    let x := s24cSquash (M * τ * v 0)
    let y := h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1)
    let s := x * Real.sqrt (A ^ 2 - y ^ 2)
    WithLp.toLp 2 ![s + y, s - y]
  let slabInv : ℝ → Euc 2 → Euc 2 := fun τ w =>
    let s := (w 0 + w 1) / 2
    let y := (w 0 - w 1) / 2
    let x := s / Real.sqrt (A ^ 2 - y ^ 2)
    WithLp.toLp 2 ![s24cSquashInv x / (M * τ),
      s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)]
  let badFin : Finset ℝ := Finset.univ.image fun j : Fin g => ‖slabInv 1 (D_q.φ_inv (pts j))‖
  obtain ⟨τ, hτ_mem, hτ_good⟩ :=
    ((Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).sdiff (Finset.finite_toSet badFin)).nonempty
  have hτ_pos : 0 < τ := by linarith [hτ_mem.1]
  have hMτ_pos : 0 < M * τ := mul_pos hM_pos hτ_pos
  have hFwd_mem : ∀ v : Euc 2, slabFwd τ v ∈ U_slab := fun v => by
    dsimp only [slabFwd, U_slab]
    set x := s24cSquash (M * τ * v 0)
    set q := s24cSquash (M * τ * v 1)
    set y := h / 2 + (h / 2 + δ) * q
    set s := x * Real.sqrt (A ^ 2 - y ^ 2)
    have hx : |x| < 1 := s24cSquash_abs_lt_one _
    have hq : |q| < 1 := s24cSquash_abs_lt_one _
    have hy_lo : -δ < y := by dsimp only [y]; nlinarith only [(abs_lt.mp hq).1, hh0, hδ0]
    have hy_hi : y < h + δ := by dsimp only [y]; nlinarith only [(abs_lt.mp hq).2, hh0, hδ0]
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hy_lo, hy_hi, hh0, hδ0, hhd_A, hA_pos]
    change ((s + y + (s - y)) / 2) ^ 2 + ((s + y - (s - y)) / 2) ^ 2 < A ^ 2 ∧
      -δ < (s + y - (s - y)) / 2 ∧ (s + y - (s - y)) / 2 < h + δ
    have hs_eq : (s + y + (s - y)) / 2 = s := by ring
    have hy_eq : (s + y - (s - y)) / 2 = y := by ring
    rw [hs_eq, hy_eq]
    refine ⟨?_, hy_lo, hy_hi⟩
    have hx2 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith only [hx, abs_nonneg x]
    change (x * Real.sqrt (A ^ 2 - y ^ 2)) ^ 2 + y ^ 2 < A ^ 2
    rw [mul_pow, Real.sq_sqrt hAy.le]; nlinarith only [hx2, hAy]
  have hFwd_left : ∀ v : Euc 2, slabInv τ (slabFwd τ v) = v := fun v => by
    dsimp only [slabFwd, slabInv]
    set x := s24cSquash (M * τ * v 0)
    set q := s24cSquash (M * τ * v 1)
    set y := h / 2 + (h / 2 + δ) * q
    set s := x * Real.sqrt (A ^ 2 - y ^ 2)
    have hq : |q| < 1 := s24cSquash_abs_lt_one _
    have hy_lo : -δ < y := by dsimp only [y]; nlinarith only [(abs_lt.mp hq).1, hh0, hδ0]
    have hy_hi : y < h + δ := by dsimp only [y]; nlinarith only [(abs_lt.mp hq).2, hh0, hδ0]
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hy_lo, hy_hi, hh0, hδ0, hhd_A, hA_pos]
    have hsqrt_pos : 0 < Real.sqrt (A ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hAy
    have hs_eq : (s + y + (s - y)) / 2 = s := by ring
    have hy_eq : (s + y - (s - y)) / 2 = y := by ring
    have hx_back : s / Real.sqrt (A ^ 2 - y ^ 2) = x := mul_div_cancel_right₀ x hsqrt_pos.ne'
    have hy_back : (y - h / 2) / (h / 2 + δ) = q := by
      dsimp only [y]; field_simp [(by linarith : (h / 2 + δ : ℝ) ≠ 0)]; ring
    ext i; fin_cases i
    · change s24cSquashInv ((s + y + (s - y)) / 2 / Real.sqrt (A ^ 2 - ((s + y - (s - y)) / 2) ^ 2)) / (M * τ) = v 0
      rw [hs_eq, hy_eq, hx_back, s24cSquash_leftInv, mul_div_cancel_left₀ _ hMτ_pos.ne']
    · change s24cSquashInv (((s + y - (s - y)) / 2 - h / 2) / (h / 2 + δ)) / (M * τ) = v 1
      rw [hy_eq, hy_back, s24cSquash_leftInv, mul_div_cancel_left₀ _ hMτ_pos.ne']
  have hFwd_right : ∀ w ∈ U_slab, slabFwd τ (slabInv τ w) = w := fun w hw => by
    dsimp only [slabFwd, slabInv]
    set s := (w 0 + w 1) / 2
    set y := (w 0 - w 1) / 2
    have hw1 : s ^ 2 + y ^ 2 < A ^ 2 := hw.1
    have hw21 : -δ < y := hw.2.1
    have hw22 : y < h + δ := hw.2.2
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hw1, sq_nonneg s]
    have hsqrt_pos : 0 < Real.sqrt (A ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hAy
    set x := s / Real.sqrt (A ^ 2 - y ^ 2)
    have hx_lt : |x| < 1 := by
      rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
      have : |s| ^ 2 < Real.sqrt (A ^ 2 - y ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hAy.le]; linarith only [hw1]
      nlinarith only [this, abs_nonneg s, hsqrt_pos]
    have hy_lt : |(y - h / 2) / (h / 2 + δ)| < 1 := by
      rw [abs_div, abs_of_pos (by linarith only [hh0, hδ0] : (0 : ℝ) < h / 2 + δ),
        div_lt_one (by linarith only [hh0, hδ0]), abs_lt]
      constructor <;> linarith only [hw21, hw22]
    have h1 : M * τ * (s24cSquashInv x / (M * τ)) = s24cSquashInv x := mul_div_cancel₀ _ hMτ_pos.ne'
    have h2 : M * τ * (s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)) =
        s24cSquashInv ((y - h / 2) / (h / 2 + δ)) := mul_div_cancel₀ _ hMτ_pos.ne'
    have hy_rec : h / 2 + (h / 2 + δ) * ((y - h / 2) / (h / 2 + δ)) = y := by
      field_simp [(by linarith only [hh0, hδ0] : (h / 2 + δ : ℝ) ≠ 0)]; ring
    have hs_rec : x * Real.sqrt (A ^ 2 - y ^ 2) = s := div_mul_cancel₀ s hsqrt_pos.ne'
    ext i; fin_cases i
    · change s24cSquash (M * τ * (s24cSquashInv x / (M * τ))) *
          Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * s24cSquash (M * τ *
            (s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) ^ 2) +
          (h / 2 + (h / 2 + δ) * s24cSquash (M * τ *
            (s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) = w 0
      rw [h1, h2, s24cSquash_rightInv hx_lt, s24cSquash_rightInv hy_lt, hy_rec, hs_rec]
      dsimp only [s, y]; ring
    · change s24cSquash (M * τ * (s24cSquashInv x / (M * τ))) *
          Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * s24cSquash (M * τ *
            (s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) ^ 2) -
          (h / 2 + (h / 2 + δ) * s24cSquash (M * τ *
            (s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) = w 1
      rw [h1, h2, s24cSquash_rightInv hx_lt, s24cSquash_rightInv hy_lt, hy_rec, hs_rec]
      dsimp only [s, y]; ring
  have hFwd_cd : ContDiff ℝ ∞ (slabFwd τ) := by
    have hc0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hx_cd : ContDiff ℝ ∞ (fun v : Euc 2 => s24cSquash (M * τ * v 0)) :=
      contDiff_s24cSquash.comp (contDiff_const.mul hc0)
    have hy_cd : ContDiff ℝ ∞ (fun v : Euc 2 => h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_s24cSquash.comp (contDiff_const.mul hc1)))
    have hsq_cd : ContDiff ℝ ∞ (fun v : Euc 2 =>
        Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1)) ^ 2)) := by
      rw [contDiff_iff_contDiffAt]; intro v
      have hq := s24cSquash_abs_lt_one (M * τ * v 1)
      have hlo : -δ < h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1) := by
        nlinarith only [(abs_lt.mp hq).1, hh0, hδ0]
      have hhi : h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1) < h + δ := by
        nlinarith only [(abs_lt.mp hq).2, hh0, hδ0]
      have hAy : 0 < A ^ 2 - (h / 2 + (h / 2 + δ) * s24cSquash (M * τ * v 1)) ^ 2 := by
        nlinarith only [hlo, hhi, hh0, hδ0, hhd_A, hA_pos]
      exact (Real.contDiffAt_sqrt hAy.ne').comp v ((contDiff_const.sub (hy_cd.pow 2)).contDiffAt)
    exact s24c_contDiff_euc2_pair ((hx_cd.mul hsq_cd).add hy_cd) ((hx_cd.mul hsq_cd).sub hy_cd)
  have hInv_cd : ContDiffOn ℝ ∞ (slabInv τ) U_slab := by
    have hc0 : ContDiffOn ℝ ∞ (fun w : Euc 2 => w 0) U_slab :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
    have hc1 : ContDiffOn ℝ ∞ (fun w : Euc 2 => w 1) U_slab :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
    have hs_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => (w 0 + w 1) / 2) U_slab := (hc0.add hc1).div_const 2
    have hy_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => (w 0 - w 1) / 2) U_slab := (hc0.sub hc1).div_const 2
    have hsqrt_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2)) U_slab := by
      intro w hw
      have hAy : 0 < A ^ 2 - ((w 0 - w 1) / 2) ^ 2 := by
        have hw1 := hw.1; nlinarith only [hw1, sq_nonneg ((w 0 + w 1) / 2)]
      exact ((Real.contDiffAt_sqrt hAy.ne').comp w
        ((contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).div_const 2 |>.pow 2)).contDiffAt)).contDiffWithinAt
    have hx_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 =>
        ((w 0 + w 1) / 2) / Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2)) U_slab :=
      hs_cd.div hsqrt_cd fun w hw => (Real.sqrt_pos.mpr (by
        have hw1 := hw.1; nlinarith only [hw1, sq_nonneg ((w 0 + w 1) / 2)])).ne'
    have hx_in : Set.MapsTo (fun w : Euc 2 =>
        ((w 0 + w 1) / 2) / Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2)) U_slab (Set.Ioo (-1 : ℝ) 1) := by
      intro w hw
      have hw1 := hw.1
      have hAy : 0 < A ^ 2 - ((w 0 - w 1) / 2) ^ 2 := by nlinarith only [hw1, sq_nonneg ((w 0 + w 1) / 2)]
      have hsp : 0 < Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2) := Real.sqrt_pos.mpr hAy
      have hlt : |((w 0 + w 1) / 2) / Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2)| < 1 := by
        rw [abs_div, abs_of_pos hsp, div_lt_one hsp]
        have hsq : |(w 0 + w 1) / 2| ^ 2 < Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2) ^ 2 := by
          rw [sq_abs, Real.sq_sqrt hAy.le]; linarith only [hw1]
        nlinarith only [hsq, abs_nonneg ((w 0 + w 1) / 2), hsp]
      exact abs_lt.mp hlt
    have hy_in : Set.MapsTo (fun w : Euc 2 => ((w 0 - w 1) / 2 - h / 2) / (h / 2 + δ))
        U_slab (Set.Ioo (-1 : ℝ) 1) := by
      intro w hw
      have hlt : |((w 0 - w 1) / 2 - h / 2) / (h / 2 + δ)| < 1 := by
        rw [abs_div, abs_of_pos (by linarith only [hh0, hδ0] : (0 : ℝ) < h / 2 + δ),
          div_lt_one (by linarith only [hh0, hδ0]), abs_lt]
        constructor <;> linarith only [hw.2.1, hw.2.2]
      exact abs_lt.mp hlt
    exact s24c_contDiffOn_euc2_pair
      ((contDiffOn_s24cSquashInv.comp hx_cd hx_in).div_const (M * τ))
      ((contDiffOn_s24cSquashInv.comp ((hy_cd.sub contDiffOn_const).div_const (h / 2 + δ)) hy_in).div_const (M * τ))
  let U_pre : Set (Euc 2) := U_slab ∩ slabInv τ ⁻¹' Metric.ball (0 : Euc 2) 2
  have hUpre_open : IsOpen U_pre :=
    hInv_cd.continuousOn.isOpen_inter_preimage hUslab_open Metric.isOpen_ball
  let U_img : Set (Euc 2) := D_q.openImg ∩ D_q.φ_inv ⁻¹' U_pre
  have hUimg_open : IsOpen U_img :=
    D_q.cd_inv.continuousOn.isOpen_inter_preimage D_q.isOpen_img hUpre_open
  let D_nar : EmbeddedDisc2D := {
    φ := D_q.φ ∘ slabFwd τ
    φ_inv := slabInv τ ∘ D_q.φ_inv
    openImg := U_img
    isOpen_img := hUimg_open
    cd_φ := D_q.cd_φ.comp hFwd_cd.contDiffOn (fun v _ => hUslab_ball2 (hFwd_mem v))
    cd_inv := hInv_cd.comp (D_q.cd_inv.mono Set.inter_subset_left) (fun _ hx => hx.2.1)
    maps_to := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩
        have hmem : slabFwd τ v ∈ U_slab := hFwd_mem v
        have hDq : D_q.φ (slabFwd τ v) ∈ D_q.openImg :=
          D_q.maps_to ▸ ⟨slabFwd τ v, hUslab_ball2 hmem, rfl⟩
        refine ⟨hDq, ?_, ?_⟩
        · change D_q.φ_inv (D_q.φ (slabFwd τ v)) ∈ U_slab
          rwa [D_q.left_inv _ (hUslab_ball2 hmem)]
        · change slabInv τ (D_q.φ_inv (D_q.φ (slabFwd τ v))) ∈ Metric.ball (0 : Euc 2) 2
          rwa [D_q.left_inv _ (hUslab_ball2 hmem), hFwd_left v]
      · rintro ⟨huDq, huSlab, huBall⟩
        exact ⟨slabInv τ (D_q.φ_inv u), huBall, by
          change D_q.φ (slabFwd τ (slabInv τ (D_q.φ_inv u))) = u
          rw [hFwd_right _ huSlab, D_q.right_inv u huDq]⟩
    left_inv := fun v _ => by
      change slabInv τ (D_q.φ_inv (D_q.φ (slabFwd τ v))) = v
      rw [D_q.left_inv _ (hUslab_ball2 (hFwd_mem v)), hFwd_left v]
    right_inv := fun u ⟨huDq, huSlab, _⟩ => by
      change D_q.φ (slabFwd τ (slabInv τ (D_q.φ_inv u))) = u
      rw [hFwd_right _ huSlab, D_q.right_inv u huDq]
  }
  refine ⟨D_nar, Set.inter_subset_left, fun u hu => hu.2.1, ?_, ?_⟩
  · intro w hwR hw0 hwh
    set s := (w 0 + w 1) / 2
    set y := (w 0 - w 1) / 2
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hw0, hwh, hh0, hδ0, hhd_A, hA_pos]
    have hw_slab : w ∈ U_slab := by
      change s ^ 2 + y ^ 2 < A ^ 2 ∧ -δ < y ∧ y < h + δ
      exact ⟨by nlinarith only [hwR, hR0, hA_gt], by linarith, by linarith⟩
    have hx_le : |s / Real.sqrt (A ^ 2 - y ^ 2)| ≤ R_0 / A := by
      have hsp : 0 < Real.sqrt (A ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hAy
      rw [abs_div, abs_of_pos hsp, div_le_div_iff₀ hsp hA_pos]
      have hsq : (|s| * A) ^ 2 ≤ (R_0 * Real.sqrt (A ^ 2 - y ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hAy.le]
        have h1 : s ^ 2 * A ^ 2 ≤ (R_0 ^ 2 - y ^ 2) * A ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hwR]) (sq_nonneg A)
        have h2 : y ^ 2 * R_0 ^ 2 ≤ y ^ 2 * A ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hR0, hA_gt]) (sq_nonneg y)
        nlinarith only [h1, h2]
      nlinarith only [hsq, mul_nonneg (abs_nonneg s) hA_pos.le, mul_nonneg hR0.le hsp.le]
    have hy_le : |(y - h / 2) / (h / 2 + δ)| ≤ (h / 2) / (h / 2 + δ) := by
      rw [abs_div, abs_of_pos (by linarith only [hh0, hδ0] : (0 : ℝ) < h / 2 + δ)]
      refine div_le_div_of_nonneg_right ?_ (by linarith only [hh0, hδ0])
      rw [abs_le]; constructor <;> linarith only [hw0, hwh]
    have hMge : 2 * (r_max / Real.sqrt (1 - r_max ^ 2)) ≤ M * τ := by
      have hqnn : 0 ≤ r_max / Real.sqrt (1 - r_max ^ 2) :=
        div_nonneg hr_pos.le (Real.sqrt_nonneg (1 - r_max ^ 2))
      dsimp only [M]; nlinarith only [hτ_mem.1, hqnn]
    have hv0 : |(slabInv τ w) 0| ≤ 1 / 2 := by
      change |s24cSquashInv (s / Real.sqrt (A ^ 2 - y ^ 2)) / (M * τ)| ≤ 1 / 2
      rw [abs_div, abs_of_pos hMτ_pos, div_le_iff₀ hMτ_pos]
      have h1 := s24cSquashInv_abs_le hr_pos.le hr_lt1 (hx_le.trans (le_max_left _ _))
      linarith only [h1, hMge]
    have hv1 : |(slabInv τ w) 1| ≤ 1 / 2 := by
      change |s24cSquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)| ≤ 1 / 2
      rw [abs_div, abs_of_pos hMτ_pos, div_le_iff₀ hMτ_pos]
      have h1 := s24cSquashInv_abs_le hr_pos.le hr_lt1 (hy_le.trans (le_max_right _ _))
      linarith only [h1, hMge]
    have hnorm : ‖slabInv τ w‖ < 1 := by
      have hsq : ‖slabInv τ w‖ ^ 2 ≤ 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs]
        nlinarith only [hv0, hv1, abs_nonneg ((slabInv τ w) 0), abs_nonneg ((slabInv τ w) 1)]
      nlinarith only [hsq, norm_nonneg (slabInv τ w)]
    exact ⟨slabInv τ w, mem_ball_zero_iff.mpr hnorm, by
      change D_q.φ (slabFwd τ (slabInv τ w)) = D_q.φ w
      rw [hFwd_right w hw_slab]⟩
  · intro j
    by_cases hmem : pts j ∈ D_nar.disc
    · rcases hmem with ⟨v, hv, hve⟩
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hv) with hlt | heq
      · exact Or.inl ⟨v, mem_ball_zero_iff.mpr hlt, hve⟩
      · exfalso
        have hpts_img : pts j ∈ D_nar.openImg :=
          D_nar.maps_to ▸ ⟨v, Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hv, hve⟩
        have hinv_v : slabInv τ (D_q.φ_inv (pts j)) = v := by
          have := D_nar.left_inv v (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hv)
          rwa [hve] at this
        have hscale : slabInv 1 (D_q.φ_inv (pts j)) = τ • slabInv τ (D_q.φ_inv (pts j)) := by
          ext i; fin_cases i
          · change s24cSquashInv _ / (M * 1) = τ * (s24cSquashInv _ / (M * τ))
            field_simp [hM_pos.ne', hτ_pos.ne']
          · change s24cSquashInv _ / (M * 1) = τ * (s24cSquashInv _ / (M * τ))
            field_simp [hM_pos.ne', hτ_pos.ne']
        have hnorm1 : ‖slabInv 1 (D_q.φ_inv (pts j))‖ = τ := by
          rw [hscale, hinv_v, norm_smul, Real.norm_of_nonneg hτ_pos.le, heq, mul_one]
        exact hτ_good (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hnorm1⟩))
    · exact Or.inr hmem

/-- Every point `w` in the rotated slab `{s² + y² < (5/16 + d/4)², -d/4 < y < 5/128 + d/4}` lies
strictly inside `Metric.thickening d cdx24P2ConvexQuarterGuard`. -/
lemma s24c_06c7a_rotated_slab_subset_thickening {d : ℝ} (hd : 0 < d) {w : Euc 2}
    (hr : ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 < (5 / 16 + d / 4) ^ 2)
    (hlo : -(d / 4) < (w 0 - w 1) / 2) (hhi : (w 0 - w 1) / 2 < 5 / 128 + d / 4) :
    w ∈ Metric.thickening d cdx24P2ConvexQuarterGuard := by
  set s := (w 0 + w 1) / 2
  set y := (w 0 - w 1) / 2
  set y₁ : ℝ := max 0 (min (5 / 128) y)
  have hy₁_0 : 0 ≤ y₁ := le_max_left _ _
  have hy₁_h : y₁ ≤ 5 / 128 := max_le (by norm_num) (min_le_left _ _)
  have hy₁_diff : |y - y₁| ≤ d / 4 := by
    rw [abs_le]; constructor
    · dsimp only [y₁]
      by_cases h1 : y ≤ 5 / 128
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ y
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : (0 : ℝ) ≤ 5 / 128)]; linarith
    · dsimp only [y₁]
      by_cases h1 : y ≤ 5 / 128
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ y
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : (0 : ℝ) ≤ 5 / 128)]; linarith
  have hy₁_sq : y₁ ^ 2 ≤ y ^ 2 := by
    dsimp only [y₁]
    by_cases h1 : y ≤ 5 / 128
    · rw [min_eq_right h1]
      by_cases h2 : 0 ≤ y
      · rw [max_eq_right h2]
      · rw [max_eq_left (le_of_not_ge h2), zero_pow (by norm_num)]; exact sq_nonneg y
    · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num : (0 : ℝ) ≤ 5 / 128)]
      nlinarith [lt_of_not_ge h1]
  let r₁ : ℝ := Real.sqrt (s ^ 2 + y₁ ^ 2)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = s ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₁_lt : r₁ < 5 / 16 + d / 4 := by nlinarith [hr, hy₁_sq, hr₁_sq, hr₁_nn]
  let lam : ℝ := if r₁ ≤ 5 / 16 then 1 else (5 / 16) / r₁
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (by norm_num) (by linarith [lt_of_not_ge h])
  have hlam_le1 : lam ≤ 1 := by
    dsimp only [lam]; split_ifs with h
    · exact le_rfl
    · exact (div_le_one (by linarith [lt_of_not_ge h])).mpr (le_of_not_ge h)
  let s₂ : ℝ := lam * s
  let y₂ : ℝ := lam * y₁
  let w₂ : Euc 2 := WithLp.toLp 2 ![s₂ + y₂, s₂ - y₂]
  have hw₂_mem : w₂ ∈ cdx24P2ConvexQuarterGuard := by
    refine ⟨?_, ?_, ?_⟩
    · have hnorm : ‖w₂‖ ^ 2 = 2 * (s₂ ^ 2 + y₂ ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w₂, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hnorm]
      have hlam_r : lam * r₁ ≤ 5 / 16 := by
        dsimp only [lam]; split_ifs with h
        · linarith
        · rw [div_mul_cancel₀ _ (by linarith [lt_of_not_ge h])]
      have hsy : s₂ ^ 2 + y₂ ^ 2 = (lam * r₁) ^ 2 := by
        dsimp only [s₂, y₂]; rw [mul_pow, mul_pow, mul_pow, hr₁_sq]; ring
      rw [hsy]; nlinarith [mul_nonneg hlam_pos.le hr₁_nn]
    · simp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (s₂ + y₂) - (s₂ - y₂) = 2 * (lam * y₁) := by ring
      rw [this]; nlinarith [mul_nonneg hlam_pos.le hy₁_0]
    · simp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : (s₂ + y₂) - (s₂ - y₂) = 2 * (lam * y₁) := by ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_right hlam_le1 hy₁_0]
  refine Metric.mem_thickening_iff.mpr ⟨w₂, hw₂_mem, ?_⟩
  rw [dist_eq_norm]
  have h1m : (1 - lam) * r₁ < d / 4 := by
    dsimp only [lam]; split_ifs with h
    · simp; linarith
    · have hr₁_pos : 0 < r₁ := by linarith [lt_of_not_ge h]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hr₁_pos.ne']; linarith
  have hsq_diff : ‖w - w₂‖ ^ 2 = 2 * ((s - s₂) ^ 2 + (y - y₂) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, w₂, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hw0 : w 0 = s + y := by dsimp only [s, y]; ring
    have hw1 : w 1 = s - y := by dsimp only [s, y]; ring
    rw [hw0, hw1]; ring
  have hstep1 : (s - s₂) ^ 2 + (y₁ - y₂) ^ 2 = ((1 - lam) * r₁) ^ 2 := by
    dsimp only [s₂, y₂]; rw [mul_pow, hr₁_sq]; ring
  have hstep2 : (y - y₂) ^ 2 ≤ 2 * (y - y₁) ^ 2 + 2 * (y₁ - y₂) ^ 2 := by
    have : y - y₂ = (y - y₁) + (y₁ - y₂) := by ring
    rw [this]; nlinarith [sq_nonneg ((y - y₁) - (y₁ - y₂))]
  have hy_sq_le : (y - y₁) ^ 2 ≤ (d / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy₁_diff 2
  have hrad_sq_lt : ((1 - lam) * r₁) ^ 2 < (d / 4) ^ 2 :=
    pow_lt_pow_left₀ h1m (mul_nonneg (by linarith) hr₁_nn) (by norm_num)
  have htot : ‖w - w₂‖ ^ 2 < d ^ 2 := by
    rw [hsq_diff]
    have h1 : (s - s₂) ^ 2 + (y₁ - y₂) ^ 2 < (d / 4) ^ 2 := hstep1 ▸ hrad_sq_lt
    have h2 : (s - s₂) ^ 2 ≤ 2 * (s - s₂) ^ 2 := by nlinarith [sq_nonneg (s - s₂)]
    nlinarith [sq_nonneg (s - s₂), sq_nonneg (y₁ - y₂)]
  nlinarith [norm_nonneg (w - w₂)]

end NarrowSlabDisc

/-! ## Section 2: `c_in`-Guarded Two-Tier Pass 2B Driver (`< 7/20 * R → < 2/5 * R`) -/

section Pass2BCIn

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2800000 in
/-- Two-tier Pass 2B single-lens clearing requiring `Sub24TrimConvexBaseGuard` only at the inner
narrow shell `sub24NarrowClosedShellUnionC Qv c_in` (so `hPar_disj` follows directly from
`Sub24ProtStage1HalfwayNeck.firstHalf_avoid_512` at `c_in = 1 / 512`!). -/
theorem s24c_06c7a_pass2B_clear_all_necks_cIn
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {c_in c_out : ℝ} (hcin_le : c_in ≤ c_out)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_in)))
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁₅ : Euc 2 → M}
    (hf_cont : ContinuousOn f₁₅ parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f₁₅ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f₁₅ '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ m))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁₅ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c_in)) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let K_in := sub24NarrowClosedShellUnionC Qv c_in
  have hKin_cl : IsClosed K_in := sub24_narrowClosedShellUnionC_isClosed Qv c_in hFull.cornerChart_lf
  have hKin_sub_out : K_in ⊆ sub24NarrowClosedShellUnionC Qv c_out :=
    sub24_narrowClosedShellUnionC_mono Qv hcin_le
  have hKin_sub_shell : K_in ⊆ s24cParTorusShellUnion Qv :=
    sub24_narrowClosedShellUnionC_sub_shell Qv c_in
  have hK0_cl : IsClosed (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hKin_cl).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_big : s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl (hb.imp_right fun hp => hKin_sub_shell hp))
    · exact Or.inr hl
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hRet_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.B.swarmRetainedBase S1.ρ m) := fun m =>
    (s31c_retainedBase_isCompact Qv hLift S1 m).isClosed
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hTor_cl : ∀ m (j : Fin (S1.C m).g), IsClosed ((S1.t m).torusMap j '' modelPuncturedTorus4D) :=
    fun m j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t m).htor_cd j).continuousOn.mono ((S1.t m).htor_dom j))).isClosed
  have hHi_cl : ∀ m (j : Fin (S1.C m).g), IsClosed ((S1.t m).torusMap j '' sub24TrimHiNeckModel) :=
    fun m j => (isCompact_sub24TrimHiNeckModel.image_of_continuousOn
      (((S1.t m).htor_cd j).continuousOn.mono
        (sub24TrimHiNeckModel_subset_modelPuncturedTorus4D.trans ((S1.t m).htor_dom j)))).isClosed
  have hRet_sub_T : ∀ m, S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := fun m => by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hTor_sub_T : ∀ m j, (S1.t m).torusMap j '' modelPuncturedTorus4D ⊆
      (S1.T m).stage.toThickened.thickening := fun m j => by
    rw [S1.stage1_thickening_eq m]
    exact (Set.subset_iUnion (fun i => (S1.t m).torusMap i '' modelPuncturedTorus4D) j).trans Set.subset_union_right
  have hHi_sub_Tor : ∀ m j, (S1.t m).torusMap j '' sub24TrimHiNeckModel ⊆
      (S1.t m).torusMap j '' modelPuncturedTorus4D := fun _ _ =>
    Set.image_mono sub24TrimHiNeckModel_subset_modelPuncturedTorus4D
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range (sph l).sphere.core) (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) := fun l => by
    rw [Set.disjoint_left]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hKin_sub_shell hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (sph l).sphere.core) (S1.T m).stage.toThickened.thickening := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_left]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  let HiAt (m : Qv.Q.S.κ) : Set M :=
    ⋃ j ∈ (Finset.univ : Finset (Fin (S1.C m).g)).filter (fun j => S1.isParTorus m j),
      (S1.t m).torusMap j '' sub24TrimHiNeckModel
  have hHiAt_cl : ∀ m, IsClosed (HiAt m) := fun m =>
    (Finset.finite_toSet _).isClosed_biUnion fun j _ => hHi_cl m j
  have hHiAt_sub_T : ∀ m, HiAt m ⊆ (S1.T m).stage.toThickened.thickening := fun m => by
    rintro y hy; rcases Set.mem_iUnion₂.mp hy with ⟨j, _, hj⟩
    exact hTor_sub_T m j (hHi_sub_Tor m j hj)
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          ((s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∪
            (⋃ m ∈ L_fin \ done, HiAt m)) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁₅, hf_cont, hf_bdry, ?_, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rw [Set.disjoint_left]
        rintro y hy ((((hb | hloc) | hret) | hd) | hhi)
        · exact Set.disjoint_left.mp hf_disj hy (Or.inl (Or.inl (hb.imp_right fun hp => hKin_sub_out hp)))
        · exact Set.disjoint_left.mp hf_disj hy (Or.inl (Or.inr hloc))
        · rcases Set.mem_iUnion₂.mp hret with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp hf_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        · simp at hd
        · rcases Set.mem_iUnion₂.mp hhi with ⟨m, _, hm⟩
          rcases Set.mem_iUnion₂.mp hm with ⟨j, hjF, hj⟩
          exact Set.disjoint_left.mp hf_disj hy
            (Or.inl (Or.inl (Or.inr (hHi_in_out m j (Finset.mem_filter.mp hjF).2 hj))))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf_shell p hp
      · exact (hf_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have hmsd := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (((h0 | hret) | hd) | hhi)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl h0)))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hret)))
        · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))
        · rcases Set.mem_iUnion₂.mp hhi with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
            ⟨m, Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_base_l : Set M :=
          (s24cBaseObs Qv K_in ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin.erase l, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪
            (⋃ m ∈ L_fin \ insert l s, HiAt m) ∪ K_far
        have hKbl_cl : IsClosed K_base_l :=
          (((hK0_cl.union ((L_fin.erase l).finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            ((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hHiAt_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKbl_sub_big : K_base_l ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
          rintro y ((((h0 | hret) | hd) | hhi) | hfar)
          · exact hK0_sub_big h0
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hRet_sub_T m hm⟩))
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hhi with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hHiAt_sub_T m hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hSph_disj_Kbl : Disjoint (Set.range (sph l).sphere.core) K_base_l := by
          rw [Set.disjoint_left]; rintro y hy ((((h0 | hret) | hd) | hhi) | hfar)
          · exact Set.disjoint_left.mp (hSph_disj_K0 l) hy h0
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m (Finset.ne_of_mem_erase hm)) hy (hRet_sub_T m hym)
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m (fun h => hl_not (h ▸ hm))) hy hym
          · rcases Set.mem_iUnion₂.mp hhi with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy (hHiAt_sub_T m hym)
          · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
            exact Set.disjoint_left.mp (hSph_disj_T l m
              (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))) hy hym
        have hInner : ∀ j_done : Finset (Fin (S1.C l).g),
            ∃ g : Euc 2 → M,
              ContinuousOn g parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, g p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (g '' parabLens2D)
                (K_base_l ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  (⋃ j' ∈ j_done, (S1.t l).torusMap j' '' modelPuncturedTorus4D) ∪
                  (⋃ j' ∈ (Finset.univ \ j_done).filter (fun j' => S1.isParTorus l j'),
                    (S1.t l).torusMap j' '' sub24TrimHiNeckModel)) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (g p)) < (2 / 5 : ℝ) * R) := by
          intro j_done
          induction j_done using Finset.induction_on with
          | empty =>
            refine ⟨f, hf_c, hf_b, ?_, hf_s⟩
            rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
            · rcases hbl with (((h0 | hret) | hd) | hhi') | hfar
              · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl h0)))
              · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                exact Set.disjoint_left.mp hf_d hy
                  (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_of_mem_erase hm, hym⟩))))
              · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hd))
              · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                have hmsd := Finset.mem_sdiff.mp hm
                exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨m, Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩, hym⟩))
              · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                have hmsd := Finset.mem_sdiff.mp hm
                have hlt := hf_far m
                  (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hym⟩
                exact absurd hlt (not_lt.mpr hfar.2)
            · exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hrl⟩))))
            · simp at hjd
            · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj', hyj⟩
              have hjP : S1.isParTorus l j' := (Finset.mem_filter.mp hj').2
              exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr
                ⟨l, Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩,
                  Set.mem_iUnion₂.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hjP⟩, hyj⟩⟩))
          | @insert j js hj_not ihj =>
            obtain ⟨g, hg_c, hg_b, hg_d, hg_s⟩ := ihj
            by_cases hp : S1.isParTorus l j
            · let K_ext : Set M :=
                K_base_l ∪
                  (⋃ j' ∈ js, (S1.t l).torusMap j' '' modelPuncturedTorus4D) ∪
                  (⋃ j' ∈ (Finset.univ \ insert j js).filter (fun j' => S1.isParTorus l j'),
                    (S1.t l).torusMap j' '' sub24TrimHiNeckModel)
              have hKext_cl : IsClosed K_ext :=
                (hKbl_cl.union (js.finite_toSet.isClosed_biUnion fun j' _ => hTor_cl l j')).union
                  ((Finset.finite_toSet _).isClosed_biUnion fun j' _ => hHi_cl l j')
              have hKext_sub_obs : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
                rintro y ((hbl | hjs) | hhi)
                · exact hKbl_sub_big hbl
                · rcases Set.mem_iUnion₂.mp hjs with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hTor_sub_T l j' hj'⟩))
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hTor_sub_T l j' (hHi_sub_Tor l j' hj')⟩))
              have hG_ext : Sub24TrimConvexBaseGuard Qv hLift S1 l
                  (Set.range (sph l).sphere.core) (sph l).x_hit.1 K_ext := {
                D_body := (G_base l).D_body
                hDsmall := (G_base l).hDsmall
                S_w := (G_base l).S_w
                hSw_cpt := (G_base l).hSw_cpt
                hSw_conv := (G_base l).hSw_conv
                hSw_sub := (G_base l).hSw_sub
                hPunc_part := (G_base l).hPunc_part
                hPar_disj := (G_base l).hPar_disj
                hBex_miss_sph := (G_base l).hBex_miss_sph
                hx_notS := (G_base l).hx_notS
                hBase_avoid := fun u hu1 huret hunot v hK => by
                  let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
                  have hyT : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
                      (S1.T l).stage.toThickened.thickening :=
                    hRet_sub_T l ⟨handleToEuc4 p0, ⟨p0, fun m => (huret m).le, rfl⟩, rfl⟩
                  rcases hK with (hbl | hjs) | hhi
                  · rcases hbl with ((((hb | hloc) | hret) | hd) | hhi') | hfar
                    · exact (G_base l).hBase_avoid u hu1 huret hunot v hb
                    · exact sub24Trim_base_open_disj_localFillUnion S1 hClear.2 l hu1 huret v hloc
                    · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                      exact Set.disjoint_left.mp (S1.stage1_pw (Finset.ne_of_mem_erase hm))
                        (hRet_sub_T m hym) hyT
                    · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                    · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) (hHiAt_sub_T m hym) hyT
                    · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                      have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                      exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                  · rcases Set.mem_iUnion₂.mp hjs with ⟨j', _, hj'⟩
                    exact sub24Trim_base_open_disj_own_torus S1 l hu1 huret v j' hj'
                  · rcases Set.mem_iUnion₂.mp hhi with ⟨j', _, hj'⟩
                    exact sub24Trim_base_open_disj_own_torus S1 l hu1 huret v j' (hHi_sub_Tor l j' hj')
              }
              have hNeckDisj0 := cdx24P2_strictNeck_disj_baseObs_postGuard (K_par := ∅)
                hFull oc S1 hCar hCr hClear.1 l j hp (Set.disjoint_empty _)
              have hPrefix_ext : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
                  (θ, φ) ∈ torusPunctured2D →
                  ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
                  (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_ext := by
                intro θ φ v hq hQle hK
                have hn516 : torusThickMap θ.1 φ.1 v.1 ∈ cdx24Neck516Domain :=
                  (cdx24P2_neck516_iff_angular θ φ v).2 ⟨hq, by linarith⟩
                have hyTor : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
                    (S1.t l).torusMap j '' modelPuncturedTorus4D := ⟨_, hn516.1, rfl⟩
                have hyT : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
                    (S1.T l).stage.toThickened.thickening := hTor_sub_T l j hyTor
                rcases hK with (hbl | hjs) | hhi
                · rcases hbl with ((((hb | hloc) | hret) | hd) | hhi') | hfar
                  · rcases hb with hb0 | hkin
                    · exact Set.disjoint_left.mp hNeckDisj0 ⟨_, hn516, rfl⟩ (Or.inl hb0)
                    · exact hLo_clear l j hp θ φ v hq hQle hkin
                  · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                    rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                    cases hk : S1.kind m j' with
                    | parallelTorus => simp [hk] at hj'
                    | localFill =>
                      simp only [hk] at hj'
                      have hnp : ¬ S1.isParTorus m j' := by
                        simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                      by_cases hml : m = l
                      · subst hml
                        exact Set.disjoint_left.mp (hClear.2.hLoc_disj_own_parTor m j' j hnp hp) hj' hyTor
                      · exact Set.disjoint_left.mp
                          (hClear.2.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' hyT
                  · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
                    exact Set.disjoint_left.mp (S1.stage1_pw (Finset.ne_of_mem_erase hm))
                      (hRet_sub_T m hym) hyT
                  · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                  · rcases Set.mem_iUnion₂.mp hhi' with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) (hHiAt_sub_T m hym) hyT
                  · rcases Set.mem_iUnion₂.mp hfar.1 with ⟨m, hm, hym⟩
                    have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                    exact Set.disjoint_left.mp (S1.stage1_pw hne) hym hyT
                · rcases Set.mem_iUnion₂.mp hjs with ⟨j', hj's, hj'⟩
                  have hne : j' ≠ j := fun h => hj_not (h ▸ hj's)
                  exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) hj' hyTor
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                  have hne : j' ≠ j := fun h =>
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1).2 (h ▸ Finset.mem_insert_self j js)
                  exact Set.disjoint_left.mp ((S1.t l).htor_pw hne) (hHi_sub_Tor l j' hj') hyTor
              have hSph_ext : Disjoint (Set.range (sph l).sphere.core) K_ext :=
                (hSph_disj_Kbl.union_right
                  (disjoint_iUnion₂_right.mpr fun j' _ => (sph l).clear_stage1Tor l j')).union_right
                  (disjoint_iUnion₂_right.mpr fun j' _ =>
                    ((sph l).clear_stage1Tor l j').mono_right (hHi_sub_Tor l j'))
              have hg_d0 : Disjoint (g '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                rw [Set.disjoint_left]; rintro y hy (((hbl | hjs) | hhi) | hrl)
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inl hbl)))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inr hjs))
                · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                  have hj'sd := Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1
                  exact Set.disjoint_left.mp hg_d hy (Or.inr (Set.mem_iUnion₂.mpr
                    ⟨j', Finset.mem_filter.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hj'sd.1, fun h => hj'sd.2 (Finset.mem_insert_of_mem h)⟩,
                        (Finset.mem_filter.mp hj'F).2⟩, hj'⟩))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inr hrl)))
              have hContacts : ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
                  (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ g '' parabLens2D →
                  ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 < (9 / 32 : ℝ) ^ 2 := by
                intro θ φ v _ hmem
                by_contra hge; push Not at hge
                exact Set.disjoint_left.mp hg_d hmem (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨j, Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩, hp⟩,
                    ⟨_, sub24Trim_mem_hiNeckModel_of_ge hge, rfl⟩⟩))
              obtain ⟨g', hg'_c, hg'_b, hg'_d, hg'_s⟩ :=
                sub24Trim_convex_prefix_parTor_pushdown Qv hLift S1 l j hp (sph l)
                  (β := (9 / 32 : ℝ) ^ 2) (by norm_num) (by norm_num)
                  p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
                  hSh.1 hSh.2.2 hKext_cl hKext_sub_obs hG_ext hPrefix_ext hSph_ext
                  hg_c hg_b hg_d0 (by rintro _ ⟨p, hpL, rfl⟩; exact hg_s p hpL) hContacts
              refine ⟨g', hg'_c, hg'_b, ?_, fun p hpL => hg'_s ⟨p, hpL, rfl⟩⟩
              rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hbl))))
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inr hrl))
              · rcases Set.mem_iUnion₂.mp hjd with ⟨j', hj', hyj⟩
                rcases Finset.mem_insert.mp hj' with rfl | hj's
                · exact Set.disjoint_left.mp hg'_d hy (Or.inr hyj)
                · exact Set.disjoint_left.mp hg'_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hj's, hyj⟩)))))
              · exact Set.disjoint_left.mp hg'_d hy (Or.inl (Or.inl (Or.inr hhi)))
            · refine ⟨g, hg_c, hg_b, ?_, hg_s⟩
              rw [Set.disjoint_left]; rintro y hy (((hbl | hrl) | hjd) | hhi)
              · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inl hbl)))
              · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inl (Or.inr hrl)))
              · rcases Set.mem_iUnion₂.mp hjd with ⟨j', hj', hyj⟩
                rcases Finset.mem_insert.mp hj' with rfl | hj's
                · have hloc_j : y ∈ s24cLocalFillUnion S1 := by
                    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
                    cases hk : S1.kind l j' with
                    | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hp
                    | localFill => exact cdx24_localFill_torus_sub_closedBall S1 l j' hp hyj
                  exact Set.disjoint_left.mp hg_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hloc_j))))))))
                · exact Set.disjoint_left.mp hg_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hj's, hyj⟩)))
              · rcases Set.mem_iUnion₂.mp hhi with ⟨j', hj'F, hj'⟩
                have hj'sd := Finset.mem_sdiff.mp (Finset.mem_filter.mp hj'F).1
                exact Set.disjoint_left.mp hg_d hy (Or.inr (Set.mem_iUnion₂.mpr
                  ⟨j', Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hj'sd.1, fun h => hj'sd.2 (Finset.mem_insert_of_mem h)⟩,
                      (Finset.mem_filter.mp hj'F).2⟩, hj'⟩))
        obtain ⟨g_fin, hgf_c, hgf_b, hgf_d, hgf_s⟩ := hInner Finset.univ
        refine ⟨g_fin, hgf_c, hgf_b, ?_, ?_, hgf_s⟩
        · rw [Set.disjoint_left]; rintro y hy (((h0 | hret) | hd) | hhi)
          · exact Set.disjoint_left.mp hgf_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))))
          · rcases Set.mem_iUnion₂.mp hret with ⟨m, hm, hym⟩
            by_cases hml : m = l
            · subst hml; exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inr hym)))
            · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inl
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hml, hm⟩, hym⟩))))))))
          · rcases Set.mem_iUnion₂.mp hd with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inr hr)))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hgf_d hy
                  (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩)))
            · exact Set.disjoint_left.mp hgf_d hy (Or.inl (Or.inl (Or.inl
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))))
          · exact Set.disjoint_left.mp hgf_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hhi)))))
        · intro m hm y ⟨hyg, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hgf_d hyg
            (Or.inl (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩))))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inl hb))))
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    have hmL : m ∈ L_fin :=
      (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
        ⟨f₂ p, Or.inl hm, (hf₂_s p hp).le⟩
    exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmL, hm⟩)))
  · exact Set.disjoint_left.mp hf₂_d ⟨p, hp, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hloc))))

/-- Family wrapper: Pass 2A output (`< 7/20 * R`, avoiding `c_out`) + `c_in`-guarded Pass 2B →
literal `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`. -/
theorem s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    {c_in c_out : ℝ} (hcin_5120 : (1 / 5120 : ℝ) ≤ c_in) (hcin_le : c_in ≤ c_out)
    (hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv c_in)
    (hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv c_out)
    (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_in)))
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0)
    (f₁₅ : B.Idx → Euc 2 → M)
    (hf_cont : ∀ i, ContinuousOn (f₁₅ i) parabLens2D)
    (hf_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₁₅ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : ∀ i, Disjoint (f₁₅ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv c_out) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ m))
    (hf_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁₅ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv c_in)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 oc (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    exact s24c_06c7a_pass2B_clear_all_necks_cIn Qv hLift hFull oc S1 hCar hCr hClear sph
      hcin_le hLo_clear hHi_in_out G_base
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
      (hf_cont i) (hf_bdry i) (hf_disj i) (hf_shell i)
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact sub24_exact_sep_of_narrowShellC_stepC hFull
    (extra05E_stage1Clear_mono_Z hCar hClear.1.1) hZsl_cl hZsl_disj hcin_5120
    { f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }

end Pass2BCIn

#print axioms s24c_06c7a_exists_narrowSlab_disc
#print axioms s24c_06c7a_rotated_slab_subset_thickening
#print axioms s24c_06c7a_pass2B_clear_all_necks_cIn
#print axioms s24c_06c7a_pass2B_rawFamily_to_exact_sep_cIn

end Poincare4DModern.Core
