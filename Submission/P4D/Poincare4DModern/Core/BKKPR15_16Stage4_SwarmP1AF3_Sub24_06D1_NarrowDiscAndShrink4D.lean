import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C3_Pass0AndSectorPass1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06D1: Explicit `C^∞` Narrow Slab-Disc & Clifford Box Shrinkage
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D1_NarrowDiscAndShrink4D`)

Self-contained geometric primitives for building the pre-`S1` narrow-shell bundle (`Sub24_06D2`):

1. **Explicit Closed-Form `C^∞` Narrow Slab-Disc (`sub24_exists_narrowSlab_embeddedDisc`)**:
   Using `sub24Squash t := t / √(1 + t²)` (zero IFT, explicit `C^∞` inverse `sub24SquashInv`),
   constructs a smooth `EmbeddedDisc2D` inside `D_q.openImg` covering the exact closed slab-cap
   `{s² + y² ≤ R_0², 0 ≤ y ≤ h}` strictly inside `D_nar.φ '' ball 0 1`, mapping all of `ball 0 2`
   strictly into `{s² + y² < A², -δ < y < h + δ}`, and dodging any finite point set `pts : Fin g → Euc 2`
   from `D_nar.φ '' sphere 0 1` by varying the single scaling parameter `τ ∈ (1/2, 1)`.
2. **Chart Openness & Compact Shrinkage Lemmas**:
   - `sub24_scaledEmbed_image_isOpen`: `C.scaledEmbed '' U` is open in `M` for open `U ⊆ ball 0 4`.
   - `sub24_exists_t_radBoxOut_subset_open`: shrinks `sub24CliffordRadBoxOut t (-t) y_hi (closedBall e t)`
     into any open neighborhood `W` of `sub24ModelKHi y_hi`.
   - `sub24_exists_t_sectorBoxOut_subset_open`: shrinks two-slope single-ray
     `sub24CliffordSectorBoxOut t (α₀ - t) (α₀ + t) (γ₀ - t) (γ₀ + t) (closedBall e t)`
     into any open neighborhood `W` of the closed ray segment `sub24ModelRaySeg z₀`.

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

/-- Smooth bijection `ℝ → (-1, 1)` with explicit `C^∞` inverse `sub24SquashInv`. -/
def sub24Squash (t : ℝ) : ℝ :=
  t / Real.sqrt (1 + t ^ 2)

/-- Explicit `C^∞` inverse `(-1, 1) → ℝ` of `sub24Squash`. -/
def sub24SquashInv (s : ℝ) : ℝ :=
  s / Real.sqrt (1 - s ^ 2)

lemma sub24Squash_abs_lt_one (t : ℝ) : |sub24Squash t| < 1 := by
  unfold sub24Squash
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  have hsq : |t| ^ 2 < Real.sqrt (1 + t ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [abs_nonneg t]

lemma sub24Squash_leftInv (t : ℝ) : sub24SquashInv (sub24Squash t) = t := by
  unfold sub24Squash sub24SquashInv
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hden
  have h1 : 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt.ne']

lemma sub24Squash_rightInv {s : ℝ} (hs : |s| < 1) : sub24Squash (sub24SquashInv s) = s := by
  unfold sub24Squash sub24SquashInv
  have hden : 0 < 1 - s ^ 2 := by
    have : s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  have hsqrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hden
  have h1 : 1 + (s / Real.sqrt (1 - s ^ 2)) ^ 2 = 1 / (1 - s ^ 2) := by
    rw [div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne']; ring
  rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt.ne']

lemma contDiff_sub24Squash : ContDiff ℝ ∞ sub24Squash := by
  unfold sub24Squash
  refine contDiff_id.div ?_ (fun t => (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2)).ne')
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (Real.contDiffAt_sqrt (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)).comp t
    ((contDiff_const.add (contDiff_id.pow 2)).contDiffAt)

lemma contDiffOn_sub24SquashInv : ContDiffOn ℝ ∞ sub24SquashInv (Set.Ioo (-1 : ℝ) 1) := by
  unfold sub24SquashInv
  have hden : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 < 1 - s ^ 2 := fun s hs => by
    nlinarith [hs.1, hs.2]
  refine contDiffOn_id.div ?_ (fun s hs => (Real.sqrt_pos.mpr (hden s hs)).ne')
  intro s hs
  exact ((Real.contDiffAt_sqrt (hden s hs).ne').comp s
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt)).contDiffWithinAt

lemma sub24SquashInv_abs_le {s r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hs : |s| ≤ r) :
    |sub24SquashInv s| ≤ r / Real.sqrt (1 - r ^ 2) := by
  unfold sub24SquashInv
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 1 - r ^ 2 ≤ 1 - s ^ 2 := by
    have : s ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    linarith
  have hs1 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1
  have hsqrt_le : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_le_sqrt h2
  rw [abs_div, abs_of_pos hs1]
  exact div_le_div₀ hr0 hs hr_sq hsqrt_le

private lemma contDiff_euc2_mk_pair {f₀ f₁ : Euc 2 → ℝ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun v : Euc 2 => (WithLp.toLp 2 ![f₀ v, f₁ v] : Euc 2)) := by
  have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => (fun i : Fin 2 => ![f₀ v, f₁ v] i)) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma contDiffOn_euc2_mk_pair {S : Set (Euc 2)} {f₀ f₁ : Euc 2 → ℝ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ S) (hf₁ : ContDiffOn ℝ ∞ f₁ S) :
    ContDiffOn ℝ ∞ (fun v : Euc 2 => (WithLp.toLp 2 ![f₀ v, f₁ v] : Euc 2)) S := by
  have hpi : ContDiffOn ℝ ∞ (fun v : Euc 2 => (fun i : Fin 2 => ![f₀ v, f₁ v] i)) S := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

/-- **Explicit Closed-Form `C^∞` Narrow Slab-Disc (`sub24_exists_narrowSlab_embeddedDisc`)**:
Inside `D_q.openImg`, constructs a smooth `EmbeddedDisc2D` `D_nar` such that:
1. `D_nar.openImg ⊆ D_q.openImg` (and every `u ∈ D_nar.openImg` satisfies `s² + y² < A²` and `-δ < y < h + δ`
   in rotated coordinates `s = (w 0 + w 1) / 2`, `y = (w 0 - w 1) / 2` where `w = D_q.φ_inv u`),
2. Every `w ∈ ball 0 2` with `((w 0 + w 1) / 2)^2 + ((w 0 - w 1) / 2)^2 ≤ R_0 ^ 2` and
   `0 ≤ (w 0 - w 1) / 2 ≤ h` satisfies `D_q.φ w ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1`,
3. Every finite point `pts j` avoids the boundary circle `D_nar.φ '' Metric.sphere (0 : Euc 2) 1`
   (i.e. `pts j ∈ D_nar.φ '' Metric.ball (0 : Euc 2) 1 ∨ pts j ∉ D_nar.disc`). -/
theorem sub24_exists_narrowSlab_embeddedDisc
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
  have hA_lt : A < R_1 := by dsimp only [A]; linarith
  have hA_le : A ≤ 1 / 2 := by linarith
  have hhd_A : h + δ ≤ A / 2 := by dsimp only [A]; linarith
  let r_max : ℝ := max (R_0 / A) ((h / 2) / (h / 2 + δ))
  have hr_pos : 0 < r_max := lt_of_lt_of_le (div_pos hR0 hA_pos) (le_max_left _ _)
  have hr_lt1 : r_max < 1 :=
    max_lt ((div_lt_one hA_pos).mpr hA_gt) ((div_lt_one (by linarith)).mpr (by linarith))
  have h1mr : 0 < 1 - r_max ^ 2 := by nlinarith only [hr_pos, hr_lt1]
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
    have hw1 := hw.1
    have hlt : ‖w‖ ^ 2 < 4 := by nlinarith only [hsq, hw1, hA_le, hA_pos]
    nlinarith only [hlt, norm_nonneg w]
  let slabFwd : ℝ → Euc 2 → Euc 2 := fun τ v =>
    let x := sub24Squash (M * τ * v 0)
    let y := h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1)
    let s := x * Real.sqrt (A ^ 2 - y ^ 2)
    WithLp.toLp 2 ![s + y, s - y]
  let slabInv : ℝ → Euc 2 → Euc 2 := fun τ w =>
    let s := (w 0 + w 1) / 2
    let y := (w 0 - w 1) / 2
    let x := s / Real.sqrt (A ^ 2 - y ^ 2)
    WithLp.toLp 2 ![sub24SquashInv x / (M * τ),
      sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)]
  -- Choose `τ ∈ (1/2, 1)` dodging the finite set `{‖slabInv 1 (D_q.φ_inv (pts j))‖}`:
  let badTau : Set ℝ := (Finset.univ.image fun j : Fin g => ‖slabInv 1 (D_q.φ_inv (pts j))‖ : Set ℝ)
  have hExTau : ∃ τ ∈ Set.Ioo (1 / 2 : ℝ) 1, τ ∉ badTau :=
    ((Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).sdiff (Finset.finite_toSet _)).nonempty
  obtain ⟨τ, hτ_mem, hτ_good⟩ := hExTau
  have hτ_pos : 0 < τ := by linarith [hτ_mem.1]
  have hMτ_pos : 0 < M * τ := mul_pos hM_pos hτ_pos
  have hFwd_mem : ∀ v : Euc 2, slabFwd τ v ∈ U_slab := fun v => by
    dsimp only [slabFwd, U_slab]
    set x := sub24Squash (M * τ * v 0)
    set q := sub24Squash (M * τ * v 1)
    set y := h / 2 + (h / 2 + δ) * q
    set s := x * Real.sqrt (A ^ 2 - y ^ 2)
    have hx : |x| < 1 := sub24Squash_abs_lt_one _
    have hq : |q| < 1 := sub24Squash_abs_lt_one _
    have hy_lo : -δ < y := by
      have hq1 : -1 < q := (abs_lt.mp hq).1
      have : -δ < h / 2 + (h / 2 + δ) * q := by nlinarith only [hq1, hh0, hδ0]
      exact this
    have hy_hi : y < h + δ := by
      have hq2 : q < 1 := (abs_lt.mp hq).2
      have : h / 2 + (h / 2 + δ) * q < h + δ := by nlinarith only [hq2, hh0, hδ0]
      exact this
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hy_lo, hy_hi, hh0, hδ0, hhd_A, hA_pos]
    change ((s + y + (s - y)) / 2) ^ 2 + ((s + y - (s - y)) / 2) ^ 2 < A ^ 2 ∧
      -δ < (s + y - (s - y)) / 2 ∧ (s + y - (s - y)) / 2 < h + δ
    have hs_eq : (s + y + (s - y)) / 2 = s := by ring
    have hy_eq : (s + y - (s - y)) / 2 = y := by ring
    rw [hs_eq, hy_eq]
    refine ⟨?_, hy_lo, hy_hi⟩
    have hx2 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith only [hx, abs_nonneg x]
    change (x * Real.sqrt (A ^ 2 - y ^ 2)) ^ 2 + y ^ 2 < A ^ 2
    rw [mul_pow, Real.sq_sqrt hAy.le]
    nlinarith only [hx2, hAy]
  have hFwd_left : ∀ v : Euc 2, slabInv τ (slabFwd τ v) = v := fun v => by
    dsimp only [slabFwd, slabInv]
    set x := sub24Squash (M * τ * v 0)
    set q := sub24Squash (M * τ * v 1)
    set y := h / 2 + (h / 2 + δ) * q
    set s := x * Real.sqrt (A ^ 2 - y ^ 2)
    have hq : |q| < 1 := sub24Squash_abs_lt_one _
    have hy_lo : -δ < y := by
      have : -1 < q := (abs_lt.mp hq).1
      have : -δ < h / 2 + (h / 2 + δ) * q := by nlinarith only [this, hh0, hδ0]
      exact this
    have hy_hi : y < h + δ := by
      have : q < 1 := (abs_lt.mp hq).2
      have : h / 2 + (h / 2 + δ) * q < h + δ := by nlinarith only [this, hh0, hδ0]
      exact this
    have hAy : 0 < A ^ 2 - y ^ 2 := by nlinarith only [hy_lo, hy_hi, hh0, hδ0, hhd_A, hA_pos]
    have hsqrt_pos : 0 < Real.sqrt (A ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hAy
    have hs_eq : (s + y + (s - y)) / 2 = s := by ring
    have hy_eq : (s + y - (s - y)) / 2 = y := by ring
    have hx_back : s / Real.sqrt (A ^ 2 - y ^ 2) = x := by
      dsimp only [s]; exact mul_div_cancel_right₀ x hsqrt_pos.ne'
    have hy_back : (y - h / 2) / (h / 2 + δ) = q := by
      dsimp only [y]; field_simp [(by linarith : (h / 2 + δ : ℝ) ≠ 0)]; ring
    ext i; fin_cases i
    · change sub24SquashInv ((s + y + (s - y)) / 2 / Real.sqrt (A ^ 2 - ((s + y - (s - y)) / 2) ^ 2)) / (M * τ) = v 0
      rw [hs_eq, hy_eq, hx_back, sub24Squash_leftInv, mul_div_cancel_left₀ _ hMτ_pos.ne']
    · change sub24SquashInv (((s + y - (s - y)) / 2 - h / 2) / (h / 2 + δ)) / (M * τ) = v 1
      rw [hy_eq, hy_back, sub24Squash_leftInv, mul_div_cancel_left₀ _ hMτ_pos.ne']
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
    have h1 : M * τ * (sub24SquashInv x / (M * τ)) = sub24SquashInv x :=
      mul_div_cancel₀ _ hMτ_pos.ne'
    have h2 : M * τ * (sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)) =
        sub24SquashInv ((y - h / 2) / (h / 2 + δ)) :=
      mul_div_cancel₀ _ hMτ_pos.ne'
    have hy_rec : h / 2 + (h / 2 + δ) * ((y - h / 2) / (h / 2 + δ)) = y := by
      field_simp [(by linarith only [hh0, hδ0] : (h / 2 + δ : ℝ) ≠ 0)]; ring
    have hs_rec : x * Real.sqrt (A ^ 2 - y ^ 2) = s := div_mul_cancel₀ s hsqrt_pos.ne'
    ext i; fin_cases i
    · change sub24Squash (M * τ * (sub24SquashInv x / (M * τ))) *
          Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * sub24Squash (M * τ *
            (sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) ^ 2) +
          (h / 2 + (h / 2 + δ) * sub24Squash (M * τ *
            (sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) = w 0
      rw [h1, h2, sub24Squash_rightInv hx_lt, sub24Squash_rightInv hy_lt, hy_rec, hs_rec]
      dsimp only [s, y]; ring
    · change sub24Squash (M * τ * (sub24SquashInv x / (M * τ))) *
          Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * sub24Squash (M * τ *
            (sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) ^ 2) -
          (h / 2 + (h / 2 + δ) * sub24Squash (M * τ *
            (sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)))) = w 1
      rw [h1, h2, sub24Squash_rightInv hx_lt, sub24Squash_rightInv hy_lt, hy_rec, hs_rec]
      dsimp only [s, y]; ring
  have hFwd_cd : ContDiff ℝ ∞ (slabFwd τ) := by
    have hc0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hx_cd : ContDiff ℝ ∞ (fun v : Euc 2 => sub24Squash (M * τ * v 0)) :=
      contDiff_sub24Squash.comp (contDiff_const.mul hc0)
    have hy_cd : ContDiff ℝ ∞ (fun v : Euc 2 => h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_sub24Squash.comp (contDiff_const.mul hc1)))
    have hsq_cd : ContDiff ℝ ∞ (fun v : Euc 2 =>
        Real.sqrt (A ^ 2 - (h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1)) ^ 2)) := by
      rw [contDiff_iff_contDiffAt]; intro v
      have hq := sub24Squash_abs_lt_one (M * τ * v 1)
      have hlo : -δ < h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1) := by
        nlinarith only [(abs_lt.mp hq).1, hh0, hδ0]
      have hhi : h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1) < h + δ := by
        nlinarith only [(abs_lt.mp hq).2, hh0, hδ0]
      have hAy : 0 < A ^ 2 - (h / 2 + (h / 2 + δ) * sub24Squash (M * τ * v 1)) ^ 2 := by
        nlinarith only [hlo, hhi, hh0, hδ0, hhd_A, hA_pos]
      exact (Real.contDiffAt_sqrt hAy.ne').comp v ((contDiff_const.sub (hy_cd.pow 2)).contDiffAt)
    have hs_cd := hx_cd.mul hsq_cd
    exact contDiff_euc2_mk_pair (hs_cd.add hy_cd) (hs_cd.sub hy_cd)
  have hInv_cd : ContDiffOn ℝ ∞ (slabInv τ) U_slab := by
    have hc0 : ContDiffOn ℝ ∞ (fun w : Euc 2 => w 0) U_slab :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
    have hc1 : ContDiffOn ℝ ∞ (fun w : Euc 2 => w 1) U_slab :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
    have hs_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => (w 0 + w 1) / 2) U_slab :=
      (hc0.add hc1).div_const 2
    have hy_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => (w 0 - w 1) / 2) U_slab :=
      (hc0.sub hc1).div_const 2
    have hsqrt_cd : ContDiffOn ℝ ∞ (fun w : Euc 2 => Real.sqrt (A ^ 2 - ((w 0 - w 1) / 2) ^ 2)) U_slab := by
      intro w hw
      have hw1 := hw.1
      have hAy : 0 < A ^ 2 - ((w 0 - w 1) / 2) ^ 2 := by
        nlinarith only [hw1, sq_nonneg ((w 0 + w 1) / 2)]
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
      have hAy : 0 < A ^ 2 - ((w 0 - w 1) / 2) ^ 2 := by
        nlinarith only [hw1, sq_nonneg ((w 0 + w 1) / 2)]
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
      have hw21 := hw.2.1; have hw22 := hw.2.2
      have hlt : |((w 0 - w 1) / 2 - h / 2) / (h / 2 + δ)| < 1 := by
        rw [abs_div, abs_of_pos (by linarith only [hh0, hδ0] : (0 : ℝ) < h / 2 + δ),
          div_lt_one (by linarith only [hh0, hδ0]), abs_lt]
        constructor <;> linarith only [hw21, hw22]
      exact abs_lt.mp hlt
    exact contDiffOn_euc2_mk_pair
      ((contDiffOn_sub24SquashInv.comp hx_cd hx_in).div_const (M * τ))
      ((contDiffOn_sub24SquashInv.comp ((hy_cd.sub contDiffOn_const).div_const (h / 2 + δ)) hy_in).div_const (M * τ))
  -- Build `D_nar : EmbeddedDisc2D`:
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
        have hfw : slabFwd τ v ∈ U_slab := hFwd_mem v
        have hfw2 : slabFwd τ v ∈ Metric.ball (0 : Euc 2) 2 := hUslab_ball2 hfw
        refine ⟨D_q.maps_to ▸ ⟨slabFwd τ v, hfw2, rfl⟩, ?_⟩
        change D_q.φ_inv (D_q.φ (slabFwd τ v)) ∈ U_pre
        rw [D_q.left_inv _ hfw2]
        exact ⟨hfw, by rw [Set.mem_preimage, hFwd_left v]; exact hv⟩
      · rintro ⟨hu_q, hu_slab, hu_b2⟩
        refine ⟨slabInv τ (D_q.φ_inv u), hu_b2, ?_⟩
        change D_q.φ (slabFwd τ (slabInv τ (D_q.φ_inv u))) = u
        rw [hFwd_right _ hu_slab, D_q.right_inv u hu_q]
    left_inv := fun v _ => by
      change slabInv τ (D_q.φ_inv (D_q.φ (slabFwd τ v))) = v
      rw [D_q.left_inv _ (hUslab_ball2 (hFwd_mem v)), hFwd_left v]
    right_inv := fun u hu => by
      change D_q.φ (slabFwd τ (slabInv τ (D_q.φ_inv u))) = u
      rw [hFwd_right _ hu.2.1, D_q.right_inv u hu.1] }
  refine ⟨D_nar, Set.inter_subset_left, fun u hu => hu.2.1, ?_, ?_⟩
  · intro w hwr hy0 hyh
    have hw_slab : w ∈ U_slab := ⟨by nlinarith only [hwr, hA_gt, hR0], by linarith only [hy0, hδ0], by linarith only [hyh, hδ0]⟩
    refine ⟨slabInv τ w, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      set s := (w 0 + w 1) / 2
      set y := (w 0 - w 1) / 2
      have hwr' : s ^ 2 + y ^ 2 ≤ R_0 ^ 2 := hwr
      have hy0' : 0 ≤ y := hy0
      have hyh' : y ≤ h := hyh
      have hAy : 0 < A ^ 2 - y ^ 2 := by
        have hw1 : s ^ 2 + y ^ 2 < A ^ 2 := hw_slab.1
        nlinarith only [hw1, sq_nonneg s]
      have hsp : 0 < Real.sqrt (A ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hAy
      have hx_le : |s / Real.sqrt (A ^ 2 - y ^ 2)| ≤ r_max := by
        refine le_trans ?_ (le_max_left _ _)
        rw [abs_div, abs_of_pos hsp, div_le_div_iff₀ hsp hA_pos]
        have hsq : (|s| * A) ^ 2 ≤ (R_0 * Real.sqrt (A ^ 2 - y ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hAy.le]
          have h1 : s ^ 2 ≤ R_0 ^ 2 - y ^ 2 := by linarith only [hwr']
          have h2 : s ^ 2 * A ^ 2 ≤ (R_0 ^ 2 - y ^ 2) * A ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg A)
          have h3 : R_0 ^ 2 ≤ A ^ 2 := by nlinarith only [hA_gt, hR0]
          nlinarith only [h2, h3, sq_nonneg y]
        nlinarith only [hsq, mul_nonneg (abs_nonneg s) hA_pos.le, mul_nonneg hR0.le hsp.le]
      have hy_le : |(y - h / 2) / (h / 2 + δ)| ≤ r_max := by
        refine le_trans ?_ (le_max_right _ _)
        rw [abs_div, abs_of_pos (by linarith only [hh0, hδ0] : (0 : ℝ) < h / 2 + δ)]
        have : |y - h / 2| ≤ h / 2 := abs_le.mpr ⟨by linarith only [hy0'], by linarith only [hyh']⟩
        exact div_le_div_of_nonneg_right this (by linarith only [hh0, hδ0])
      have hMτ_gt : r_max / Real.sqrt (1 - r_max ^ 2) < (1 / 2 : ℝ) * (M * τ) := by
        have hqnn : 0 ≤ r_max / Real.sqrt (1 - r_max ^ 2) :=
          div_nonneg hr_pos.le (Real.sqrt_nonneg _)
        have hM_def : M = 4 * (r_max / Real.sqrt (1 - r_max ^ 2)) + 1 := rfl
        have hτ1 : (1 / 2 : ℝ) < τ := hτ_mem.1
        nlinarith only [hqnn, hM_def, hτ1]
      have hv0 : |(slabInv τ w) 0| < 1 / 2 := by
        change |sub24SquashInv (s / Real.sqrt (A ^ 2 - y ^ 2)) / (M * τ)| < 1 / 2
        rw [abs_div, abs_of_pos hMτ_pos, div_lt_iff₀ hMτ_pos]
        have h1 := sub24SquashInv_abs_le hr_pos.le hr_lt1 hx_le
        linarith only [h1, hMτ_gt]
      have hv1 : |(slabInv τ w) 1| < 1 / 2 := by
        change |sub24SquashInv ((y - h / 2) / (h / 2 + δ)) / (M * τ)| < 1 / 2
        rw [abs_div, abs_of_pos hMτ_pos, div_lt_iff₀ hMτ_pos]
        have h1 := sub24SquashInv_abs_le hr_pos.le hr_lt1 hy_le
        linarith only [h1, hMτ_gt]
      have hsq : ‖slabInv τ w‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs]
        nlinarith only [hv0, hv1, abs_nonneg ((slabInv τ w) 0), abs_nonneg ((slabInv τ w) 1)]
      nlinarith only [hsq, norm_nonneg (slabInv τ w)]
    · change D_q.φ (slabFwd τ (slabInv τ w)) = D_q.φ w
      rw [hFwd_right w hw_slab]
  · intro j
    by_cases hmem : pts j ∈ D_nar.disc
    · left
      rcases hmem with ⟨v, hv_cl, hv_eq⟩
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_cl
      have hv_lt1 : ‖v‖ < 1 := by
        refine lt_of_le_of_ne hv1 fun h1 => hτ_good ?_
        have hv_eq_inv : v = slabInv τ (D_q.φ_inv (pts j)) := by
          have hli := D_nar.left_inv v (Metric.closedBall_subset_ball (by norm_num) hv_cl)
          change slabInv τ (D_q.φ_inv (D_nar.φ v)) = v at hli
          rw [hv_eq] at hli
          exact hli.symm
        have hscale : slabInv τ (D_q.φ_inv (pts j)) = τ⁻¹ • slabInv 1 (D_q.φ_inv (pts j)) := by
          ext i; fin_cases i
          · change sub24SquashInv _ / (M * τ) = τ⁻¹ * (sub24SquashInv _ / (M * 1))
            rw [mul_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
          · change sub24SquashInv _ / (M * τ) = τ⁻¹ * (sub24SquashInv _ / (M * 1))
            rw [mul_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        have hnorm_eq : ‖v‖ = τ⁻¹ * ‖slabInv 1 (D_q.φ_inv (pts j))‖ := by
          rw [hv_eq_inv, hscale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
        have hτ_eq : τ = ‖slabInv 1 (D_q.φ_inv (pts j))‖ := by
          rw [h1] at hnorm_eq
          have := congrArg (fun x => τ * x) hnorm_eq
          rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul] at this
          exact this
        rw [hτ_eq]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact ⟨v, mem_ball_zero_iff.mpr hv_lt1, hv_eq⟩
    · exact Or.inr hmem

end NarrowSlabDisc

/-! ## Section 2: Chart Openness & Clifford Box / Sector Shrinkage -/

section ChartOpenAndShrink

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- For any open `U ⊆ Metric.ball (0 : Euc4) 4`, `C.scaledEmbed '' U` is open in `M`. -/
lemma sub24_scaledEmbed_image_isOpen (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {U : Set Euc4} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball (0 : Euc4) 4) :
    IsOpen (C.scaledEmbed '' U) := by
  have hB4_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
    v0Chart_isOpen_scaledEmbed_ball C (by norm_num : (0 : ℝ) < 4) hR4.le
  have hB4_src : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.e.source := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
    have hmem : C.scaledAffine z ∈ Metric.closedBall C.center C.radius := by
      rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [C.scale_pos]
    exact C.e.map_target (C.closedBall_subset_target hmem)
  have hEq : C.scaledEmbed '' U =
      (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) ∩ (v0ChartUnscale C) ⁻¹' U := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hU_sub hz, rfl⟩, by
        rw [Set.mem_preimage, v0ChartUnscale_scaledEmbed C hR4.le
          (Metric.ball_subset_closedBall (hU_sub hz))]
        exact hz⟩
    · rintro ⟨⟨z, hz4, rfl⟩, hzU⟩
      rw [Set.mem_preimage, v0ChartUnscale_scaledEmbed C hR4.le
        (Metric.ball_subset_closedBall hz4)] at hzU
      exact ⟨z, hzU, rfl⟩
  rw [hEq]
  have hun_cont : ContinuousOn (v0ChartUnscale C) (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) := by
    unfold v0ChartUnscale
    exact ((C.e.continuousOn.mono hB4_src).sub continuousOn_const).const_smul C.scale⁻¹
  exact hun_cont.isOpen_inter_preimage hB4_open hU_open

/-- Core compact model strip on the Whitney quarter `cliffDirPair = (1,0,1,0)` up to `y_hi`:
`{cliffRhoSq ≤ cliffR0², 0 ≤ ‖fst‖ - ‖snd‖ ≤ y_hi, cliffDirPair = cliffordParam 1 (0, 0)}`. -/
def sub24ModelKHi (y_hi : ℝ) : Set Euc4 :=
  {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 ∧
    0 ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ y_hi ∧
    cliffDirPair z = DiffTop.cliffordParam 1 (0, 0)}

/-- Compact shrinkage: any open neighborhood `W` of `sub24ModelKHi y_hi` contains
`sub24CliffordRadBoxOut t (-t) y_hi (closedBall (cliffordParam 1 (0, 0)) t)` for some tiny `t > 0`. -/
theorem sub24_exists_t_radBoxOut_subset_open {y_hi : ℝ} (hyhi : 0 ≤ y_hi)
    {W : Set Euc4} (hW_open : IsOpen W) (hK_sub : sub24ModelKHi y_hi ⊆ W) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 256 ∧ cliffR0 + 2 * t ≤ 1 / 16 ∧
      sub24CliffordRadBoxOut t (-t) y_hi (Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) t) ⊆ W := by
  let tSeq : ℕ → ℝ := fun n => (1 / 256 : ℝ) / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < tSeq n := by positivity
  have ht_le (n : ℕ) : tSeq n ≤ 1 / 256 := by
    dsimp only [tSeq]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have ht_16 (n : ℕ) : cliffR0 + 2 * tSeq n ≤ 1 / 16 := by
    have hsq : cliffR0 ^ 2 < (1 / 32 : ℝ) ^ 2 := by rw [cliffR0_sq]; norm_num
    have hc32 : cliffR0 < 1 / 32 := by nlinarith [cliffR0_pos]
    linarith [ht_le n]
  by_contra hNo
  push Not at hNo
  have hEx : ∀ n : ℕ, ∃ z : Euc4,
      z ∈ sub24CliffordRadBoxOut (tSeq n) (-tSeq n) y_hi
        (Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) (tSeq n)) ∧ z ∉ W := fun n =>
    Set.not_subset.mp (hNo (tSeq n) (ht_pos n) (ht_le n) (ht_16 n))
  choose z hz_box hz_notW using hEx
  let K_env : Set Euc4 := sub24CliffordRadBox (1 / 4) (-1) (max (3 * y_hi) 1) Set.univ
  have hKenv_cpt : IsCompact K_env :=
    isCompact_sub24CliffordRadBox (by norm_num) le_rfl isClosed_univ
  have hz_env : ∀ n : ℕ, z n ∈ K_env := fun n => by
    have hlam_le3 : (cliffR0 + 2 * tSeq n) / cliffR0 ≤ 3 := by
      rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith [ht_16 n]
    have hlam_pos : 0 < (cliffR0 + 2 * tSeq n) / cliffR0 := div_pos (by linarith [cliffR0_pos, ht_pos n]) cliffR0_pos
    have hr_le : ((cliffR0 + 2 * tSeq n) / cliffR0) * (cliffR0 + tSeq n) ≤ 1 / 4 := by
      have : cliffR0 + tSeq n ≤ 1 / 16 := by linarith [ht_pos n, ht_16 n]
      nlinarith [cliffR0_pos, ht_pos n]
    refine ⟨(hz_box n).1.trans (sq_le_sq' (by nlinarith [cliffR0_pos, ht_pos n]) hr_le), ?_, ?_, trivial⟩
    · have := (hz_box n).2.1
      have h3t : -1 ≤ ((cliffR0 + 2 * tSeq n) / cliffR0) * (-tSeq n) := by nlinarith [ht_le n]
      linarith
    · have := (hz_box n).2.2.1
      have h3y : ((cliffR0 + 2 * tSeq n) / cliffR0) * y_hi ≤ max (3 * y_hi) 1 :=
        le_trans (by nlinarith) (le_max_left _ _)
      linarith
  obtain ⟨z₀, hz₀_env, φ, hφ_mono, hφ_tend⟩ := hKenv_cpt.tendsto_subseq hz_env
  have ht_tend : Tendsto (fun n => tSeq (φ n)) atTop (nhds 0) := by
    have h0 : Tendsto tSeq atTop (nhds 0) := by
      simpa [tSeq, div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 256 : ℝ)
    exact h0.comp hφ_mono.tendsto_atTop
  have hlam_tend : Tendsto (fun n => (cliffR0 + 2 * tSeq (φ n)) / cliffR0) atTop (nhds 1) := by
    have h1 : Tendsto (fun n => (cliffR0 + 2 * tSeq (φ n)) / cliffR0) atTop
        (nhds ((cliffR0 + 2 * 0) / cliffR0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_tend)).div_const cliffR0
    simpa [cliffR0_pos.ne'] using h1
  have hrho0 : cliffRhoSq z₀ ≤ cliffR0 ^ 2 := by
    have hL : Tendsto (fun n => cliffRhoSq (z (φ n))) atTop (nhds (cliffRhoSq z₀)) :=
      (continuous_cliffRhoSq.tendsto z₀).comp hφ_tend
    have hR : Tendsto (fun n => (((cliffR0 + 2 * tSeq (φ n)) / cliffR0) *
        (cliffR0 + tSeq (φ n))) ^ 2) atTop (nhds (cliffR0 ^ 2)) := by
      simpa using (hlam_tend.mul ((tendsto_const_nhds (x := cliffR0)).add ht_tend)).pow 2
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => (hz_box (φ n)).1)
  have hdiff_tend : Tendsto (fun n => ‖euc4FstCLM (z (φ n))‖ - ‖euc4SndCLM (z (φ n))‖) atTop
      (nhds (‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖)) :=
    ((euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm).tendsto z₀).comp hφ_tend
  have hdiff_lo : 0 ≤ ‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖ := by
    have hL : Tendsto (fun n => ((cliffR0 + 2 * tSeq (φ n)) / cliffR0) * (-tSeq (φ n))) atTop (nhds 0) := by
      simpa using hlam_tend.mul ht_tend.neg
    exact le_of_tendsto_of_tendsto hL hdiff_tend (Eventually.of_forall fun n => (hz_box (φ n)).2.1)
  have hdiff_hi : ‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖ ≤ y_hi := by
    have hR : Tendsto (fun n => ((cliffR0 + 2 * tSeq (φ n)) / cliffR0) * y_hi) atTop (nhds y_hi) := by
      simpa using hlam_tend.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hdiff_tend hR (Eventually.of_forall fun n => (hz_box (φ n)).2.2.1)
  have hdir_eq : cliffDirPair z₀ = DiffTop.cliffordParam 1 (0, 0) := by
    have hnz : ∀ w ∈ K_env, euc4FstCLM w ≠ 0 ∧ euc4SndCLM w ≠ 0 := fun w hw => by
      obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hw.1
      exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
        norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
    have hopen_nz : IsOpen {w : Euc4 | euc4FstCLM w ≠ 0 ∧ euc4SndCLM w ≠ 0} :=
      (isOpen_ne.preimage euc4FstCLM.continuous).inter (isOpen_ne.preimage euc4SndCLM.continuous)
    have hdir_cont : ContinuousAt cliffDirPair z₀ :=
      continuousOn_cliffDirPair.continuousAt (hopen_nz.mem_nhds (hnz z₀ hz₀_env))
    have hdist_tend : Tendsto (fun n => dist (cliffDirPair (z (φ n))) (DiffTop.cliffordParam 1 (0, 0)))
        atTop (nhds (dist (cliffDirPair z₀) (DiffTop.cliffordParam 1 (0, 0)))) :=
      ((continuous_id.dist continuous_const).tendsto _).comp (hdir_cont.tendsto.comp hφ_tend)
    have hle0 : dist (cliffDirPair z₀) (DiffTop.cliffordParam 1 (0, 0)) ≤ 0 :=
      le_of_tendsto_of_tendsto hdist_tend ht_tend
        (Eventually.of_forall fun n => Metric.mem_closedBall.mp (hz_box (φ n)).2.2.2)
    exact dist_le_zero.mp hle0
  have hz₀_W : z₀ ∈ W := hK_sub ⟨hrho0, hdiff_lo, hdiff_hi, hdir_eq⟩
  obtain ⟨N, hN⟩ := (hφ_tend.eventually (hW_open.mem_nhds hz₀_W)).exists_forall_of_atTop
  exact hz_notW (φ N) (hN N le_rfl)

/-- Closed radial ray segment from `(1, 0, 1, 0)` to `z₀` inside the Whitney quarter. -/
def sub24ModelRaySeg (z₀ : Euc4) : Set Euc4 :=
  {w : Euc4 | ∃ s ∈ Set.Icc (0 : ℝ) 1,
    w = WithLp.toLp 2 ![1 + s * (‖euc4FstCLM z₀‖ - 1), 0, 1 + s * (‖euc4SndCLM z₀‖ - 1), 0]}

/-- Compact shrinkage for two-slope single-ray radial-sector boxes:
any open neighborhood `W` of `sub24ModelRaySeg z₀` contains
`sub24CliffordSectorBoxOut t (α₀ - t) (α₀ + t) (γ₀ - t) (γ₀ + t) (closedBall e t)` for tiny `t > 0`. -/
theorem sub24_exists_t_sectorBoxOut_subset_open {z₀ : Euc4}
    (_hz₀_rho : cliffRhoSq z₀ = cliffR0 ^ 2)
    {W : Set Euc4} (hW_open : IsOpen W) (hRay_sub : sub24ModelRaySeg z₀ ⊆ W) :
    let α₀ := (‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖) / cliffR0
    let γ₀ := ((‖euc4FstCLM z₀‖ - 1) + (‖euc4SndCLM z₀‖ - 1)) / cliffR0
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 256 ∧ cliffR0 + 2 * t ≤ 1 / 16 ∧
      sub24CliffordSectorBoxOut t (α₀ - t) (α₀ + t) (γ₀ - t) (γ₀ + t)
        (Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) t) ⊆ W := by
  intro α₀ γ₀
  let tSeq : ℕ → ℝ := fun n => (1 / 256 : ℝ) / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < tSeq n := by positivity
  have ht_le (n : ℕ) : tSeq n ≤ 1 / 256 := by
    dsimp only [tSeq]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have ht_16 (n : ℕ) : cliffR0 + 2 * tSeq n ≤ 1 / 16 := by
    have hsq : cliffR0 ^ 2 < (1 / 32 : ℝ) ^ 2 := by rw [cliffR0_sq]; norm_num
    have hc32 : cliffR0 < 1 / 32 := by nlinarith [cliffR0_pos]
    linarith [ht_le n]
  by_contra hNo
  push Not at hNo
  have hEx : ∀ n : ℕ, ∃ z : Euc4,
      z ∈ sub24CliffordSectorBoxOut (tSeq n) (α₀ - tSeq n) (α₀ + tSeq n)
        (γ₀ - tSeq n) (γ₀ + tSeq n)
        (Metric.closedBall (DiffTop.cliffordParam 1 (0, 0)) (tSeq n)) ∧ z ∉ W := fun n =>
    Set.not_subset.mp (hNo (tSeq n) (ht_pos n) (ht_le n) (ht_16 n))
  choose z hz_sec hz_notW using hEx
  let K_env : Set Euc4 := {w : Euc4 | cliffRhoSq w ≤ (1 / 4 : ℝ) ^ 2}
  have hKenv_cpt : IsCompact K_env :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      (isClosed_le continuous_cliffRhoSq continuous_const)
      fun _ hw => Metric.ball_subset_closedBall
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl hw).2.2.2.2
  have hz_env : ∀ n : ℕ, z n ∈ K_env := fun n => by
    have hlam_le3 : (cliffR0 + 2 * tSeq n) / cliffR0 ≤ 3 := by
      rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith [ht_16 n]
    have hlam_pos : 0 < (cliffR0 + 2 * tSeq n) / cliffR0 :=
      div_pos (by linarith [cliffR0_pos, ht_pos n]) cliffR0_pos
    have hr_le : ((cliffR0 + 2 * tSeq n) / cliffR0) * (cliffR0 + tSeq n) ≤ 1 / 4 := by
      have : cliffR0 + tSeq n ≤ 1 / 16 := by linarith [ht_pos n, ht_16 n]
      nlinarith [cliffR0_pos, ht_pos n]
    exact (hz_sec n).1.trans (sq_le_sq' (by nlinarith only [hlam_pos, cliffR0_pos, ht_pos n]) hr_le)
  obtain ⟨w, hw_env, φ, hφ_mono, hφ_tend⟩ := hKenv_cpt.tendsto_subseq hz_env
  have ht_tend : Tendsto (fun n => tSeq (φ n)) atTop (nhds 0) := by
    have h0 : Tendsto tSeq atTop (nhds 0) := by
      simpa [tSeq, div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 256 : ℝ)
    exact h0.comp hφ_mono.tendsto_atTop
  have hlam_tend : Tendsto (fun n => (cliffR0 + 2 * tSeq (φ n)) / cliffR0) atTop (nhds 1) := by
    have h1 : Tendsto (fun n => (cliffR0 + 2 * tSeq (φ n)) / cliffR0) atTop
        (nhds ((cliffR0 + 2 * 0) / cliffR0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_tend)).div_const cliffR0
    simpa [cliffR0_pos.ne'] using h1
  have hrho_w : cliffRhoSq w ≤ cliffR0 ^ 2 := by
    have hL := (continuous_cliffRhoSq.tendsto w).comp hφ_tend
    have hR : Tendsto (fun n => (((cliffR0 + 2 * tSeq (φ n)) / cliffR0) *
        (cliffR0 + tSeq (φ n))) ^ 2) atTop (nhds (cliffR0 ^ 2)) := by
      simpa using (hlam_tend.mul (tendsto_const_nhds.add ht_tend)).pow 2
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => (hz_sec (φ n)).1)
  have hsq_tend : Tendsto (fun n => Real.sqrt (cliffRhoSq (z (φ n)))) atTop
      (nhds (Real.sqrt (cliffRhoSq w))) :=
    ((Real.continuous_sqrt.comp continuous_cliffRhoSq).tendsto w).comp hφ_tend
  have hdiff_tend : Tendsto (fun n => ‖euc4FstCLM (z (φ n))‖ - ‖euc4SndCLM (z (φ n))‖) atTop
      (nhds (‖euc4FstCLM w‖ - ‖euc4SndCLM w‖)) :=
    ((euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm).tendsto w).comp hφ_tend
  have hsum_tend : Tendsto (fun n => (‖euc4FstCLM (z (φ n))‖ - 1) + (‖euc4SndCLM (z (φ n))‖ - 1)) atTop
      (nhds ((‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1))) :=
    (((euc4FstCLM.continuous.norm.sub continuous_const).add
      (euc4SndCLM.continuous.norm.sub continuous_const)).tendsto w).comp hφ_tend
  have hdiff_eq : ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ = α₀ * Real.sqrt (cliffRhoSq w) := by
    have hlo : α₀ * Real.sqrt (cliffRhoSq w) ≤ ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ := by
      have hL : Tendsto (fun n => (α₀ - tSeq (φ n)) * Real.sqrt (cliffRhoSq (z (φ n)))) atTop
          (nhds (α₀ * Real.sqrt (cliffRhoSq w))) := by
        simpa using (tendsto_const_nhds.sub ht_tend).mul hsq_tend
      exact le_of_tendsto_of_tendsto hL hdiff_tend (Eventually.of_forall fun n => (hz_sec (φ n)).2.1)
    have hhi : ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ ≤ α₀ * Real.sqrt (cliffRhoSq w) := by
      have hR : Tendsto (fun n => (α₀ + tSeq (φ n)) * Real.sqrt (cliffRhoSq (z (φ n)))) atTop
          (nhds (α₀ * Real.sqrt (cliffRhoSq w))) := by
        simpa using (tendsto_const_nhds.add ht_tend).mul hsq_tend
      exact le_of_tendsto_of_tendsto hdiff_tend hR (Eventually.of_forall fun n => (hz_sec (φ n)).2.2.1)
    linarith
  have hsum_eq : (‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1) = γ₀ * Real.sqrt (cliffRhoSq w) := by
    have hlo : γ₀ * Real.sqrt (cliffRhoSq w) ≤ (‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1) := by
      have hL : Tendsto (fun n => (γ₀ - tSeq (φ n)) * Real.sqrt (cliffRhoSq (z (φ n)))) atTop
          (nhds (γ₀ * Real.sqrt (cliffRhoSq w))) := by
        simpa using (tendsto_const_nhds.sub ht_tend).mul hsq_tend
      exact le_of_tendsto_of_tendsto hL hsum_tend (Eventually.of_forall fun n => (hz_sec (φ n)).2.2.2.1)
    have hhi : (‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1) ≤ γ₀ * Real.sqrt (cliffRhoSq w) := by
      have hR : Tendsto (fun n => (γ₀ + tSeq (φ n)) * Real.sqrt (cliffRhoSq (z (φ n)))) atTop
          (nhds (γ₀ * Real.sqrt (cliffRhoSq w))) := by
        simpa using (tendsto_const_nhds.add ht_tend).mul hsq_tend
      exact le_of_tendsto_of_tendsto hsum_tend hR (Eventually.of_forall fun n => (hz_sec (φ n)).2.2.2.2.1)
    linarith
  have hnz_w : euc4FstCLM w ≠ 0 ∧ euc4SndCLM w ≠ 0 := by
    obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) hw_env
    exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
      norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
  have hdir_w : cliffDirPair w = DiffTop.cliffordParam 1 (0, 0) := by
    have hopen_nz : IsOpen {u : Euc4 | euc4FstCLM u ≠ 0 ∧ euc4SndCLM u ≠ 0} :=
      (isOpen_ne.preimage euc4FstCLM.continuous).inter (isOpen_ne.preimage euc4SndCLM.continuous)
    have hdir_cont : ContinuousAt cliffDirPair w :=
      continuousOn_cliffDirPair.continuousAt (hopen_nz.mem_nhds hnz_w)
    have hdist_tend : Tendsto (fun n => dist (cliffDirPair (z (φ n))) (DiffTop.cliffordParam 1 (0, 0)))
        atTop (nhds (dist (cliffDirPair w) (DiffTop.cliffordParam 1 (0, 0)))) :=
      ((continuous_id.dist continuous_const).tendsto _).comp (hdir_cont.tendsto.comp hφ_tend)
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto hdist_tend ht_tend
      (Eventually.of_forall fun n => Metric.mem_closedBall.mp (hz_sec (φ n)).2.2.2.2.2))
  let s : ℝ := Real.sqrt (cliffRhoSq w) / cliffR0
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) cliffR0_pos.le, ?_⟩
    rw [div_le_one cliffR0_pos]
    have := Real.sqrt_le_sqrt hrho_w
    rwa [Real.sqrt_sq cliffR0_pos.le] at this
  have hfst_eq : ‖euc4FstCLM w‖ = 1 + s * (‖euc4FstCLM z₀‖ - 1) := by
    have h1 : ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ = s * (‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖) := by
      rw [hdiff_eq]; dsimp only [α₀, s]; ring
    have h2 : (‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1) =
        s * ((‖euc4FstCLM z₀‖ - 1) + (‖euc4SndCLM z₀‖ - 1)) := by
      rw [hsum_eq]; dsimp only [γ₀, s]; ring
    linarith
  have hsnd_eq : ‖euc4SndCLM w‖ = 1 + s * (‖euc4SndCLM z₀‖ - 1) := by
    have h1 : ‖euc4FstCLM w‖ - ‖euc4SndCLM w‖ = s * (‖euc4FstCLM z₀‖ - ‖euc4SndCLM z₀‖) := by
      rw [hdiff_eq]; dsimp only [α₀, s]; ring
    have h2 : (‖euc4FstCLM w‖ - 1) + (‖euc4SndCLM w‖ - 1) =
        s * ((‖euc4FstCLM z₀‖ - 1) + (‖euc4SndCLM z₀‖ - 1)) := by
      rw [hsum_eq]; dsimp only [γ₀, s]; ring
    linarith
  have hw_ray : w ∈ sub24ModelRaySeg z₀ := by
    refine ⟨s, hs_mem, ?_⟩
    have hn1 : 0 < ‖euc4FstCLM w‖ := norm_pos_iff.mpr hnz_w.1
    have hn2 : 0 < ‖euc4SndCLM w‖ := norm_pos_iff.mpr hnz_w.2
    have h0 := congrArg (fun u : Euc4 => u 0) hdir_w
    have h1 := congrArg (fun u : Euc4 => u 1) hdir_w
    have h2 := congrArg (fun u : Euc4 => u 2) hdir_w
    have h3 := congrArg (fun u : Euc4 => u 3) hdir_w
    simp only [cliffDirPair, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
      DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    ext i; fin_cases i
    · change w 0 = 1 + s * (‖euc4FstCLM z₀‖ - 1)
      rw [← hfst_eq]; exact ((inv_mul_eq_one₀ hn1.ne').mp h0).symm
    · change w 1 = 0
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hn1.ne')
    · change w 2 = 1 + s * (‖euc4SndCLM z₀‖ - 1)
      rw [← hsnd_eq]; exact ((inv_mul_eq_one₀ hn2.ne').mp h2).symm
    · change w 3 = 0
      exact (mul_eq_zero.mp h3).resolve_left (inv_ne_zero hn2.ne')
  have hw_W : w ∈ W := hRay_sub hw_ray
  obtain ⟨N, hN⟩ := (hφ_tend.eventually (hW_open.mem_nhds hw_W)).exists_forall_of_atTop
  exact hz_notW (φ N) (hN N le_rfl)

end ChartOpenAndShrink

#print axioms sub24_exists_narrowSlab_embeddedDisc
#print axioms sub24_scaledEmbed_image_isOpen
#print axioms sub24_exists_t_radBoxOut_subset_open
#print axioms sub24_exists_t_sectorBoxOut_subset_open

end Poincare4DModern.Core
