import Submission.P4D.Port436
import Submission.P4D.OAI.DifferentialTopology.Handles.ResolvedStage
import Submission.P4D.OAI.DifferentialTopology.Handles.DiskFillingCriterion
import Submission.P4D.OAIBridge.EuclideanCompat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

/-!
# Explicit `C^∞` Local Framed 1-Kink Model in `ℂ × ℂ` (`A8_LocalKinkModel`)

Constructs an explicit closed-form `C^∞` framed immersion `kinkFramed (σ : Bool) : ℂ × ℂ → ℂ × ℂ`
supported in `ball 0 (3/4)` with:
- `kinkCore σ z = (z, 0)` for `‖z‖ ≥ 3/4`,
- `kinkCore σ '' ball 0 1 ⊆ ball 0 1 ×ˢ ball 0 (1/2)`,
- exactly ONE transverse double point `{(0, +1/4), (0, -1/4)}` (`I/4` and `-I/4`) of exact
  orientation sign `+1` (`σ = true`) or `-1` (`σ = false`),
- global `C^∞` normal framing `kinkFramed σ` with `Bijective (fderiv ℝ (kinkFramed σ) (z, 0))` and
  `det > 0` at every `z ∈ ℂ`,
- exact outer boundary framing `kinkFramed σ (z, w) = (z, (z / ‖z‖)^(±2) * w)` for `‖z‖ ≥ 3/4`.

Zero `sorry`, zero axioms beyond `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace OAIBridge

open Set Function Filter Topology Metric Module
open scoped ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-! ## Section 1 — Smooth radial cutoff `kinkChi`, `kinkG`, `kinkH` -/

/-- Smooth cutoff equal to `1` on `(-∞, 4]` and `0` on `[9, ∞)`, strictly decreasing on `(4, 9)`. -/
def kinkChi (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - 4) / 5)

lemma contDiff_kinkChi : ContDiff ℝ ∞ kinkChi := by
  unfold kinkChi
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 5))

lemma kinkChi_eq_one {t : ℝ} (ht : t ≤ 4) : kinkChi t = 1 := by
  unfold kinkChi
  have h0 : (t - 4) / 5 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  rw [Real.smoothTransition.zero_of_nonpos h0, sub_zero]

lemma kinkChi_eq_zero {t : ℝ} (ht : 9 ≤ t) : kinkChi t = 0 := by
  unfold kinkChi
  have h1 : 1 ≤ (t - 4) / 5 := by linarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

lemma kinkChi_nonneg (t : ℝ) : 0 ≤ kinkChi t := by
  unfold kinkChi; linarith [Real.smoothTransition.le_one ((t - 4) / 5)]

lemma kinkChi_le_one (t : ℝ) : kinkChi t ≤ 1 := by
  unfold kinkChi; linarith [Real.smoothTransition.nonneg ((t - 4) / 5)]

lemma kinkChi_pos {t : ℝ} (ht : t < 9) : 0 < kinkChi t := by
  unfold kinkChi
  have hlt : (t - 4) / 5 < 1 := by linarith
  have hst : Real.smoothTransition ((t - 4) / 5) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one hlt
  linarith

lemma deriv_kinkChi_nonpos (t : ℝ) : deriv kinkChi t ≤ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s - 4) / 5) (1 / 5) t :=
    ((hasDerivAt_id t).sub_const 4).div_const (5 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Real.smoothTransition ((s - 4) / 5))
      (deriv Real.smoothTransition ((t - 4) / 5) * (1 / 5)) t :=
    (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp t h1
  have h3 : HasDerivAt kinkChi (-(deriv Real.smoothTransition ((t - 4) / 5) * (1 / 5))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub h2).congr_deriv (by ring)
  rw [h3.deriv]
  have hd : 0 ≤ deriv Real.smoothTransition ((t - 4) / 5) :=
    Real.smoothTransition.monotone.deriv_nonneg
  linarith

/-- Rational bump `g(t) = kinkChi t / (t + 1)`. -/
def kinkG (t : ℝ) : ℝ :=
  kinkChi t / (t + 1)

/-- Radial profile `h(t) = 1 - 2 * kinkG t`. -/
def kinkH (t : ℝ) : ℝ :=
  1 - 2 * kinkG t

lemma contDiffOn_kinkG : ContDiffOn ℝ ∞ kinkG {t : ℝ | -1 < t} := by
  unfold kinkG
  exact contDiff_kinkChi.contDiffOn.div (contDiff_id.add contDiff_const).contDiffOn
    fun t ht => by linarith [show -1 < t from ht]

lemma contDiffOn_kinkH : ContDiffOn ℝ ∞ kinkH {t : ℝ | -1 < t} :=
  contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_kinkG)

lemma kinkG_eq_inv {t : ℝ} (ht : t ≤ 4) : kinkG t = 1 / (t + 1) := by
  simp [kinkG, kinkChi_eq_one ht]

lemma kinkG_eq_zero {t : ℝ} (ht : 9 ≤ t) : kinkG t = 0 := by
  simp [kinkG, kinkChi_eq_zero ht]

lemma kinkH_eq_one {t : ℝ} (ht : 9 ≤ t) : kinkH t = 1 := by
  simp [kinkH, kinkG_eq_zero ht]

lemma kinkG_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kinkG t :=
  div_nonneg (kinkChi_nonneg t) (by linarith)

lemma kinkG_le_inv {t : ℝ} (ht : 0 ≤ t) : kinkG t ≤ 1 / (t + 1) :=
  div_le_div_of_nonneg_right (kinkChi_le_one t) (by linarith)

lemma kinkG_le_one {t : ℝ} (ht : 0 ≤ t) : kinkG t ≤ 1 := by
  have h1 := kinkG_le_inv ht
  have h2 : 1 / (t + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

lemma kinkG_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) : 0 < kinkG t :=
  div_pos (kinkChi_pos ht9) (by linarith)

lemma kinkH_abs_le_one {t : ℝ} (ht : 0 ≤ t) : |kinkH t| ≤ 1 := by
  unfold kinkH
  rw [abs_le]
  have h0 := kinkG_nonneg ht
  have h1 := kinkG_le_one ht
  constructor <;> linarith

lemma kinkH_ge_three_fifths {t : ℝ} (ht : 4 ≤ t) : (3 / 5 : ℝ) ≤ kinkH t := by
  unfold kinkH
  have h1 : kinkG t ≤ 1 / (t + 1) := kinkG_le_inv (by linarith)
  have h2 : 1 / (t + 1) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma hasDerivAt_kinkG {t : ℝ} (ht : -1 < t) :
    HasDerivAt kinkG ((deriv kinkChi t * (t + 1) - kinkChi t) / (t + 1) ^ 2) t := by
  have hd : HasDerivAt kinkChi (deriv kinkChi t) t :=
    (contDiff_kinkChi.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt
  have hden : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const (1 : ℝ)
  exact (hd.div hden (by linarith)).congr_deriv (by ring)

lemma deriv_kinkG_eq {t : ℝ} (ht : -1 < t) :
    deriv kinkG t = (deriv kinkChi t * (t + 1) - kinkChi t) / (t + 1) ^ 2 :=
  (hasDerivAt_kinkG ht).deriv

lemma deriv_kinkG_nonpos {t : ℝ} (ht : 0 ≤ t) : deriv kinkG t ≤ 0 := by
  rw [deriv_kinkG_eq (by linarith)]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have h1 : deriv kinkChi t * (t + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (deriv_kinkChi_nonpos t) (by linarith)
  linarith [kinkChi_nonneg t]

lemma deriv_kinkG_neg {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) : deriv kinkG t < 0 := by
  rw [deriv_kinkG_eq (by linarith)]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h1 : deriv kinkChi t * (t + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (deriv_kinkChi_nonpos t) (by linarith)
  linarith [kinkChi_pos ht9]

lemma deriv_kinkG_eq_neg_inv_sq {t : ℝ} (ht0 : -1 < t) (ht4 : t < 4) :
    deriv kinkG t = -1 / (t + 1) ^ 2 := by
  have hev : kinkChi =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht4) fun s hs => kinkChi_eq_one hs.le
  rw [deriv_kinkG_eq ht0, hev.deriv_eq, deriv_const, zero_mul, zero_sub, kinkChi_eq_one ht4.le]

lemma deriv_kinkG_eq_zero {t : ℝ} (ht : 9 < t) : deriv kinkG t = 0 := by
  have hev : kinkG =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => kinkG_eq_zero hs.le
  rw [hev.deriv_eq, deriv_const]

lemma hasDerivAt_kinkH {t : ℝ} (ht : -1 < t) :
    HasDerivAt kinkH (-2 * deriv kinkG t) t := by
  have hg : HasDerivAt kinkG (deriv kinkG t) t := by
    rw [deriv_kinkG_eq ht]; exact hasDerivAt_kinkG ht
  exact ((hasDerivAt_const t (1 : ℝ)).sub (hg.const_mul 2)).congr_deriv (by ring)

/-! ## Section 2 — Unscaled 1-kink core immersion `kinkCoreRaw` -/

/-- Unscaled `C^∞` 1-kink immersion `ℂ → ℂ × ℂ`, flat `(z, 0)` for `‖z‖ ≥ 3`, with unique
transverse double point `{I, -I}` of sign `+1` (`σ = true`) or `-1` (`σ = false`). -/
def kinkCoreRaw (σ : Bool) (z : ℂ) : complexTwoSpace :=
  let a := z.re
  let b := z.im
  let r2 := a ^ 2 + b ^ 2
  let g := kinkG r2
  let h := kinkH r2
  let s : ℝ := if σ then 1 else -1
  (toComplex a (b * h), toComplex g (s * a * b * g))

/-- Conjugation of the second `ℂ` factor (orientation-reversing involution fixing `ℂ × ℝ`). -/
def flipNormalIm (p : complexTwoSpace) : complexTwoSpace :=
  (p.1, starRingEnd ℂ p.2)

lemma flipNormalIm_invol (p : complexTwoSpace) : flipNormalIm (flipNormalIm p) = p := by
  simp [flipNormalIm]

lemma kinkCoreRaw_false_eq (z : ℂ) :
    kinkCoreRaw false z = flipNormalIm (kinkCoreRaw true z) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext <;> simp [kinkCoreRaw, flipNormalIm]

lemma kinkCoreRaw_eq_plane {σ : Bool} {z : ℂ} (hz : 9 ≤ z.re ^ 2 + z.im ^ 2) :
    kinkCoreRaw σ z = (z, 0) := by
  dsimp only [kinkCoreRaw]
  rw [kinkG_eq_zero hz, kinkH_eq_one hz]
  apply Prod.ext
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

lemma kinkCoreRaw_eq_plane_of_norm {σ : Bool} {z : ℂ} (hz : 3 ≤ ‖z‖) :
    kinkCoreRaw σ z = (z, 0) := by
  apply kinkCoreRaw_eq_plane
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith

lemma contDiff_kinkCoreRaw (σ : Bool) : ContDiff ℝ ∞ (kinkCoreRaw σ) := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) :=
    (hre.pow 2).add (him.pow 2)
  have hg : ContDiff ℝ ∞ (fun z : ℂ => kinkG (z.re ^ 2 + z.im ^ 2)) :=
    contDiffOn_kinkG.comp_contDiff hr2 fun z => by
      change -1 < z.re ^ 2 + z.im ^ 2
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hh : ContDiff ℝ ∞ (fun z : ℂ => kinkH (z.re ^ 2 + z.im ^ 2)) :=
    contDiff_const.sub (contDiff_const.mul hg)
  have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
    Complex.equivRealProdCLM.symm.contDiff
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => toComplex z.re (z.im * kinkH (z.re ^ 2 + z.im ^ 2))) :=
    htc.comp (hre.prodMk (him.mul hh))
  have h2 : ContDiff ℝ ∞ (fun z : ℂ =>
      toComplex (kinkG (z.re ^ 2 + z.im ^ 2))
        ((if σ then (1 : ℝ) else -1) * z.re * z.im * kinkG (z.re ^ 2 + z.im ^ 2))) :=
    htc.comp (hg.prodMk ((((contDiff_const.mul hre).mul him).mul hg)))
  exact h1.prodMk h2

lemma kinkCoreRaw_norm_fst_le (σ : Bool) (z : ℂ) : ‖(kinkCoreRaw σ z).1‖ ≤ ‖z‖ := by
  have hns : Complex.normSq (kinkCoreRaw σ z).1 ≤ Complex.normSq z := by
    simp only [kinkCoreRaw, Complex.normSq_apply, toComplex_re, toComplex_im]
    have habs : |kinkH (z.re ^ 2 + z.im ^ 2)| ≤ 1 :=
      kinkH_abs_le_one (by positivity)
    have hsq : kinkH (z.re ^ 2 + z.im ^ 2) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp habs]
    nlinarith [sq_nonneg z.im]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (kinkCoreRaw σ z).1, norm_nonneg z]

lemma kinkCoreRaw_norm_snd_lt_two (σ : Bool) (z : ℂ) : ‖(kinkCoreRaw σ z).2‖ < 2 := by
  have hns : Complex.normSq (kinkCoreRaw σ z).2 < 4 := by
    simp only [kinkCoreRaw, Complex.normSq_apply, toComplex_re, toComplex_im]
    set r2 := z.re ^ 2 + z.im ^ 2
    have hr2 : 0 ≤ r2 := by positivity
    have hg0 : 0 ≤ kinkG r2 := kinkG_nonneg hr2
    have hg1 : kinkG r2 ≤ 1 := kinkG_le_one hr2
    have hs2 : (if σ then (1 : ℝ) else -1) ^ 2 = 1 := by cases σ <;> norm_num
    have hab : (z.re * z.im) ^ 2 ≤ r2 ^ 2 / 4 := by
      have : (z.re ^ 2 - z.im ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hinv : kinkG r2 ≤ 1 / (r2 + 1) := kinkG_le_inv hr2
    have hr2g : r2 * kinkG r2 ≤ 1 := by
      have : r2 * (1 / (r2 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]; linarith
      nlinarith
    have hterm : ((if σ then (1 : ℝ) else -1) * z.re * z.im * kinkG r2) ^ 2 ≤ 1 / 4 := by
      have hsq1 : ((if σ then (1 : ℝ) else -1) * z.re * z.im * kinkG r2) ^ 2 =
          (if σ then (1 : ℝ) else -1) ^ 2 * (z.re * z.im) ^ 2 * kinkG r2 ^ 2 := by ring
      rw [hsq1, hs2, one_mul]
      have hsq2 : (r2 * kinkG r2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr2 hg0]
      nlinarith [sq_nonneg (kinkG r2)]
    nlinarith
  rw [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg (kinkCoreRaw σ z).2]

lemma kinkCoreRaw_I_eq_neg_I (σ : Bool) :
    kinkCoreRaw σ Complex.I = kinkCoreRaw σ (-Complex.I) := by
  have hg1 : kinkG 1 = 1 / 2 := by rw [kinkG_eq_inv (by norm_num)]; norm_num
  apply Prod.ext <;> apply Complex.ext <;> simp [kinkCoreRaw, kinkH, hg1]

/-- The ONLY double point of `kinkCoreRaw σ` on all of `ℂ` is `{I, -I}`. -/
lemma kinkCoreRaw_eq_iff (σ : Bool) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    kinkCoreRaw σ z₁ = kinkCoreRaw σ z₂ ↔
      (z₁ = Complex.I ∧ z₂ = -Complex.I) ∨ (z₁ = -Complex.I ∧ z₂ = Complex.I) := by
  constructor
  · intro heq
    have hre : z₁.re = z₂.re := by
      have := congrArg (fun p : complexTwoSpace => p.1.re) heq
      simpa [kinkCoreRaw] using this
    have him_eq : z₁.im * kinkH (z₁.re ^ 2 + z₁.im ^ 2) =
        z₂.im * kinkH (z₂.re ^ 2 + z₂.im ^ 2) := by
      have := congrArg (fun p : complexTwoSpace => p.1.im) heq
      simpa [kinkCoreRaw] using this
    have hg_eq : kinkG (z₁.re ^ 2 + z₁.im ^ 2) = kinkG (z₂.re ^ 2 + z₂.im ^ 2) := by
      have := congrArg (fun p : complexTwoSpace => p.2.re) heq
      simpa [kinkCoreRaw] using this
    have h4_eq : (if σ then (1 : ℝ) else -1) * z₁.re * z₁.im * kinkG (z₁.re ^ 2 + z₁.im ^ 2) =
        (if σ then (1 : ℝ) else -1) * z₂.re * z₂.im * kinkG (z₂.re ^ 2 + z₂.im ^ 2) := by
      have := congrArg (fun p : complexTwoSpace => p.2.im) heq
      simpa [kinkCoreRaw] using this
    have hh_eq : kinkH (z₁.re ^ 2 + z₁.im ^ 2) = kinkH (z₂.re ^ 2 + z₂.im ^ 2) := by
      unfold kinkH; rw [hg_eq]
    have hb_ne : z₁.im ≠ z₂.im := fun h => hne (Complex.ext hre h)
    set r₁ := z₁.re ^ 2 + z₁.im ^ 2
    set r₂ := z₂.re ^ 2 + z₂.im ^ 2
    have hr₁_lt : r₁ < 4 := by
      by_contra hge
      push Not at hge
      have hpos : (3 / 5 : ℝ) ≤ kinkH r₁ := kinkH_ge_three_fifths hge
      rw [← hh_eq] at him_eq
      exact hb_ne (mul_right_cancel₀ (by linarith) him_eq)
    have hr₂_lt : r₂ < 4 := by
      by_contra hge
      push Not at hge
      have h1 : 1 / 5 < kinkG r₁ := by
        rw [kinkG_eq_inv hr₁_lt.le]
        exact one_div_lt_one_div_of_lt (by linarith [show 0 ≤ r₁ by positivity]) (by linarith)
      have h2 : kinkG r₂ ≤ 1 / 5 :=
        (kinkG_le_inv (by positivity)).trans
          (one_div_le_one_div_of_le (by norm_num) (by linarith))
      linarith
    rw [kinkG_eq_inv hr₁_lt.le, kinkG_eq_inv hr₂_lt.le] at hg_eq
    have hr_eq : r₁ = r₂ := by
      have hpos1 : (0 : ℝ) < r₁ + 1 := by positivity
      have hpos2 : (0 : ℝ) < r₂ + 1 := by positivity
      have hinv := congrArg Inv.inv (by simpa using hg_eq : (r₁ + 1)⁻¹ = (r₂ + 1)⁻¹)
      simp only [inv_inv] at hinv; linarith
    have hb_sq : z₁.im ^ 2 = z₂.im ^ 2 := by
      dsimp only [r₁, r₂] at hr_eq; rw [hre] at hr_eq; linarith
    have hb_neg : z₂.im = -z₁.im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with h | h
      · exact (hb_ne h).elim
      · linarith
    have hb1_ne : z₁.im ≠ 0 := fun h => hb_ne (by rw [hb_neg, h, neg_zero])
    have hh_zero : kinkH r₁ = 0 := by
      rw [← hh_eq, hb_neg] at him_eq
      have h2 : (2 * z₁.im) * kinkH r₁ = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hb1_ne)
    have hr1_one : r₁ = 1 := by
      have h1 : 1 - 2 * (1 / (r₁ + 1)) = 0 := by
        simpa [kinkH, kinkG_eq_inv hr₁_lt.le] using hh_zero
      have hpos : r₁ + 1 ≠ 0 := by positivity
      field_simp [hpos] at h1
      linarith
    have ha_zero : z₁.re = 0 := by
      rw [← hre, hb_neg, ← hr_eq, kinkG_eq_inv hr₁_lt.le, hr1_one] at h4_eq
      have hs_ne : (if σ then (1 : ℝ) else -1) ≠ 0 := by cases σ <;> norm_num
      have hprod : (if σ then (1 : ℝ) else -1) * z₁.re * z₁.im = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h | h
      · rcases mul_eq_zero.mp h with hs0 | ha0
        · exact (hs_ne hs0).elim
        · exact ha0
      · exact (hb1_ne h).elim
    have hb1_sq : z₁.im ^ 2 = 1 := by
      dsimp only [r₁] at hr1_one; rw [ha_zero] at hr1_one; linarith
    rcases sq_eq_one_iff.mp hb1_sq with h1 | h1
    · left
      exact ⟨by apply Complex.ext <;> simp [ha_zero, h1],
             by apply Complex.ext <;> simp [← hre, ha_zero, hb_neg, h1]⟩
    · right
      exact ⟨by apply Complex.ext <;> simp [ha_zero, h1],
             by apply Complex.ext <;> simp [← hre, ha_zero, hb_neg, h1]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact kinkCoreRaw_I_eq_neg_I σ
    · exact (kinkCoreRaw_I_eq_neg_I σ).symm

/-! ## Section 3 — Explicit global `C^∞` normal framing `kinkFramedRaw` -/

/-- The `ℝ³`-valued vertical tangent vector `T₂'(a, b)` of `kinkCoreRaw true` in coordinates
`(Im z', Re w', Im w')`. Its first `ℝ⁴` component `Re z'` is identically `0`, while `T₁` has
first component `1`. -/
def kinkT2 (z : ℂ) : ℝ × ℝ × ℝ :=
  let a := z.re
  let b := z.im
  let r2 := a ^ 2 + b ^ 2
  let g := kinkG r2
  let g' := deriv kinkG r2
  (1 - 2 * g - 4 * b ^ 2 * g', 2 * b * g', a * (g + 2 * b ^ 2 * g'))

lemma contDiff_kinkT2 : ContDiff ℝ ∞ kinkT2 := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hg : ContDiff ℝ ∞ (fun z : ℂ => kinkG (z.re ^ 2 + z.im ^ 2)) :=
    contDiffOn_kinkG.comp_contDiff hr2 fun z => by
      change -1 < z.re ^ 2 + z.im ^ 2; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hdchi : ContDiff ℝ ∞ (deriv kinkChi) :=
    contDiffOn_univ.mp (contDiff_kinkChi.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hdg_on : ContDiffOn ℝ ∞ (deriv kinkG) {t : ℝ | -1 < t} := by
    have heq : EqOn (deriv kinkG) (fun t => (deriv kinkChi t * (t + 1) - kinkChi t) / (t + 1) ^ 2)
        {t : ℝ | -1 < t} := fun t ht => deriv_kinkG_eq ht
    refine ContDiffOn.congr ?_ heq
    exact ((hdchi.contDiffOn.mul (contDiff_id.add contDiff_const).contDiffOn).sub
      contDiff_kinkChi.contDiffOn).div ((contDiff_id.add contDiff_const).pow 2).contDiffOn
      fun t ht => pow_ne_zero 2 (by linarith [show -1 < t from ht])
  have hdg : ContDiff ℝ ∞ (fun z : ℂ => deriv kinkG (z.re ^ 2 + z.im ^ 2)) :=
    hdg_on.comp_contDiff hr2 fun z => by
      change -1 < z.re ^ 2 + z.im ^ 2; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  unfold kinkT2
  exact ((contDiff_const.sub (contDiff_const.mul hg)).sub
      ((contDiff_const.mul (him.pow 2)).mul hdg)).prodMk
    (((contDiff_const.mul him).mul hdg).prodMk
      (hre.mul (hg.add ((contDiff_const.mul (him.pow 2)).mul hdg))))

lemma kinkT2_eq_unit_outer {z : ℂ} (hz : 9 < z.re ^ 2 + z.im ^ 2) :
    kinkT2 z = (1, 0, 0) := by
  simp [kinkT2, kinkG_eq_zero hz.le, deriv_kinkG_eq_zero hz]

lemma kinkT2_normSq_pos (z : ℂ) :
    0 < (kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : (kinkT2 z).1 = 0 := by nlinarith [sq_nonneg (kinkT2 z).1, sq_nonneg (kinkT2 z).2.1, sq_nonneg (kinkT2 z).2.2]
  have h2 : (kinkT2 z).2.1 = 0 := by nlinarith [sq_nonneg (kinkT2 z).1, sq_nonneg (kinkT2 z).2.1, sq_nonneg (kinkT2 z).2.2]
  have h3 : (kinkT2 z).2.2 = 0 := by nlinarith [sq_nonneg (kinkT2 z).1, sq_nonneg (kinkT2 z).2.1, sq_nonneg (kinkT2 z).2.2]
  dsimp only [kinkT2] at h1 h2 h3
  set r2 := z.re ^ 2 + z.im ^ 2
  by_cases h4 : 4 ≤ r2
  · have hh : (3 / 5 : ℝ) ≤ kinkH r2 := kinkH_ge_three_fifths h4
    have hg' : deriv kinkG r2 ≤ 0 := deriv_kinkG_nonpos (by positivity)
    unfold kinkH at hh
    nlinarith [sq_nonneg z.im]
  · push Not at h4
    have hg' : deriv kinkG r2 < 0 := deriv_kinkG_neg (by positivity) (by linarith)
    have hb : z.im = 0 := by
      rcases mul_eq_zero.mp h2 with h2a | h2b
      · linarith
      · exact (hg'.ne h2b).elim
    rw [hb] at h1 h3
    have hg : 0 < kinkG r2 := kinkG_pos (by positivity) (by linarith)
    have ha : z.re = 0 := by
      have : z.re * kinkG r2 = 0 := by simpa using h3
      exact (mul_eq_zero.mp this).resolve_right hg.ne'
    have hr0 : r2 = 0 := by simp [r2, ha, hb]
    rw [hr0, kinkG_eq_inv (by norm_num : (0 : ℝ) ≤ 4)] at h1
    norm_num at h1

/-- Unit 3-vector `v(z) = kinkT2 z / ‖kinkT2 z‖ ∈ S²`. -/
def kinkUnitV (z : ℂ) : ℝ × ℝ × ℝ :=
  let t := kinkT2 z
  let n := Real.sqrt (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)
  (t.1 / n, t.2.1 / n, t.2.2 / n)

lemma contDiff_kinkUnitV : ContDiff ℝ ∞ kinkUnitV := by
  have ht := contDiff_kinkT2
  have h1 : ContDiff ℝ ∞ (fun z => (kinkT2 z).1) := contDiff_fst.comp ht
  have h2 : ContDiff ℝ ∞ (fun z => (kinkT2 z).2.1) := (contDiff_fst.comp contDiff_snd).comp ht
  have h3 : ContDiff ℝ ∞ (fun z => (kinkT2 z).2.2) := (contDiff_snd.comp contDiff_snd).comp ht
  have hns : ContDiff ℝ ∞ (fun z => (kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) :=
    ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
  have hsqrt : ContDiff ℝ ∞ (fun z => Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2)) :=
    hns.sqrt fun z => (kinkT2_normSq_pos z).ne'
  have hne : ∀ z, Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) ≠ 0 :=
    fun z => (Real.sqrt_pos.mpr (kinkT2_normSq_pos z)).ne'
  exact (h1.div hsqrt hne).prodMk ((h2.div hsqrt hne).prodMk (h3.div hsqrt hne))

lemma kinkUnitV_normSq (z : ℂ) :
    (kinkUnitV z).1 ^ 2 + (kinkUnitV z).2.1 ^ 2 + (kinkUnitV z).2.2 ^ 2 = 1 := by
  dsimp only [kinkUnitV]
  have hpos := kinkT2_normSq_pos z
  have hsq : Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) ^ 2 =
      (kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2 :=
    Real.sq_sqrt hpos.le
  have hne : Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  linarith

lemma kinkUnitV_eq_outer {z : ℂ} (hz : 9 < z.re ^ 2 + z.im ^ 2) :
    kinkUnitV z = (1, 0, 0) := by
  simp [kinkUnitV, kinkT2_eq_unit_outer hz]

lemma kinkUnitV_one_add_pos {z : ℂ} (hz : z ≠ 0) : 0 < 1 + (kinkUnitV z).1 := by
  have hns := kinkUnitV_normSq z
  have hge : -1 ≤ (kinkUnitV z).1 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  by_contra hle
  push Not at hle
  have hx : (kinkUnitV z).1 = -1 := by linarith
  have hy : (kinkUnitV z).2.1 = 0 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  have hz' : (kinkUnitV z).2.2 = 0 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  have hn : 0 < Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) :=
    Real.sqrt_pos.mpr (kinkT2_normSq_pos z)
  have ht1 : (kinkT2 z).1 < 0 := by
    have : (kinkT2 z).1 / Real.sqrt _ = -1 := hx
    have := (div_eq_iff hn.ne').mp this
    linarith
  have ht2 : (kinkT2 z).2.1 = 0 := (div_eq_zero_iff.mp hy).resolve_right hn.ne'
  have ht3 : (kinkT2 z).2.2 = 0 := (div_eq_zero_iff.mp hz').resolve_right hn.ne'
  dsimp only [kinkT2] at ht1 ht2 ht3
  set r2 := z.re ^ 2 + z.im ^ 2
  have hr4 : r2 < 4 := by
    by_contra h4; push Not at h4
    have hh := kinkH_ge_three_fifths h4
    have hg' := deriv_kinkG_nonpos (by positivity : 0 ≤ r2)
    unfold kinkH at hh; nlinarith [sq_nonneg z.im]
  have hg' : deriv kinkG r2 < 0 := deriv_kinkG_neg (by positivity) (by linarith)
  have hb : z.im = 0 := by
    rcases mul_eq_zero.mp ht2 with h | h
    · linarith
    · exact (hg'.ne h).elim
  rw [hb] at ht3
  have hg : 0 < kinkG r2 := kinkG_pos (by positivity) (by linarith)
  have ha : z.re = 0 := (mul_eq_zero.mp (by simpa using ht3)).resolve_right hg.ne'
  exact hz (Complex.ext ha hb)

lemma kinkUnitV_one_sub_pos {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 < 9) : 0 < 1 - (kinkUnitV z).1 := by
  have hns := kinkUnitV_normSq z
  have hle1 : (kinkUnitV z).1 ≤ 1 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  by_contra hle
  push Not at hle
  have hx : (kinkUnitV z).1 = 1 := by linarith
  have hy : (kinkUnitV z).2.1 = 0 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  have hz' : (kinkUnitV z).2.2 = 0 := by nlinarith [sq_nonneg (kinkUnitV z).2.1, sq_nonneg (kinkUnitV z).2.2]
  have hn : 0 < Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2) :=
    Real.sqrt_pos.mpr (kinkT2_normSq_pos z)
  have ht1 : 0 < (kinkT2 z).1 := by
    have := (div_eq_iff hn.ne').mp (show (kinkT2 z).1 / Real.sqrt _ = 1 from hx)
    linarith
  have ht2 : (kinkT2 z).2.1 = 0 := (div_eq_zero_iff.mp hy).resolve_right hn.ne'
  have ht3 : (kinkT2 z).2.2 = 0 := (div_eq_zero_iff.mp hz').resolve_right hn.ne'
  dsimp only [kinkT2] at ht1 ht2 ht3
  set r2 := z.re ^ 2 + z.im ^ 2
  have hg' : deriv kinkG r2 < 0 := deriv_kinkG_neg (by positivity) hz
  have hb : z.im = 0 := by
    rcases mul_eq_zero.mp ht2 with h | h
    · linarith
    · exact (hg'.ne h).elim
  rw [hb] at ht1 ht3
  have hg : 0 < kinkG r2 := kinkG_pos (by positivity) hz
  have ha : z.re = 0 := (mul_eq_zero.mp (by simpa using ht3)).resolve_right hg.ne'
  have hr0 : r2 = 0 := by simp [r2, ha, hb]
  rw [hr0, kinkG_eq_inv (by norm_num : (0 : ℝ) ≤ 4)] at ht1
  norm_num at ht1

/-- Stereographic orthonormal frame `(u₁, u₂)` of `v⊥` on `S² \ {(-1, 0, 0)}`, equalling
`((0,1,0), (0,0,1))` at `(1, 0, 0)`. -/
def stereoFrameU1 (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v.2.1, 1 - v.2.1 ^ 2 / (1 + v.1), -(v.2.1 * v.2.2) / (1 + v.1))

def stereoFrameU2 (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v.2.2, -(v.2.1 * v.2.2) / (1 + v.1), 1 - v.2.2 ^ 2 / (1 + v.1))

/-- Opposite stereographic orthonormal frame `(-M₁, -M₂)` of `v⊥` on `S² \ {(+1, 0, 0)}`. -/
def stereoFrameNegM1 (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.2.1, 1 - v.2.1 ^ 2 / (1 - v.1), -(v.2.1 * v.2.2) / (1 - v.1))

def stereoFrameNegM2 (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v.2.2, v.2.1 * v.2.2 / (1 - v.1), -(1 - v.2.2 ^ 2 / (1 - v.1)))

/-- 3×3 determinant of three 3-vectors `a, b, c`. -/
def det3 (a b c : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

lemma det3_stereoFrameU {v : ℝ × ℝ × ℝ}
    (hv : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (h1 : 0 < 1 + v.1) :
    det3 v (stereoFrameU1 v) (stereoFrameU2 v) = 1 := by
  unfold det3 stereoFrameU1 stereoFrameU2
  have hne : 1 + v.1 ≠ 0 := h1.ne'
  field_simp [hne]
  nlinarith

lemma det3_stereoFrameNegM {v : ℝ × ℝ × ℝ}
    (hv : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (h1 : 0 < 1 - v.1) :
    det3 v (stereoFrameNegM1 v) (stereoFrameNegM2 v) = 1 := by
  unfold det3 stereoFrameNegM1 stereoFrameNegM2
  have hne : 1 - v.1 ≠ 0 := h1.ne'
  field_simp [hne]
  nlinarith

/-- Rotate a pair of 3-vectors `(a, b)` by angle represented by unit complex number `ζ = (c, s)`. -/
def rotPair1 (ζ : ℂ) (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ζ.re * a.1 + ζ.im * b.1, ζ.re * a.2.1 + ζ.im * b.2.1, ζ.re * a.2.2 + ζ.im * b.2.2)

def rotPair2 (ζ : ℂ) (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-ζ.im * a.1 + ζ.re * b.1, -ζ.im * a.2.1 + ζ.re * b.2.1, -ζ.im * a.2.2 + ζ.re * b.2.2)

lemma det3_rotPair (ζ : ℂ) (v a b : ℝ × ℝ × ℝ) :
    det3 v (rotPair1 ζ a b) (rotPair2 ζ a b) = (ζ.re ^ 2 + ζ.im ^ 2) * det3 v a b := by
  unfold det3 rotPair1 rotPair2; ring

/-- Algebraic identity: on `S² \ {(±1,0,0)}`, `(-M₁, -M₂)` equals `(u₁, u₂)` rotated by
`-(y + iz)² / (y² + z²)`. -/
lemma stereoFrameNegM_eq_rotPair {v : ℝ × ℝ × ℝ}
    (hv : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (hp : 0 < 1 + v.1) (hm : 0 < 1 - v.1) :
    let q := v.2.1 ^ 2 + v.2.2 ^ 2
    let ζ : ℂ := toComplex ((v.2.2 ^ 2 - v.2.1 ^ 2) / q) (-(2 * v.2.1 * v.2.2) / q)
    stereoFrameNegM1 v = rotPair1 ζ (stereoFrameU1 v) (stereoFrameU2 v) ∧
    stereoFrameNegM2 v = rotPair2 ζ (stereoFrameU1 v) (stereoFrameU2 v) := by
  intro q ζ
  have hq : q = (1 - v.1) * (1 + v.1) := by dsimp [q]; nlinarith
  have hq_ne : q ≠ 0 := by rw [hq]; exact mul_ne_zero hm.ne' hp.ne'
  have hp_ne : 1 + v.1 ≠ 0 := hp.ne'
  have hm_ne : 1 - v.1 ≠ 0 := hm.ne'
  constructor
  · apply Prod.ext
    · simp only [stereoFrameNegM1, rotPair1, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
      field_simp [hq_ne]; dsimp [q]; ring
    · apply Prod.ext
      · simp only [stereoFrameNegM1, rotPair1, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
        field_simp [hq_ne, hp_ne, hm_ne]; dsimp [q]
        linear_combination -2 * v.2.1 ^ 2 * hv
      · simp only [stereoFrameNegM1, rotPair1, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
        field_simp [hq_ne, hp_ne, hm_ne]; dsimp [q]
        linear_combination -2 * v.2.1 * v.2.2 * hv
  · apply Prod.ext
    · simp only [stereoFrameNegM2, rotPair2, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
      field_simp [hq_ne]; dsimp [q]; ring
    · apply Prod.ext
      · simp only [stereoFrameNegM2, rotPair2, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
        field_simp [hq_ne, hp_ne, hm_ne]; dsimp [q]
        linear_combination 2 * v.2.1 * v.2.2 * hv
      · simp only [stereoFrameNegM2, rotPair2, stereoFrameU1, stereoFrameU2, ζ, toComplex_re, toComplex_im]
        field_simp [hq_ne, hp_ne, hm_ne]; dsimp [q]
        linear_combination 2 * v.2.2 ^ 2 * hv

/-- On the annulus `1/4 ≤ ‖z‖² ≤ 3/4`, the complex vector `Y + i Z` has strictly positive inner
product with `i * z`, giving a smooth angle mismatch `δ(z) ∈ (-π/2, π/2)`. -/
def kinkAngleDot (z : ℂ) : ℝ :=
  -(kinkT2 z).2.1 * z.im + (kinkT2 z).2.2 * z.re

def kinkAngleCross (z : ℂ) : ℝ :=
  -(kinkT2 z).2.1 * z.re - (kinkT2 z).2.2 * z.im

lemma kinkAngleDot_pos {z : ℂ} (h1 : (1 / 4 : ℝ) ≤ z.re ^ 2 + z.im ^ 2)
    (h2 : z.re ^ 2 + z.im ^ 2 ≤ 3 / 4) : 0 < kinkAngleDot z := by
  dsimp only [kinkAngleDot, kinkT2]
  set r2 := z.re ^ 2 + z.im ^ 2
  have hg : kinkG r2 = 1 / (r2 + 1) := kinkG_eq_inv (by linarith)
  have hg' : deriv kinkG r2 = -1 / (r2 + 1) ^ 2 :=
    deriv_kinkG_eq_neg_inv_sq (by linarith) (by linarith)
  rw [hg, hg']
  have hden : 0 < (r2 + 1) ^ 2 := by positivity
  have hnum : -(2 * z.im * (-1 / (r2 + 1) ^ 2)) * z.im +
      z.re * (1 / (r2 + 1) + 2 * z.im ^ 2 * (-1 / (r2 + 1) ^ 2)) * z.re =
      (2 * z.im ^ 2 + z.re ^ 2 * (z.re ^ 2 + 1 - z.im ^ 2)) / (r2 + 1) ^ 2 := by
    field_simp [hden.ne']
    dsimp only [r2]; ring
  rw [hnum]
  refine div_pos ?_ hden
  have hpos : (1 / 4 : ℝ) ≤ z.re ^ 2 + 1 - z.im ^ 2 := by nlinarith [sq_nonneg z.re]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Smooth angle mismatch `δ(z) = arctan (kinkAngleCross z / kinkAngleDot z)`. -/
def kinkAngleDelta (z : ℂ) : ℝ :=
  Real.arctan (kinkAngleCross z / kinkAngleDot z)

/-- Smooth cutoff `β(r²)` equal to `1` on `r² ≤ 1/4` and `0` on `r² ≥ 3/4`. -/
def kinkBlendBeta (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * (t - 1 / 4))

lemma contDiff_kinkBlendBeta : ContDiff ℝ ∞ kinkBlendBeta := by
  unfold kinkBlendBeta
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma kinkBlendBeta_eq_one {t : ℝ} (ht : t ≤ 1 / 4) : kinkBlendBeta t = 1 := by
  unfold kinkBlendBeta
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma kinkBlendBeta_eq_zero {t : ℝ} (ht : 3 / 4 ≤ t) : kinkBlendBeta t = 0 := by
  unfold kinkBlendBeta
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Unit complex rotation factor `ζ(z)` on `z ≠ 0`: equals `(z / ‖z‖)²` for `‖z‖² ≥ 3/4` and
equals `-(y + iz)² / (y² + z²)` for `1/4 ≤ ‖z‖² ≤ 1/4` (actually for all `0 < ‖z‖² ≤ 1/4`
where `kinkAngleDot z > 0`). -/
def kinkRotFactor (z : ℂ) : ℂ :=
  let r2 := z.re ^ 2 + z.im ^ 2
  let zsq : ℂ := toComplex ((z.re ^ 2 - z.im ^ 2) / r2) (2 * z.re * z.im / r2)
  let ang : ℝ := 2 * kinkBlendBeta r2 * kinkAngleDelta z
  zsq * toComplex (Real.cos ang) (Real.sin ang)

lemma kinkRotFactor_normSq {z : ℂ} (hz : z ≠ 0) :
    (kinkRotFactor z).re ^ 2 + (kinkRotFactor z).im ^ 2 = 1 := by
  have hr2 : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.mpr hz
    rw [Complex.normSq_apply] at this; linarith
  dsimp only [kinkRotFactor]
  simp only [Complex.mul_re, Complex.mul_im, toComplex_re, toComplex_im]
  have hcs := Real.cos_sq_add_sin_sq (2 * kinkBlendBeta (z.re ^ 2 + z.im ^ 2) * kinkAngleDelta z)
  have h1 : ((z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + z.im ^ 2)) ^ 2 +
      (2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2)) ^ 2 = 1 := by
    field_simp [hr2.ne']; ring
  nlinarith

lemma kinkRotFactor_eq_zsq {z : ℂ} (hz : 3 / 4 ≤ z.re ^ 2 + z.im ^ 2) :
    kinkRotFactor z = toComplex ((z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + z.im ^ 2))
      (2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2)) := by
  dsimp only [kinkRotFactor]
  rw [kinkBlendBeta_eq_zero hz]
  simp only [mul_zero, zero_mul, Real.cos_zero, Real.sin_zero]
  apply Complex.ext <;> simp

lemma kinkRotFactor_eq_neg_y_iz_sq {z : ℂ} (h0 : 0 < z.re ^ 2 + z.im ^ 2)
    (h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4) :
    let v := kinkUnitV z
    let q := v.2.1 ^ 2 + v.2.2 ^ 2
    kinkRotFactor z = toComplex ((v.2.2 ^ 2 - v.2.1 ^ 2) / q) (-(2 * v.2.1 * v.2.2) / q) := by
  intro v q
  have hdot : 0 < kinkAngleDot z := by
    dsimp only [kinkAngleDot, kinkT2]
    set r2 := z.re ^ 2 + z.im ^ 2
    rw [kinkG_eq_inv (by linarith), deriv_kinkG_eq_neg_inv_sq (by linarith) (by linarith)]
    have hden : 0 < (r2 + 1) ^ 2 := by positivity
    have hnum : -(2 * z.im * (-1 / (r2 + 1) ^ 2)) * z.im +
        z.re * (1 / (r2 + 1) + 2 * z.im ^ 2 * (-1 / (r2 + 1) ^ 2)) * z.re =
        (2 * z.im ^ 2 + z.re ^ 2 * (z.re ^ 2 + 1 - z.im ^ 2)) / (r2 + 1) ^ 2 := by
      field_simp [hden.ne']; dsimp only [r2]; ring
    rw [hnum]
    refine div_pos ?_ hden
    have hpos : (3 / 4 : ℝ) ≤ z.re ^ 2 + 1 - z.im ^ 2 := by nlinarith [sq_nonneg z.re]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  -- Algebraic relation between `(kinkAngleDot, kinkAngleCross)`, `(Y, Z)`, and `(z.re, z.im)`:
  set r2 := z.re ^ 2 + z.im ^ 2
  set Y := (kinkT2 z).2.1
  set Z := (kinkT2 z).2.2
  set D := kinkAngleDot z
  set C := kinkAngleCross z
  have hDC_sq : D ^ 2 + C ^ 2 = (Y ^ 2 + Z ^ 2) * r2 := by
    dsimp only [D, C, kinkAngleDot, kinkAngleCross, Y, Z, r2]; ring
  have hYZ_pos : 0 < Y ^ 2 + Z ^ 2 := by
    have : 0 < D ^ 2 + C ^ 2 := by nlinarith [sq_nonneg C]
    nlinarith
  have hDC_pos : 0 < D ^ 2 + C ^ 2 := by nlinarith [sq_nonneg C]
  -- `cos(2 arctan(C/D)) = (D^2 - C^2)/(D^2 + C^2)` and `sin(2 arctan(C/D)) = 2 D C / (D^2 + C^2)`
  have hcos_a : Real.cos (kinkAngleDelta z) = D / Real.sqrt (D ^ 2 + C ^ 2) := by
    change Real.cos (Real.arctan (C / D)) = D / Real.sqrt (D ^ 2 + C ^ 2)
    rw [Real.cos_arctan]
    have hsq : 1 + (C / D) ^ 2 = (D ^ 2 + C ^ 2) / D ^ 2 := by field_simp [hdot.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hdot.le]
    field_simp [hdot.ne', (Real.sqrt_pos.mpr hDC_pos).ne']
  have hsin_a : Real.sin (kinkAngleDelta z) = C / Real.sqrt (D ^ 2 + C ^ 2) := by
    change Real.sin (Real.arctan (C / D)) = C / Real.sqrt (D ^ 2 + C ^ 2)
    rw [Real.sin_arctan]
    have hsq : 1 + (C / D) ^ 2 = (D ^ 2 + C ^ 2) / D ^ 2 := by field_simp [hdot.ne']
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hdot.le]
    field_simp [hdot.ne', (Real.sqrt_pos.mpr hDC_pos).ne']
  have hcos2 : Real.cos (2 * kinkAngleDelta z) = (D ^ 2 - C ^ 2) / (D ^ 2 + C ^ 2) := by
    rw [Real.cos_two_mul, hcos_a, div_pow, Real.sq_sqrt hDC_pos.le]
    field_simp [hDC_pos.ne']; ring
  have hsin2 : Real.sin (2 * kinkAngleDelta z) = (2 * D * C) / (D ^ 2 + C ^ 2) := by
    rw [Real.sin_two_mul, hcos_a, hsin_a]
    field_simp [(Real.sqrt_pos.mpr hDC_pos).ne']
    rw [Real.sq_sqrt hDC_pos.le]
  -- Express `v.2.1, v.2.2` in terms of `Y, Z` and `n = ‖kinkT2 z‖`
  set n := Real.sqrt ((kinkT2 z).1 ^ 2 + Y ^ 2 + Z ^ 2)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr (kinkT2_normSq_pos z)
  have hq_eq : q = (Y ^ 2 + Z ^ 2) / n ^ 2 := by
    dsimp only [q, v, kinkUnitV, Y, Z, n]; field_simp [hn_pos.ne']
  have hv1 : v.2.1 = Y / n := rfl
  have hv2 : v.2.2 = Z / n := rfl
  dsimp only [kinkRotFactor]
  rw [kinkBlendBeta_eq_one h1, mul_one, hcos2, hsin2]
  apply Complex.ext
  · simp only [Complex.mul_re, toComplex_re, toComplex_im, hv1, hv2, hq_eq]
    change ((z.re ^ 2 - z.im ^ 2) / r2) * ((D ^ 2 - C ^ 2) / (D ^ 2 + C ^ 2)) -
        (2 * z.re * z.im / r2) * (2 * D * C / (D ^ 2 + C ^ 2)) =
        ((Z / n) ^ 2 - (Y / n) ^ 2) / ((Y ^ 2 + Z ^ 2) / n ^ 2)
    field_simp [h0.ne', hDC_pos.ne', hYZ_pos.ne', hn_pos.ne']
    rw [hDC_sq]; dsimp only [D, C, kinkAngleDot, kinkAngleCross, Y, Z, r2]; ring
  · simp only [Complex.mul_im, toComplex_re, toComplex_im, hv1, hv2, hq_eq]
    change ((z.re ^ 2 - z.im ^ 2) / r2) * (2 * D * C / (D ^ 2 + C ^ 2)) +
        (2 * z.re * z.im / r2) * ((D ^ 2 - C ^ 2) / (D ^ 2 + C ^ 2)) =
        -(2 * (Y / n) * (Z / n)) / ((Y ^ 2 + Z ^ 2) / n ^ 2)
    field_simp [h0.ne', hDC_pos.ne', hYZ_pos.ne', hn_pos.ne']
    rw [hDC_sq]; dsimp only [D, C, kinkAngleDot, kinkAngleCross, Y, Z, r2]; ring

/-- Global `C^∞` orthonormal frame `(kinkFrame1, kinkFrame2)` of `(kinkUnitV z)⊥` on all of `ℂ`. -/
def kinkFrame1 (z : ℂ) : ℝ × ℝ × ℝ :=
  if z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 then
    stereoFrameNegM1 (kinkUnitV z)
  else
    rotPair1 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z))

def kinkFrame2 (z : ℂ) : ℝ × ℝ × ℝ :=
  if z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 then
    stereoFrameNegM2 (kinkUnitV z)
  else
    rotPair2 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z))

lemma kinkFrame_eq_rotPair_of_pos {z : ℂ} (h0 : 0 < z.re ^ 2 + z.im ^ 2) :
    kinkFrame1 z = rotPair1 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z)) ∧
    kinkFrame2 z = rotPair2 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z)) := by
  by_cases h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4
  · have hz_ne : z ≠ 0 := fun h => by simp [h] at h0
    have hp := kinkUnitV_one_add_pos hz_ne
    have hm := kinkUnitV_one_sub_pos (by linarith)
    have hrot := kinkRotFactor_eq_neg_y_iz_sq h0 h1
    have hst := stereoFrameNegM_eq_rotPair (kinkUnitV_normSq z) hp hm
    simp only [kinkFrame1, kinkFrame2, ite_eq_left h1, hrot]
    exact hst
  · simp only [kinkFrame1, kinkFrame2, ite_eq_right h1, and_self]

lemma det3_kinkFrame (z : ℂ) :
    det3 (kinkUnitV z) (kinkFrame1 z) (kinkFrame2 z) = 1 := by
  by_cases h0 : z.re ^ 2 + z.im ^ 2 = 0
  · have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 := by linarith
    simp only [kinkFrame1, kinkFrame2, ite_eq_left h1]
    exact det3_stereoFrameNegM (kinkUnitV_normSq z) (kinkUnitV_one_sub_pos (by linarith))
  · have hpos : 0 < z.re ^ 2 + z.im ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hz_ne : z ≠ 0 := fun h => h0 (by simp [h])
    obtain ⟨hf1, hf2⟩ := kinkFrame_eq_rotPair_of_pos hpos
    rw [hf1, hf2, det3_rotPair, kinkRotFactor_normSq hz_ne, one_mul]
    exact det3_stereoFrameU (kinkUnitV_normSq z) (kinkUnitV_one_add_pos hz_ne)

lemma contDiff_kinkFrame : ContDiff ℝ ∞ kinkFrame1 ∧ ContDiff ℝ ∞ kinkFrame2 := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hr2 : ContDiff ℝ ∞ (fun z : ℂ => z.re ^ 2 + z.im ^ 2) := (hre.pow 2).add (him.pow 2)
  have hv := contDiff_kinkUnitV
  have hv1 : ContDiff ℝ ∞ (fun z => (kinkUnitV z).1) := contDiff_fst.comp hv
  have hv2 : ContDiff ℝ ∞ (fun z => (kinkUnitV z).2.1) := (contDiff_fst.comp contDiff_snd).comp hv
  have hv3 : ContDiff ℝ ∞ (fun z => (kinkUnitV z).2.2) := (contDiff_snd.comp contDiff_snd).comp hv
  -- Smooth on `r² < 9` for `stereoFrameNegM`:
  have hM1 : ContDiffOn ℝ ∞ (fun z => stereoFrameNegM1 (kinkUnitV z)) {z : ℂ | z.re ^ 2 + z.im ^ 2 < 9} := by
    unfold stereoFrameNegM1
    have hden : ∀ z ∈ {z : ℂ | z.re ^ 2 + z.im ^ 2 < 9}, 1 - (kinkUnitV z).1 ≠ 0 :=
      fun z hz => (kinkUnitV_one_sub_pos hz).ne'
    exact hv2.contDiffOn.prodMk
      ((contDiffOn_const.sub ((hv2.pow 2).contDiffOn.div (contDiffOn_const.sub hv1.contDiffOn) hden)).prodMk
        (((hv2.mul hv3).neg.contDiffOn).div (contDiffOn_const.sub hv1.contDiffOn) hden))
  have hM2 : ContDiffOn ℝ ∞ (fun z => stereoFrameNegM2 (kinkUnitV z)) {z : ℂ | z.re ^ 2 + z.im ^ 2 < 9} := by
    unfold stereoFrameNegM2
    have hden : ∀ z ∈ {z : ℂ | z.re ^ 2 + z.im ^ 2 < 9}, 1 - (kinkUnitV z).1 ≠ 0 :=
      fun z hz => (kinkUnitV_one_sub_pos hz).ne'
    exact hv3.neg.contDiffOn.prodMk
      (((hv2.mul hv3).contDiffOn.div (contDiffOn_const.sub hv1.contDiffOn) hden).prodMk
        ((contDiffOn_const.sub ((hv3.pow 2).contDiffOn.div (contDiffOn_const.sub hv1.contDiffOn) hden)).neg))
  -- Smooth on `r² > 0` for `stereoFrameU` and `kinkRotFactor`:
  have hU1 : ContDiffOn ℝ ∞ (fun z => stereoFrameU1 (kinkUnitV z)) {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2} := by
    unfold stereoFrameU1
    have hden : ∀ z ∈ {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2}, 1 + (kinkUnitV z).1 ≠ 0 := fun z hz =>
      (kinkUnitV_one_add_pos (fun h => by simp [h] at hz)).ne'
    exact hv2.neg.contDiffOn.prodMk
      ((contDiffOn_const.sub ((hv2.pow 2).contDiffOn.div (contDiffOn_const.add hv1.contDiffOn) hden)).prodMk
        (((hv2.mul hv3).neg.contDiffOn).div (contDiffOn_const.add hv1.contDiffOn) hden))
  have hU2 : ContDiffOn ℝ ∞ (fun z => stereoFrameU2 (kinkUnitV z)) {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2} := by
    unfold stereoFrameU2
    have hden : ∀ z ∈ {z : ℂ | 0 < z.re ^ 2 + z.im ^ 2}, 1 + (kinkUnitV z).1 ≠ 0 := fun z hz =>
      (kinkUnitV_one_add_pos (fun h => by simp [h] at hz)).ne'
    exact hv3.neg.contDiffOn.prodMk
      ((((hv2.mul hv3).neg.contDiffOn).div (contDiffOn_const.add hv1.contDiffOn) hden).prodMk
        (contDiffOn_const.sub ((hv3.pow 2).contDiffOn.div (contDiffOn_const.add hv1.contDiffOn) hden)))
  -- Smoothness of `kinkRotFactor` on `1/8 < r²`:
  have hrot_cd : ContDiffOn ℝ ∞ kinkRotFactor {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2} := by
    rw [(isOpen_lt continuous_const hr2.continuous).contDiffOn_iff]
    intro z hz
    have hz' : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2 := hz
    have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
      Complex.equivRealProdCLM.symm.contDiff
    have hzsq : ContDiffAt ℝ ∞ (fun w : ℂ => toComplex ((w.re ^ 2 - w.im ^ 2) / (w.re ^ 2 + w.im ^ 2))
        (2 * w.re * w.im / (w.re ^ 2 + w.im ^ 2))) z := by
      have hne : z.re ^ 2 + z.im ^ 2 ≠ 0 := by linarith
      exact htc.contDiffAt.comp z
        ((((hre.pow 2).sub (him.pow 2)).contDiffAt.div hr2.contDiffAt hne).prodMk
          (((contDiff_const.mul hre).mul him).contDiffAt.div hr2.contDiffAt hne))
    by_cases h34 : 3 / 4 < z.re ^ 2 + z.im ^ 2
    · have hop : IsOpen {w : ℂ | (3 / 4 : ℝ) < w.re ^ 2 + w.im ^ 2} :=
        isOpen_lt continuous_const hr2.continuous
      refine hzsq.congr_of_eventuallyEq (Filter.eventually_of_mem (hop.mem_nhds h34) fun w hw => ?_)
      exact kinkRotFactor_eq_zsq (le_of_lt (show (3 / 4 : ℝ) < w.re ^ 2 + w.im ^ 2 from hw))
    · push Not at h34
      have hdot_pos : 0 < kinkAngleDot z := by
        by_cases h14 : z.re ^ 2 + z.im ^ 2 < 1 / 4
        · dsimp only [kinkAngleDot, kinkT2]
          set r2 := z.re ^ 2 + z.im ^ 2
          rw [kinkG_eq_inv (by linarith), deriv_kinkG_eq_neg_inv_sq (by linarith) (by linarith)]
          have hden : 0 < (r2 + 1) ^ 2 := by positivity
          have hnum : -(2 * z.im * (-1 / (r2 + 1) ^ 2)) * z.im +
              z.re * (1 / (r2 + 1) + 2 * z.im ^ 2 * (-1 / (r2 + 1) ^ 2)) * z.re =
              (2 * z.im ^ 2 + z.re ^ 2 * (z.re ^ 2 + 1 - z.im ^ 2)) / (r2 + 1) ^ 2 := by
            field_simp [hden.ne']; dsimp only [r2]; ring
          rw [hnum]
          refine div_pos ?_ hden
          have hpos : (1 / 4 : ℝ) ≤ z.re ^ 2 + 1 - z.im ^ 2 := by nlinarith [sq_nonneg z.re]
          nlinarith [sq_nonneg z.re, sq_nonneg z.im]
        · push Not at h14
          exact kinkAngleDot_pos h14 h34
      have hdot_cd : ContDiff ℝ ∞ kinkAngleDot := by
        unfold kinkAngleDot
        exact ((((contDiff_fst.comp contDiff_snd).comp contDiff_kinkT2).neg).mul him).add
          (((contDiff_snd.comp contDiff_snd).comp contDiff_kinkT2).mul hre)
      have hcr_cd : ContDiff ℝ ∞ kinkAngleCross := by
        unfold kinkAngleCross
        exact ((((contDiff_fst.comp contDiff_snd).comp contDiff_kinkT2).neg).mul hre).sub
          (((contDiff_snd.comp contDiff_snd).comp contDiff_kinkT2).mul him)
      have hdel : ContDiffAt ℝ ∞ kinkAngleDelta z :=
        Real.contDiff_arctan.contDiffAt.comp z (hcr_cd.contDiffAt.div hdot_cd.contDiffAt hdot_pos.ne')
      have hang : ContDiffAt ℝ ∞ (fun w : ℂ => 2 * kinkBlendBeta (w.re ^ 2 + w.im ^ 2) * kinkAngleDelta w) z :=
        (contDiff_const.mul (contDiff_kinkBlendBeta.comp hr2)).contDiffAt.mul hdel
      exact hzsq.mul (htc.contDiffAt.comp z
        ((Real.contDiff_cos.contDiffAt.comp z hang).prodMk (Real.contDiff_sin.contDiffAt.comp z hang)))
  -- Helper: `rotPair1` and `rotPair2` are smooth
  have hrot1_cd : ContDiffOn ℝ ∞ (fun z => rotPair1 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z)))
      {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2} := by
    have hU1' := hU1.mono (t := {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2})
      fun z (hz : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2) =>
      show (0 : ℝ) < z.re ^ 2 + z.im ^ 2 by linarith
    have hU2' := hU2.mono (t := {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2})
      fun z (hz : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2) =>
      show (0 : ℝ) < z.re ^ 2 + z.im ^ 2 by linarith
    have hzr : ContDiffOn ℝ ∞ (fun z => (kinkRotFactor z).re) _ := Complex.reCLM.contDiff.comp_contDiffOn hrot_cd
    have hzi : ContDiffOn ℝ ∞ (fun z => (kinkRotFactor z).im) _ := Complex.imCLM.contDiff.comp_contDiffOn hrot_cd
    unfold rotPair1
    exact ((hzr.mul (contDiff_fst.comp_contDiffOn hU1')).add (hzi.mul (contDiff_fst.comp_contDiffOn hU2'))).prodMk
      (((hzr.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hU1')).add
          (hzi.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hU2'))).prodMk
        ((hzr.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hU1')).add
          (hzi.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hU2'))))
  have hrot2_cd : ContDiffOn ℝ ∞ (fun z => rotPair2 (kinkRotFactor z) (stereoFrameU1 (kinkUnitV z)) (stereoFrameU2 (kinkUnitV z)))
      {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2} := by
    have hU1' := hU1.mono (t := {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2})
      fun z (hz : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2) =>
      show (0 : ℝ) < z.re ^ 2 + z.im ^ 2 by linarith
    have hU2' := hU2.mono (t := {z : ℂ | (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2})
      fun z (hz : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2) =>
      show (0 : ℝ) < z.re ^ 2 + z.im ^ 2 by linarith
    have hzr : ContDiffOn ℝ ∞ (fun z => (kinkRotFactor z).re) _ := Complex.reCLM.contDiff.comp_contDiffOn hrot_cd
    have hzi : ContDiffOn ℝ ∞ (fun z => (kinkRotFactor z).im) _ := Complex.imCLM.contDiff.comp_contDiffOn hrot_cd
    unfold rotPair2
    exact ((hzi.neg.mul (contDiff_fst.comp_contDiffOn hU1')).add (hzr.mul (contDiff_fst.comp_contDiffOn hU2'))).prodMk
      (((hzi.neg.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hU1')).add
          (hzr.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hU2'))).prodMk
        ((hzi.neg.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hU1')).add
          (hzr.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hU2'))))
  -- Combine on `{r² < 1/4}` and `{r² > 1/8}`:
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z.re ^ 2 + z.im ^ 2 < 1 / 4
    · have hop : IsOpen {w : ℂ | w.re ^ 2 + w.im ^ 2 < (1 / 4 : ℝ)} :=
        isOpen_lt hr2.continuous continuous_const
      refine (hM1.contDiffAt ((isOpen_lt hr2.continuous continuous_const).mem_nhds
          (show z.re ^ 2 + z.im ^ 2 < 9 by linarith))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds h) fun w hw => ?_)
      simp only [kinkFrame1, ite_eq_left (le_of_lt (show w.re ^ 2 + w.im ^ 2 < 1 / 4 from hw))]
    · push Not at h
      have hop : IsOpen {w : ℂ | (1 / 8 : ℝ) < w.re ^ 2 + w.im ^ 2} :=
        isOpen_lt continuous_const hr2.continuous
      have hz8 : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2 := by linarith
      refine (hrot1_cd.contDiffAt (hop.mem_nhds hz8)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds hz8) fun w hw => ?_)
      exact (kinkFrame_eq_rotPair_of_pos (by linarith [show (1 / 8 : ℝ) < w.re ^ 2 + w.im ^ 2 from hw])).1
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z.re ^ 2 + z.im ^ 2 < 1 / 4
    · have hop : IsOpen {w : ℂ | w.re ^ 2 + w.im ^ 2 < (1 / 4 : ℝ)} :=
        isOpen_lt hr2.continuous continuous_const
      refine (hM2.contDiffAt ((isOpen_lt hr2.continuous continuous_const).mem_nhds
          (show z.re ^ 2 + z.im ^ 2 < 9 by linarith))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds h) fun w hw => ?_)
      simp only [kinkFrame2, ite_eq_left (le_of_lt (show w.re ^ 2 + w.im ^ 2 < 1 / 4 from hw))]
    · push Not at h
      have hop : IsOpen {w : ℂ | (1 / 8 : ℝ) < w.re ^ 2 + w.im ^ 2} :=
        isOpen_lt continuous_const hr2.continuous
      have hz8 : (1 / 8 : ℝ) < z.re ^ 2 + z.im ^ 2 := by linarith
      refine (hrot2_cd.contDiffAt (hop.mem_nhds hz8)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds hz8) fun w hw => ?_)
      exact (kinkFrame_eq_rotPair_of_pos (by linarith [show (1 / 8 : ℝ) < w.re ^ 2 + w.im ^ 2 from hw])).2

/-- Embed a 3-vector `(a, b, c)` into `{0} × ℝ × ℂ ⊆ ℂ × ℂ` as `(toComplex 0 a, toComplex b c)`. -/
def vec3ToComplexTwo (v : ℝ × ℝ × ℝ) : complexTwoSpace :=
  (toComplex 0 v.1, toComplex v.2.1 v.2.2)

/-- Unscaled framed 1-kink immersion `ℂ × ℂ → ℂ × ℂ` for `σ = true`. -/
def kinkFramedRawPos (p : complexTwoSpace) : complexTwoSpace :=
  kinkCoreRaw true p.1 + p.2.re • vec3ToComplexTwo (kinkFrame1 p.1) +
    p.2.im • vec3ToComplexTwo (kinkFrame2 p.1)

/-- Unscaled framed 1-kink immersion `ℂ × ℂ → ℂ × ℂ` for `σ : Bool`. -/
def kinkFramedRaw (σ : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  if σ then kinkFramedRawPos p else flipNormalIm (kinkFramedRawPos (flipNormalIm p))

lemma kinkFramedRaw_zero (σ : Bool) (z : ℂ) : kinkFramedRaw σ (z, 0) = kinkCoreRaw σ z := by
  cases σ
  · simp [kinkFramedRaw, kinkFramedRawPos, flipNormalIm, kinkCoreRaw_false_eq]
  · simp [kinkFramedRaw, kinkFramedRawPos]

lemma contDiff_kinkFramedRaw (σ : Bool) : ContDiff ℝ ∞ (kinkFramedRaw σ) := by
  have hv3 : ContDiff ℝ ∞ vec3ToComplexTwo := by
    unfold vec3ToComplexTwo
    have htc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => toComplex p.1 p.2) :=
      Complex.equivRealProdCLM.symm.contDiff
    exact (htc.comp (contDiff_const.prodMk contDiff_fst)).prodMk
      (htc.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
  have hpos : ContDiff ℝ ∞ kinkFramedRawPos := by
    unfold kinkFramedRawPos
    exact ((contDiff_kinkCoreRaw true).comp contDiff_fst).add
      ((Complex.reCLM.contDiff.comp contDiff_snd).smul
        (hv3.comp (contDiff_kinkFrame.1.comp contDiff_fst))) |>.add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul
        (hv3.comp (contDiff_kinkFrame.2.comp contDiff_fst)))
  have hflip : ContDiff ℝ ∞ flipNormalIm :=
    contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
  cases σ
  · exact hflip.comp (hpos.comp hflip)
  · exact hpos

/-- For `‖z‖ > 3`, `kinkFramedRaw σ (z, w) = (z, (radialDirection z)^(±2) * w)`. -/
lemma kinkFramedRaw_outer {σ : Bool} {z w : ℂ} (hz : 9 < z.re ^ 2 + z.im ^ 2) :
    kinkFramedRaw σ (z, w) =
      (z, (if σ then (radialDirection z).val ^ 2 else (starRingEnd ℂ (radialDirection z).val) ^ 2) * w) := by
  have hr2 : 0 < z.re ^ 2 + z.im ^ 2 := by linarith
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hr2
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hrad_sq : (radialDirection z).val ^ 2 =
      toComplex ((z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + z.im ^ 2))
        (2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2)) := by
    have hval : (radialDirection z).val = ‖z‖⁻¹ • z := radialDirection_val hz_ne
    rw [hval, sq]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, toComplex_re]
      field_simp [hnorm_pos.ne', hr2.ne']; rw [← hnorm_sq]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, toComplex_im]
      field_simp [hnorm_pos.ne', hr2.ne']; rw [← hnorm_sq]; ring
  have hpos_outer : ∀ u : ℂ, kinkFramedRawPos (z, u) = (z, (radialDirection z).val ^ 2 * u) := by
    intro u
    obtain ⟨hf1, hf2⟩ := kinkFrame_eq_rotPair_of_pos hr2
    have hrot := kinkRotFactor_eq_zsq (by linarith : (3 / 4 : ℝ) ≤ z.re ^ 2 + z.im ^ 2)
    have hv := kinkUnitV_eq_outer hz
    have hcore := kinkCoreRaw_eq_plane (σ := true) hz.le
    unfold kinkFramedRawPos
    rw [hcore, hf1, hf2, hv, hrot, ← hrad_sq]
    simp only [stereoFrameU1, stereoFrameU2, rotPair1, rotPair2, vec3ToComplexTwo]
    apply Prod.ext
    · apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  cases σ
  · simp only [kinkFramedRaw, Bool.false_eq_true, ↓reduceIte, flipNormalIm]
    rw [hpos_outer]
    apply Prod.ext
    · rfl
    · simp [map_mul, map_pow]
  · simp only [kinkFramedRaw, ↓reduceIte]
    exact hpos_outer w

/-- Exact partial derivative `∂(kinkCoreRaw true)/∂b = vec3ToComplexTwo (kinkT2 z)`. -/
lemma hasFDerivAt_kinkCoreRaw_im (z : ℂ) :
    fderiv ℝ (kinkCoreRaw true) z Complex.I = vec3ToComplexTwo (kinkT2 z) := by
  have hcd := contDiff_kinkCoreRaw true
  have hdiff : HasFDerivAt (kinkCoreRaw true) (fderiv ℝ (kinkCoreRaw true) z) (z + (0 : ℝ) • Complex.I) := by
    simpa using (hcd.differentiable (by simp) z).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => z + s • Complex.I) Complex.I 0 :=
    ((hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I)).congr_deriv (by simp)
  have hcomp : HasDerivAt (fun s : ℝ => kinkCoreRaw true (z + s • Complex.I))
      (fderiv ℝ (kinkCoreRaw true) z Complex.I) 0 := by
    have h := hdiff.comp_hasDerivAt 0 hline
    exact h
  -- Compute derivative componentwise directly:
  have hb_d : HasDerivAt (fun s : ℝ => z.im + s) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) z.im).add (hasDerivAt_id 0)).congr_deriv (by ring)
  have hr2_d : HasDerivAt (fun s : ℝ => z.re ^ 2 + (z.im + s) ^ 2) (2 * z.im) 0 :=
    ((hasDerivAt_const (0 : ℝ) (z.re ^ 2)).add (hb_d.pow 2)).congr_deriv (by ring)
  have hg_d : HasDerivAt (fun s : ℝ => kinkG (z.re ^ 2 + (z.im + s) ^ 2))
      (deriv kinkG (z.re ^ 2 + z.im ^ 2) * (2 * z.im)) 0 := by
    have h0 : -1 < z.re ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hg0 : HasDerivAt kinkG (deriv kinkG (z.re ^ 2 + z.im ^ 2)) (z.re ^ 2 + (z.im + 0) ^ 2) := by
      rw [add_zero, deriv_kinkG_eq h0]; exact hasDerivAt_kinkG h0
    exact hg0.comp 0 hr2_d
  have hh_d : HasDerivAt (fun s : ℝ => kinkH (z.re ^ 2 + (z.im + s) ^ 2))
      (-2 * (deriv kinkG (z.re ^ 2 + z.im ^ 2) * (2 * z.im))) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hg_d.const_mul 2)).congr_deriv (by ring)
  have hc1_re : HasDerivAt (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).1.re) 0 0 := by
    have heq : (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).1.re) = fun _ => z.re := by
      funext s; simp [kinkCoreRaw]
    rw [heq]; exact hasDerivAt_const 0 z.re
  have hc1_im : HasDerivAt (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).1.im)
      (kinkT2 z).1 0 := by
    have heq : (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).1.im) =
        fun s => (z.im + s) * kinkH (z.re ^ 2 + (z.im + s) ^ 2) := by
      funext s; simp [kinkCoreRaw]
    rw [heq]
    have hmul := hb_d.mul hh_d
    refine hmul.congr_deriv ?_
    simp only [add_zero, one_mul, kinkT2, kinkH]; ring
  have hc2_re : HasDerivAt (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).2.re)
      (kinkT2 z).2.1 0 := by
    have heq : (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).2.re) =
        fun s => kinkG (z.re ^ 2 + (z.im + s) ^ 2) := by
      funext s; simp [kinkCoreRaw]
    rw [heq]
    exact hg_d.congr_deriv (by simp [kinkT2]; ring)
  have hc2_im : HasDerivAt (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).2.im)
      (kinkT2 z).2.2 0 := by
    have heq : (fun s : ℝ => (kinkCoreRaw true (z + s • Complex.I)).2.im) =
        fun s => z.re * ((z.im + s) * kinkG (z.re ^ 2 + (z.im + s) ^ 2)) := by
      funext s; simp [kinkCoreRaw]; ring
    rw [heq]
    have hmul := (hb_d.mul hg_d).const_mul z.re
    refine hmul.congr_deriv ?_
    simp only [add_zero, one_mul, kinkT2]; ring
  -- Compare each of the 4 real coordinates with `hcomp`:
  have e1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (ContinuousLinearMap.fst ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc1_re
  have e2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    (ContinuousLinearMap.fst ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc1_im
  have e3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (ContinuousLinearMap.snd ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc2_re
  have e4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    (ContinuousLinearMap.snd ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc2_im
  apply Prod.ext <;> apply Complex.ext
  · simpa [vec3ToComplexTwo] using e1
  · simpa [vec3ToComplexTwo] using e2
  · simpa [vec3ToComplexTwo] using e3
  · simpa [vec3ToComplexTwo] using e4

/-- First real coordinate of `∂(kinkCoreRaw true)/∂a` is `1`. -/
lemma fderiv_kinkCoreRaw_one_re (z : ℂ) :
    (fderiv ℝ (kinkCoreRaw true) z 1).1.re = 1 := by
  have hdiff : HasFDerivAt (kinkCoreRaw true) (fderiv ℝ (kinkCoreRaw true) z) (z + (0 : ℝ) • (1 : ℂ)) := by
    simpa using ((contDiff_kinkCoreRaw true).differentiable (by simp) z).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => z + s • (1 : ℂ)) (1 : ℂ) 0 :=
    ((hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ))).congr_deriv (by simp)
  have hcomp : HasDerivAt (fun s : ℝ => kinkCoreRaw true (z + s • (1 : ℂ)))
      (fderiv ℝ (kinkCoreRaw true) z 1) 0 := by
    have h := hdiff.comp_hasDerivAt 0 hline
    exact h
  have hc1 : HasDerivAt (fun s : ℝ => (kinkCoreRaw true (z + s • (1 : ℂ))).1.re) 1 0 := by
    have heq : (fun s : ℝ => (kinkCoreRaw true (z + s • (1 : ℂ))).1.re) = fun s => z.re + s := by
      funext s; simp [kinkCoreRaw]
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) z.re).add (hasDerivAt_id 0)).congr_deriv (by ring)
  have e := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (ContinuousLinearMap.fst ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc1
  simpa using e

/-- Bijective derivative of `kinkFramedRaw σ` at EVERY `(z, 0)`! -/
lemma kinkFramedRaw_fderiv_bijective (σ : Bool) (z : ℂ) :
    Function.Bijective (fderiv ℝ (kinkFramedRaw σ) (z, 0)) := by
  have hpos_bij : Function.Bijective (fderiv ℝ kinkFramedRawPos (z, 0)) := by
    suffices hinj : Function.Injective (fderiv ℝ kinkFramedRawPos (z, 0)) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hcd : ContDiff ℝ ∞ kinkFramedRawPos := contDiff_kinkFramedRaw true
    have hfd : HasFDerivAt kinkFramedRawPos (fderiv ℝ kinkFramedRawPos (z, 0)) (z, 0) :=
      (hcd.differentiable (by simp) (z, 0)).hasFDerivAt
    -- Evaluate `fderiv` on the four basis vectors `(1,0)`, `(I,0)`, `(0,1)`, `(0,I)`:
    have hzero_comp : kinkFramedRawPos ∘ (fun u : ℂ => (u, (0 : ℂ))) = kinkCoreRaw true := by
      funext u; simp [kinkFramedRawPos]
    have hcore_d : ∀ u : ℂ, fderiv ℝ kinkFramedRawPos (z, 0) (u, 0) = fderiv ℝ (kinkCoreRaw true) z u := by
      intro u
      have hinl : HasFDerivAt (fun x : ℂ => (x, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)
      have hc := hfd.comp z hinl
      rw [hzero_comp] at hc
      have heq := hc.fderiv
      exact congrArg (fun L : ℂ →L[ℝ] complexTwoSpace => L u) heq.symm
    have hnorm1 : fderiv ℝ kinkFramedRawPos (z, 0) (0, 1) = vec3ToComplexTwo (kinkFrame1 z) := by
      have hline : HasDerivAt (fun s : ℝ => (z, (0 : ℂ)) + s • ((0 : ℂ), (1 : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (z, (0 : ℂ))).add ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), (1 : ℂ)))).congr_deriv (by simp)
      have hfd' : HasFDerivAt kinkFramedRawPos (fderiv ℝ kinkFramedRawPos (z, 0))
          ((z, (0 : ℂ)) + (0 : ℝ) • ((0 : ℂ), (1 : ℂ))) := by simpa using hfd
      have hc := hfd'.comp_hasDerivAt 0 hline
      have heq : (fun s : ℝ => kinkFramedRawPos ((z, (0 : ℂ)) + s • ((0 : ℂ), (1 : ℂ)))) =
          fun s => kinkCoreRaw true z + s • vec3ToComplexTwo (kinkFrame1 z) := by
        funext s; simp [kinkFramedRawPos]
      change HasDerivAt (fun s : ℝ => kinkFramedRawPos ((z, (0 : ℂ)) + s • ((0 : ℂ), (1 : ℂ)))) _ 0 at hc
      rw [heq] at hc
      have hd : HasDerivAt (fun s : ℝ => kinkCoreRaw true z + s • vec3ToComplexTwo (kinkFrame1 z))
          (vec3ToComplexTwo (kinkFrame1 z)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (kinkCoreRaw true z)).add
          ((hasDerivAt_id 0).smul_const (vec3ToComplexTwo (kinkFrame1 z)))).congr_deriv (by simp)
      exact hc.unique hd
    have hnorm2 : fderiv ℝ kinkFramedRawPos (z, 0) (0, Complex.I) = vec3ToComplexTwo (kinkFrame2 z) := by
      have hline : HasDerivAt (fun s : ℝ => (z, (0 : ℂ)) + s • ((0 : ℂ), Complex.I)) ((0 : ℂ), Complex.I) 0 :=
        ((hasDerivAt_const (0 : ℝ) (z, (0 : ℂ))).add ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), Complex.I))).congr_deriv (by simp)
      have hfd' : HasFDerivAt kinkFramedRawPos (fderiv ℝ kinkFramedRawPos (z, 0))
          ((z, (0 : ℂ)) + (0 : ℝ) • ((0 : ℂ), Complex.I)) := by simpa using hfd
      have hc := hfd'.comp_hasDerivAt 0 hline
      have heq : (fun s : ℝ => kinkFramedRawPos ((z, (0 : ℂ)) + s • ((0 : ℂ), Complex.I))) =
          fun s => kinkCoreRaw true z + s • vec3ToComplexTwo (kinkFrame2 z) := by
        funext s; simp [kinkFramedRawPos]
      change HasDerivAt (fun s : ℝ => kinkFramedRawPos ((z, (0 : ℂ)) + s • ((0 : ℂ), Complex.I))) _ 0 at hc
      rw [heq] at hc
      have hd : HasDerivAt (fun s : ℝ => kinkCoreRaw true z + s • vec3ToComplexTwo (kinkFrame2 z))
          (vec3ToComplexTwo (kinkFrame2 z)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (kinkCoreRaw true z)).add
          ((hasDerivAt_id 0).smul_const (vec3ToComplexTwo (kinkFrame2 z)))).congr_deriv (by simp)
      exact hc.unique hd
    -- Prove injectivity of `L := fderiv ℝ kinkFramedRawPos (z, 0)` directly:
    intro p₁ p₂ hEq
    set L := fderiv ℝ kinkFramedRawPos (z, 0)
    have hker : L (p₁ - p₂) = 0 := by rw [map_sub, hEq, sub_self]
    suffices p₁ - p₂ = 0 from sub_eq_zero.mp this
    set v := p₁ - p₂
    have hv_decomp : v = v.1.re • ((1 : ℂ), (0 : ℂ)) + v.1.im • (Complex.I, (0 : ℂ)) +
        v.2.re • ((0 : ℂ), (1 : ℂ)) + v.2.im • ((0 : ℂ), Complex.I) := by
      apply Prod.ext <;> apply Complex.ext <;> simp
    have hLv : v.1.re • fderiv ℝ (kinkCoreRaw true) z 1 +
        v.1.im • vec3ToComplexTwo (kinkT2 z) +
        v.2.re • vec3ToComplexTwo (kinkFrame1 z) +
        v.2.im • vec3ToComplexTwo (kinkFrame2 z) = 0 := by
      have h1 := hker
      conv_lhs at h1 => rw [hv_decomp]
      simp only [map_add, map_smul, hcore_d, hasFDerivAt_kinkCoreRaw_im, hnorm1, hnorm2] at h1
      exact h1
    -- Component 1 (`re` of first coordinate): forces `v.1.re = 0`!
    have hv1re : v.1.re = 0 := by
      have h := congrArg (fun q : complexTwoSpace => q.1.re) hLv
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        vec3ToComplexTwo, toComplex_re, mul_zero, add_zero, Prod.fst_zero, Complex.zero_re,
        fderiv_kinkCoreRaw_one_re, mul_one] at h
      exact h
    rw [hv1re, zero_smul, zero_add] at hLv
    -- Remaining 3 coordinates: `v.1.im • kinkT2 z + v.2.re • kinkFrame1 z + v.2.im • kinkFrame2 z = 0`!
    have hc1 : v.1.im * (kinkT2 z).1 + v.2.re * (kinkFrame1 z).1 + v.2.im * (kinkFrame2 z).1 = 0 := by
      have h := congrArg (fun q : complexTwoSpace => q.1.im) hLv
      simpa [vec3ToComplexTwo] using h
    have hc2 : v.1.im * (kinkT2 z).2.1 + v.2.re * (kinkFrame1 z).2.1 + v.2.im * (kinkFrame2 z).2.1 = 0 := by
      have h := congrArg (fun q : complexTwoSpace => q.2.re) hLv
      simpa [vec3ToComplexTwo] using h
    have hc3 : v.1.im * (kinkT2 z).2.2 + v.2.re * (kinkFrame1 z).2.2 + v.2.im * (kinkFrame2 z).2.2 = 0 := by
      have h := congrArg (fun q : complexTwoSpace => q.2.im) hLv
      simpa [vec3ToComplexTwo] using h
    set n := Real.sqrt ((kinkT2 z).1 ^ 2 + (kinkT2 z).2.1 ^ 2 + (kinkT2 z).2.2 ^ 2)
    have hn_pos : 0 < n := Real.sqrt_pos.mpr (kinkT2_normSq_pos z)
    have hdet : det3 (kinkT2 z) (kinkFrame1 z) (kinkFrame2 z) = n := by
      have h1 : det3 (kinkUnitV z) (kinkFrame1 z) (kinkFrame2 z) = 1 := det3_kinkFrame z
      have h2 : det3 (kinkT2 z) (kinkFrame1 z) (kinkFrame2 z) =
          n * det3 (kinkUnitV z) (kinkFrame1 z) (kinkFrame2 z) := by
        dsimp only [det3, kinkUnitV, n] at hn_pos ⊢
        field_simp [hn_pos.ne']
      rw [h2, h1, mul_one]
    -- Cramer's rule in 3×3: `det3 (kinkT2 z) (kinkFrame1 z) (kinkFrame2 z) = n ≠ 0` forces `v.1.im = v.2.re = v.2.im = 0`!
    set a := kinkT2 z
    set b := kinkFrame1 z
    set c := kinkFrame2 z
    have hdet_ne : det3 a b c ≠ 0 := hdet ▸ hn_pos.ne'
    have hcr1 : v.1.im * det3 a b c = 0 := by
      unfold det3
      linear_combination (b.2.1 * c.2.2 - b.2.2 * c.2.1) * hc1 -
        (b.1 * c.2.2 - b.2.2 * c.1) * hc2 + (b.1 * c.2.1 - b.2.1 * c.1) * hc3
    have hcr2 : v.2.re * det3 a b c = 0 := by
      unfold det3
      linear_combination -(a.2.1 * c.2.2 - a.2.2 * c.2.1) * hc1 +
        (a.1 * c.2.2 - a.2.2 * c.1) * hc2 - (a.1 * c.2.1 - a.2.1 * c.1) * hc3
    have hcr3 : v.2.im * det3 a b c = 0 := by
      unfold det3
      linear_combination (a.2.1 * b.2.2 - a.2.2 * b.2.1) * hc1 -
        (a.1 * b.2.2 - a.2.2 * b.1) * hc2 + (a.1 * b.2.1 - a.2.1 * b.1) * hc3
    have hv1im : v.1.im = 0 := (mul_eq_zero.mp hcr1).resolve_right hdet_ne
    have hv2re : v.2.re = 0 := (mul_eq_zero.mp hcr2).resolve_right hdet_ne
    have hv2im : v.2.im = 0 := (mul_eq_zero.mp hcr3).resolve_right hdet_ne
    apply Prod.ext <;> apply Complex.ext <;> simp [hv1re, hv1im, hv2re, hv2im]
  cases σ
  · -- `kinkFramedRaw false = flipNormalIm ∘ kinkFramedRawPos ∘ flipNormalIm`
    let F : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
    have hcd_pos : ContDiff ℝ ∞ kinkFramedRawPos := contDiff_kinkFramedRaw true
    have heq : kinkFramedRaw false = (F : complexTwoSpace → complexTwoSpace) ∘ kinkFramedRawPos ∘ F := rfl
    have hF0 : F (z, 0) = (z, 0) := by simp [F]
    rw [heq]
    have hd1 : DifferentiableAt ℝ (kinkFramedRawPos ∘ F) (z, 0) :=
      (hcd_pos.differentiable (by simp) _).comp (z, 0) F.differentiableAt
    rw [fderiv_comp (z, 0) F.differentiableAt hd1,
      fderiv_comp (z, 0) (hcd_pos.differentiable (by simp) _) F.differentiableAt,
      hF0, F.fderiv, F.fderiv]
    exact F.bijective.comp (hpos_bij.comp F.bijective)
  · exact hpos_bij

/-- `detSign (differential (kinkFramedRaw σ) (z, 0)) = 1` for EVERY `σ` and EVERY `z ∈ ℂ`. -/
lemma kinkFramedRaw_detSign (σ : Bool) (z : ℂ) :
    detSign (differential (kinkFramedRaw σ) (z, 0)) = 1 := by
  have hcd := contDiff_kinkFramedRaw σ
  let f : ℂ → complexTwoSpace →L[ℝ] complexTwoSpace :=
    fun u => differential (kinkFramedRaw σ) (u, 0)
  have hf_cont : Continuous f := by
    have heq : f = fun u => fderiv ℝ (kinkFramedRaw σ) (u, 0) := by
      funext u; exact differential_eq_fderiv _ _
    rw [heq]
    exact (hcd.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  have hf_inv : MapsTo f univ (isomorphismLocus complexTwoSpace complexTwoSpace) := fun u _ => by
    change (differential (kinkFramedRaw σ) (u, 0)).IsInvertible
    rw [differential_eq_fderiv]
    have hbij := kinkFramedRaw_fderiv_bijective σ u
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  have h4 : differential (kinkFramedRaw σ) ((4 : ℂ), 0) = 1 := by
    rw [differential_eq_fderiv]
    -- Near `(4, 0)`, `kinkFramedRaw σ (u, w) = (u, (radialDirection u)^(±2) * w)`
    have hop : IsOpen {p : complexTwoSpace | (9 : ℝ) < p.1.re ^ 2 + p.1.im ^ 2} :=
      isOpen_lt continuous_const (((Complex.reCLM.continuous.comp continuous_fst).pow 2).add
        ((Complex.imCLM.continuous.comp continuous_fst).pow 2))
    have h4_mem : ((4 : ℂ), (0 : ℂ)) ∈ {p : complexTwoSpace | (9 : ℝ) < p.1.re ^ 2 + p.1.im ^ 2} := by
      show (9 : ℝ) < (4 : ℂ).re ^ 2 + (4 : ℂ).im ^ 2; norm_num
    let G : complexTwoSpace → complexTwoSpace := fun p =>
      (p.1, (if σ then (radialDirection p.1).val ^ 2 else (starRingEnd ℂ (radialDirection p.1).val) ^ 2) * p.2)
    have hev : kinkFramedRaw σ =ᶠ[𝓝 ((4 : ℂ), (0 : ℂ))] G :=
      Filter.eventually_of_mem (hop.mem_nhds h4_mem) fun p hp => kinkFramedRaw_outer hp
    rw [hev.fderiv_eq]
    have hrad4 : (radialDirection (4 : ℂ)).val = 1 := by
      rw [radialDirection_val (by norm_num : (4 : ℂ) ≠ 0)]
      have hn : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [hn]; simp [Complex.real_smul]
    have hfactor4 : (if σ then (radialDirection (4 : ℂ)).val ^ 2 else (starRingEnd ℂ (radialDirection (4 : ℂ)).val) ^ 2) = 1 := by
      rw [hrad4]; cases σ <;> simp
    have hfactor_diff : DifferentiableAt ℝ
        (fun p : complexTwoSpace => if σ then (radialDirection p.1).val ^ 2
          else (starRingEnd ℂ (radialDirection p.1).val) ^ 2) ((4 : ℂ), (0 : ℂ)) := by
      have hrv : DifferentiableAt ℝ (fun u : ℂ => (radialDirection u).val) (4 : ℂ) :=
        ((radialDirection_val_smoothAt (by norm_num : (4 : ℂ) ≠ 0)).contDiffAt.differentiableAt (by simp))
      have hrp : DifferentiableAt ℝ (fun p : complexTwoSpace => (radialDirection p.1).val) ((4 : ℂ), (0 : ℂ)) :=
        DifferentiableAt.comp (g := fun u : ℂ => (radialDirection u).val) (f := Prod.fst)
          ((4 : ℂ), (0 : ℂ)) hrv differentiableAt_fst
      cases σ
      · exact (Complex.conjCLE.differentiableAt.comp ((4 : ℂ), (0 : ℂ)) hrp).pow 2
      · exact hrp.pow 2
    have hprod : HasFDerivAt (fun p : complexTwoSpace =>
        (if σ then (radialDirection p.1).val ^ 2 else (starRingEnd ℂ (radialDirection p.1).val) ^ 2) * p.2)
        (ContinuousLinearMap.snd ℝ ℂ ℂ) ((4 : ℂ), (0 : ℂ)) := by
      have hmul := hfactor_diff.hasFDerivAt.mul (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
      have heq_fd : (if σ then (radialDirection ((4 : ℂ), (0 : ℂ)).1).val ^ 2
            else (starRingEnd ℂ (radialDirection ((4 : ℂ), (0 : ℂ)).1).val) ^ 2) •
            ContinuousLinearMap.snd ℝ ℂ ℂ +
          (ContinuousLinearMap.snd ℝ ℂ ℂ) ((4 : ℂ), (0 : ℂ)) •
            fderiv ℝ (fun p : complexTwoSpace => if σ then (radialDirection p.1).val ^ 2
              else (starRingEnd ℂ (radialDirection p.1).val) ^ 2) ((4 : ℂ), (0 : ℂ)) =
          ContinuousLinearMap.snd ℝ ℂ ℂ :=
        ContinuousLinearMap.ext fun p => by simp [hfactor4]
      rw [heq_fd] at hmul
      exact hmul
    have hG : HasFDerivAt G (ContinuousLinearMap.id ℝ complexTwoSpace) ((4 : ℂ), (0 : ℂ)) := by
      have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk hprod
      have heq_id : (ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ) =
          ContinuousLinearMap.id ℝ complexTwoSpace := by
        ext ⟨u, v⟩ <;> simp
      rw [heq_id] at h
      exact h
    exact hG.fderiv
  have halong := detSign_along isPreconnected_univ hf_cont.continuousOn hf_inv (mem_univ z) (mem_univ (4 : ℂ))
  exact halong.trans (by dsimp only [f]; rw [h4, detSign_one])

/-- `detSign (differential (kinkFramedRaw σ) (z, 0)) = 1` for EVERY `σ` and EVERY `z ∈ ℂ`! -/
lemma kinkFramedRaw_localDiffeoAt (σ : Bool) (z : ℂ) :
    LocalDiffeoAt (kinkFramedRaw σ) (z, 0) := by
  have hcd := contDiff_kinkFramedRaw σ
  have hbij := kinkFramedRaw_fderiv_bijective σ z
  let A : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (LinearEquiv.ofBijective (fderiv ℝ (kinkFramedRaw σ) (z, 0)).toLinearMap hbij).toContinuousLinearEquiv
  exact LocalDiffeoAt.of_local_inverse
    ⟨OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of hcd, A,
      (hcd.differentiable (by simp) (z, 0)).hasFDerivAt⟩

lemma kinkFramedRaw_thickeningAt (σ : Bool) (z : ℂ) :
    ThickeningAt (kinkFramedRaw σ) (kinkCoreRaw σ) z :=
  ⟨kinkFramedRaw_localDiffeoAt σ z, Filter.Eventually.of_forall (kinkFramedRaw_zero σ)⟩

lemma kinkCoreRaw_immersionAt (σ : Bool) (z : ℂ) : ImmersionAt (kinkCoreRaw σ) z :=
  (kinkFramedRaw_thickeningAt σ z).immersionAt

/-- Exact derivatives of `kinkCoreRaw true` at `I` and `-I` on `1` and `I`. -/
lemma fderiv_kinkCoreRaw_I_neg_I (σ : Bool) :
    let s : ℝ := if σ then 1 else -1
    fderiv ℝ (kinkCoreRaw σ) Complex.I 1 = (1, toComplex 0 (s / 2)) ∧
    fderiv ℝ (kinkCoreRaw σ) Complex.I Complex.I = (Complex.I, toComplex (-1 / 2) 0) ∧
    fderiv ℝ (kinkCoreRaw σ) (-Complex.I) 1 = (1, toComplex 0 (-s / 2)) ∧
    fderiv ℝ (kinkCoreRaw σ) (-Complex.I) Complex.I = (Complex.I, toComplex (1 / 2) 0) := by
  have hpos_I_im : fderiv ℝ (kinkCoreRaw true) Complex.I Complex.I = (Complex.I, toComplex (-1 / 2) 0) := by
    rw [hasFDerivAt_kinkCoreRaw_im]
    simp only [kinkT2, Complex.I_re, Complex.I_im, vec3ToComplexTwo]
    rw [kinkG_eq_inv (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 ≤ 4),
      deriv_kinkG_eq_neg_inv_sq (by norm_num) (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 < 4)]
    apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num
  have hpos_negI_im : fderiv ℝ (kinkCoreRaw true) (-Complex.I) Complex.I = (Complex.I, toComplex (1 / 2) 0) := by
    rw [hasFDerivAt_kinkCoreRaw_im]
    simp only [kinkT2, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, vec3ToComplexTwo]
    rw [kinkG_eq_inv (by norm_num : (-0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 ≤ 4),
      deriv_kinkG_eq_neg_inv_sq (by norm_num) (by norm_num : (-0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 < 4)]
    apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num
  have hpos_one : ∀ b₀ : ℝ, b₀ ^ 2 = 1 →
      fderiv ℝ (kinkCoreRaw true) (toComplex 0 b₀) 1 = (1, toComplex 0 (b₀ / 2)) := by
    intro b₀ hb₀
    have hdiff : HasFDerivAt (kinkCoreRaw true) (fderiv ℝ (kinkCoreRaw true) (toComplex 0 b₀))
        (toComplex 0 b₀ + (0 : ℝ) • (1 : ℂ)) := by
      simpa using ((contDiff_kinkCoreRaw true).differentiable (by simp) (toComplex 0 b₀)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => toComplex 0 b₀ + t • (1 : ℂ)) (1 : ℂ) 0 :=
      ((hasDerivAt_const (0 : ℝ) (toComplex 0 b₀)).add ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ))).congr_deriv (by simp)
    have hcomp : HasDerivAt (fun t : ℝ => kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ)))
        (fderiv ℝ (kinkCoreRaw true) (toComplex 0 b₀) 1) 0 := by
      have h := hdiff.comp_hasDerivAt 0 hline
      exact h
    have hr2_d : HasDerivAt (fun t : ℝ => t ^ 2 + b₀ ^ 2) 0 0 :=
      (((hasDerivAt_id (0 : ℝ)).pow 2).add_const (b₀ ^ 2)).congr_deriv (by simp)
    have hg_d : HasDerivAt (fun t : ℝ => kinkG (t ^ 2 + b₀ ^ 2)) 0 0 := by
      have h0 : -1 < (0 : ℝ) ^ 2 + b₀ ^ 2 := by nlinarith
      have hg0 : HasDerivAt kinkG (deriv kinkG ((0 : ℝ) ^ 2 + b₀ ^ 2)) ((0 : ℝ) ^ 2 + b₀ ^ 2) := by
        rw [deriv_kinkG_eq h0]; exact hasDerivAt_kinkG h0
      have hc := hg0.comp 0 hr2_d
      exact hc.congr_deriv (by simp)
    have hh_d : HasDerivAt (fun t : ℝ => kinkH (t ^ 2 + b₀ ^ 2)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hg_d.const_mul 2)).congr_deriv (by ring)
    have hc1_re : HasDerivAt (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).1.re) 1 0 := by
      have heq : (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).1.re) = fun t => t := by
        funext t; simp [kinkCoreRaw]
      rw [heq]; exact hasDerivAt_id 0
    have hc1_im : HasDerivAt (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).1.im) 0 0 := by
      have heq : (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).1.im) =
          fun t => b₀ * kinkH (t ^ 2 + b₀ ^ 2) := by
        funext t; simp [kinkCoreRaw]
      rw [heq]; simpa using hh_d.const_mul b₀
    have hc2_re : HasDerivAt (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).2.re) 0 0 := by
      have heq : (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).2.re) =
          fun t => kinkG (t ^ 2 + b₀ ^ 2) := by
        funext t; simp [kinkCoreRaw]
      rw [heq]; exact hg_d
    have hc2_im : HasDerivAt (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).2.im) (b₀ / 2) 0 := by
      have heq : (fun t : ℝ => (kinkCoreRaw true (toComplex 0 b₀ + t • (1 : ℂ))).2.im) =
          fun t => b₀ * (t * kinkG (t ^ 2 + b₀ ^ 2)) := by
        funext t; simp [kinkCoreRaw]; ring
      rw [heq]
      have hmul := ((hasDerivAt_id (0 : ℝ)).mul hg_d).const_mul b₀
      refine hmul.congr_deriv ?_
      rw [zero_pow two_ne_zero, zero_add, hb₀, kinkG_eq_inv (by norm_num : (1 : ℝ) ≤ 4)]
      ring
    have e1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (ContinuousLinearMap.fst ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc1_re
    have e2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (ContinuousLinearMap.fst ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc1_im
    have e3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (ContinuousLinearMap.snd ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc2_re
    have e4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (ContinuousLinearMap.snd ℝ ℂ ℂ |>.hasFDerivAt.comp_hasDerivAt 0 hcomp)).unique hc2_im
    apply Prod.ext <;> apply Complex.ext
    · simpa using e1
    · simpa using e2
    · simpa using e3
    · simpa using e4
  have hpos_I_1 : fderiv ℝ (kinkCoreRaw true) Complex.I 1 = (1, toComplex 0 (1 / 2)) := by
    have hI : Complex.I = toComplex 0 1 := by apply Complex.ext <;> simp
    rw [hI]; exact hpos_one 1 (by norm_num)
  have hpos_negI_1 : fderiv ℝ (kinkCoreRaw true) (-Complex.I) 1 = (1, toComplex 0 (-1 / 2)) := by
    have hI : -Complex.I = toComplex 0 (-1) := by apply Complex.ext <;> simp
    rw [hI]; exact hpos_one (-1) (by norm_num)
  cases σ
  · let F : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
      (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
    have heq : kinkCoreRaw false = (F : complexTwoSpace → complexTwoSpace) ∘ kinkCoreRaw true :=
      funext kinkCoreRaw_false_eq
    have hcomp : ∀ z u, fderiv ℝ (kinkCoreRaw false) z u = F (fderiv ℝ (kinkCoreRaw true) z u) := fun z u => by
      rw [heq, fderiv_comp z F.differentiableAt ((contDiff_kinkCoreRaw true).differentiable (by simp) z), F.fderiv]
      rfl
    have hF_apply : ∀ a b c d : ℝ,
        F (toComplex a b, toComplex c d) = (toComplex a b, toComplex c (-d)) := fun a b c d => by
      apply Prod.ext
      · rfl
      · apply Complex.ext <;> simp [F]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcomp, hpos_I_1]
      have h1_tc : (1 : ℂ) = toComplex 1 0 := by apply Complex.ext <;> simp
      rw [h1_tc, hF_apply]; apply Prod.ext <;> apply Complex.ext <;> simp; ring
    · rw [hcomp, hpos_I_im]
      have hI_tc : Complex.I = toComplex 0 1 := by apply Complex.ext <;> simp
      rw [hI_tc, hF_apply]; apply Prod.ext <;> apply Complex.ext <;> simp
    · rw [hcomp, hpos_negI_1]
      have h1_tc : (1 : ℂ) = toComplex 1 0 := by apply Complex.ext <;> simp
      rw [h1_tc, hF_apply]; apply Prod.ext <;> apply Complex.ext <;> simp; ring
    · rw [hcomp, hpos_negI_im]
      have hI_tc : Complex.I = toComplex 0 1 := by apply Complex.ext <;> simp
      rw [hI_tc, hF_apply]; apply Prod.ext <;> apply Complex.ext <;> simp
  · exact ⟨hpos_I_1, hpos_I_im, hpos_negI_1, hpos_negI_im⟩

/-- `kinkCoreRaw σ` is self-transverse at `(I, -I)` (and symmetrically at `(-I, I)`). -/
lemma kinkCoreRaw_transverseAt (σ : Bool) :
    TransverseAt (kinkCoreRaw σ) (kinkCoreRaw σ) Complex.I (-Complex.I) := by
  refine ⟨kinkCoreRaw_I_eq_neg_I σ,
    SmoothAt.of_contDiff (contDiff_kinkCoreRaw σ),
    SmoothAt.of_contDiff (contDiff_kinkCoreRaw σ), ?_⟩
  intro w _
  obtain ⟨h1, h2, h3, h4⟩ := fderiv_kinkCoreRaw_I_neg_I σ
  set s : ℝ := if σ then 1 else -1
  have hs_ne : s ≠ 0 := by cases σ <;> norm_num [s]
  -- Solve `u₁ ∂_a(+) + u₂ ∂_b(+) - v₁ ∂_a(-) - v₂ ∂_b(-) = w`:
  -- `u₁ - v₁ = w.1.re`, `u₂ - v₂ = w.1.im`, `-1/2(u₂ + v₂) = w.2.re`, `(s/2)(u₁ + v₁) = w.2.im`
  let u₁ : ℝ := (w.1.re + 2 * w.2.im / s) / 2
  let v₁ : ℝ := (-w.1.re + 2 * w.2.im / s) / 2
  let u₂ : ℝ := (w.1.im - 2 * w.2.re) / 2
  let v₂ : ℝ := (-w.1.im - 2 * w.2.re) / 2
  refine ⟨toComplex u₁ u₂, toComplex v₁ v₂, ?_⟩
  rw [differential_eq_fderiv, differential_eq_fderiv]
  have hu : toComplex u₁ u₂ = u₁ • (1 : ℂ) + u₂ • Complex.I := by apply Complex.ext <;> simp
  have hv : toComplex v₁ v₂ = v₁ • (1 : ℂ) + v₂ • Complex.I := by apply Complex.ext <;> simp
  rw [hu, hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2, h3, h4]
  apply Prod.ext <;> apply Complex.ext
  · simp [u₁, v₁]; ring
  · simp [u₂, v₂]; ring
  · simp [u₂, v₂]; ring
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Complex.sub_im, Complex.add_im,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      toComplex_im, mul_zero, u₁, v₁]
    field_simp [hs_ne]; ring

/-! ## Section 4 — Unit-disk rescaled 1-kink model `kinkCore` & `kinkFramed` -/

/-- Unit-disk rescaled 1-kink core immersion `ℂ → ℂ × ℂ`: flat `(z, 0)` for `‖z‖ ≥ 3/4`,
maps `ball 0 1` into `ball 0 1 × ball 0 (1/2)`, unique double point `{I/4, -I/4}`. -/
def kinkCore (σ : Bool) (z : ℂ) : complexTwoSpace :=
  ((1 / 4 : ℝ) • (kinkCoreRaw σ ((4 : ℝ) • z)).1, (1 / 4 : ℝ) • (kinkCoreRaw σ ((4 : ℝ) • z)).2)

/-- Unit-disk rescaled 1-kink framed immersion `ℂ × ℂ → ℂ × ℂ`. -/
def kinkFramed (σ : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  let q := kinkFramedRaw σ ((4 : ℝ) • p.1, (4 : ℝ) • p.2)
  ((1 / 4 : ℝ) • q.1, (1 / 4 : ℝ) • q.2)

lemma kinkFramed_zero (σ : Bool) (z : ℂ) : kinkFramed σ (z, 0) = kinkCore σ z := by
  simp [kinkFramed, kinkCore, kinkFramedRaw_zero]

lemma contDiff_kinkCore (σ : Bool) : ContDiff ℝ ∞ (kinkCore σ) := by
  unfold kinkCore
  have h := (contDiff_kinkCoreRaw σ).comp ((contDiff_const (c := (4 : ℝ))).smul contDiff_id)
  exact ((contDiff_const (c := (1 / 4 : ℝ))).smul (contDiff_fst.comp h)).prodMk
    ((contDiff_const (c := (1 / 4 : ℝ))).smul (contDiff_snd.comp h))

lemma contDiff_kinkFramed (σ : Bool) : ContDiff ℝ ∞ (kinkFramed σ) := by
  unfold kinkFramed
  have h := (contDiff_kinkFramedRaw σ).comp
    (((contDiff_const (c := (4 : ℝ))).smul contDiff_fst).prodMk
      ((contDiff_const (c := (4 : ℝ))).smul contDiff_snd))
  exact ((contDiff_const (c := (1 / 4 : ℝ))).smul (contDiff_fst.comp h)).prodMk
    ((contDiff_const (c := (1 / 4 : ℝ))).smul (contDiff_snd.comp h))

lemma kinkCore_eq_plane {σ : Bool} {z : ℂ} (hz : 3 / 4 ≤ ‖z‖) :
    kinkCore σ z = (z, 0) := by
  have h4 : 3 ≤ ‖(4 : ℝ) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  unfold kinkCore
  rw [kinkCoreRaw_eq_plane_of_norm h4]
  apply Prod.ext <;> simp

lemma kinkFramed_outer {σ : Bool} {z w : ℂ} (hz : 3 / 4 < ‖z‖) :
    kinkFramed σ (z, w) =
      (z, (if σ then (radialDirection z).val ^ 2 else (starRingEnd ℂ (radialDirection z).val) ^ 2) * w) := by
  have h4z : 9 < ((4 : ℝ) • z).re ^ 2 + ((4 : ℝ) • z).im ^ 2 := by
    have hsq : ((4 : ℝ) • z).re ^ 2 + ((4 : ℝ) • z).im ^ 2 = ‖(4 : ℝ) • z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith
  unfold kinkFramed
  rw [kinkFramedRaw_outer h4z]
  have hrad : radialDirection ((4 : ℝ) • z) = radialDirection z :=
    radialDirection_smul (by norm_num) z
  rw [hrad]
  apply Prod.ext
  · simp
  · simp only [Complex.real_smul]; push_cast; ring

lemma kinkCore_norm_fst_le (σ : Bool) (z : ℂ) : ‖(kinkCore σ z).1‖ ≤ ‖z‖ := by
  unfold kinkCore
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := kinkCoreRaw_norm_fst_le σ ((4 : ℝ) • z)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  linarith

lemma kinkCore_norm_snd_lt_half (σ : Bool) (z : ℂ) : ‖(kinkCore σ z).2‖ < 1 / 2 := by
  unfold kinkCore
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [kinkCoreRaw_norm_snd_lt_two σ ((4 : ℝ) • z)]

lemma kinkCore_eq_iff (σ : Bool) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    kinkCore σ z₁ = kinkCore σ z₂ ↔
      (z₁ = (1 / 4 : ℝ) • Complex.I ∧ z₂ = -((1 / 4 : ℝ) • Complex.I)) ∨
      (z₁ = -((1 / 4 : ℝ) • Complex.I) ∧ z₂ = (1 / 4 : ℝ) • Complex.I) := by
  have h4ne : (4 : ℝ) • z₁ ≠ (4 : ℝ) • z₂ := fun h => hne (smul_right_injective ℂ (by norm_num) h)
  have hiff : kinkCore σ z₁ = kinkCore σ z₂ ↔ kinkCoreRaw σ ((4 : ℝ) • z₁) = kinkCoreRaw σ ((4 : ℝ) • z₂) := by
    constructor
    · intro h
      have h1 := smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0) (congrArg Prod.fst h)
      have h2 := smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0) (congrArg Prod.snd h)
      exact Prod.ext h1 h2
    · intro h; unfold kinkCore; rw [h]
  rw [hiff, kinkCoreRaw_eq_iff σ h4ne]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨by rw [← h1, smul_smul]; norm_num, by rw [← smul_neg, ← h2, smul_smul]; norm_num⟩
    · right
      exact ⟨by rw [← smul_neg, ← h1, smul_smul]; norm_num, by rw [← h2, smul_smul]; norm_num⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; constructor <;> simp
    · right; constructor <;> simp

/-- Real scalar multiplication as a continuous linear equivalence `ℂ ≃L[ℝ] ℂ`. -/
def realScaleCLE (c : ℝ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun z := c • z
  invFun z := c⁻¹ • z
  left_inv z := by simp [hc]
  right_inv z := by simp [hc]
  map_add' x y := smul_add c x y
  map_smul' r x := by simp [Complex.real_smul]; ring
  continuous_toFun := continuous_id.const_smul c
  continuous_invFun := continuous_id.const_smul c⁻¹

@[simp] lemma realScaleCLE_apply (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    realScaleCLE c hc z = c • z := rfl

@[simp] lemma realScaleCLE_symm_apply (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    (realScaleCLE c hc).symm z = c⁻¹ • z := rfl

lemma kinkFramed_fderiv_bijective (σ : Bool) (z : ℂ) :
    Function.Bijective (fderiv ℝ (kinkFramed σ) (z, 0)) := by
  let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (realScaleCLE 4 (by norm_num)).prodCongr (realScaleCLE 4 (by norm_num))
  have heq : kinkFramed σ = (S.symm : complexTwoSpace → complexTwoSpace) ∘ kinkFramedRaw σ ∘ S := by
    funext ⟨u, v⟩; apply Prod.ext <;> simp [kinkFramed, S]
  have hS0 : S (z, 0) = ((4 : ℝ) • z, 0) := by simp [S]
  rw [heq]
  have hd1 : DifferentiableAt ℝ (kinkFramedRaw σ ∘ S) (z, 0) :=
    ((contDiff_kinkFramedRaw σ).differentiable (by simp) _).comp (z, 0) S.differentiableAt
  rw [fderiv_comp (z, 0) S.symm.differentiableAt hd1,
    fderiv_comp (z, 0) ((contDiff_kinkFramedRaw σ).differentiable (by simp) _) S.differentiableAt,
    hS0, S.fderiv, S.symm.fderiv]
  exact S.symm.bijective.comp ((kinkFramedRaw_fderiv_bijective σ _).comp S.bijective)

lemma kinkFramed_detSign (σ : Bool) (z : ℂ) :
    detSign (differential (kinkFramed σ) (z, 0)) = 1 := by
  let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (realScaleCLE 4 (by norm_num)).prodCongr (realScaleCLE 4 (by norm_num))
  have heq : kinkFramed σ = (S.symm : complexTwoSpace → complexTwoSpace) ∘ kinkFramedRaw σ ∘ S := by
    funext ⟨u, v⟩; apply Prod.ext <;> simp [kinkFramed, S]
  have hS0 : S (z, 0) = ((4 : ℝ) • z, 0) := by simp [S]
  rw [differential_eq_fderiv, heq]
  have hd1 : DifferentiableAt ℝ (kinkFramedRaw σ ∘ S) (z, 0) :=
    ((contDiff_kinkFramedRaw σ).differentiable (by simp) _).comp (z, 0) S.differentiableAt
  rw [fderiv_comp (z, 0) S.symm.differentiableAt hd1,
    fderiv_comp (z, 0) ((contDiff_kinkFramedRaw σ).differentiable (by simp) _) S.differentiableAt,
    hS0, S.fderiv, S.symm.fderiv]
  have hinv_raw : (fderiv ℝ (kinkFramedRaw σ) ((4 : ℝ) • z, 0)).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ (kinkFramedRaw_fderiv_bijective σ _)).toContinuousLinearEquiv, rfl⟩
  have hSinv : (S : complexTwoSpace →L[ℝ] complexTwoSpace).IsInvertible := ⟨S, rfl⟩
  have hSsinv : (S.symm : complexTwoSpace →L[ℝ] complexTwoSpace).IsInvertible := ⟨S.symm, rfl⟩
  rw [detSign_comp hSsinv (hinv_raw.comp hSinv), detSign_comp hinv_raw hSinv,
    ← differential_eq_fderiv, kinkFramedRaw_detSign σ ((4 : ℝ) • z), one_mul]
  have hmul : detSign (S.symm : complexTwoSpace →L[ℝ] complexTwoSpace) *
      detSign (S : complexTwoSpace →L[ℝ] complexTwoSpace) = 1 := by
    rw [← detSign_comp hSsinv hSinv]
    have hcomp : (S.symm : complexTwoSpace →L[ℝ] complexTwoSpace) ∘L (S : complexTwoSpace →L[ℝ] complexTwoSpace) = 1 :=
      ContinuousLinearMap.ext fun p => S.symm_apply_apply p
    rw [hcomp, detSign_one]
  exact hmul

lemma kinkFramed_localDiffeoAt (σ : Bool) (z : ℂ) :
    LocalDiffeoAt (kinkFramed σ) (z, 0) := by
  have hcd := contDiff_kinkFramed σ
  have hbij := kinkFramed_fderiv_bijective σ z
  let A : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (LinearEquiv.ofBijective (fderiv ℝ (kinkFramed σ) (z, 0)).toLinearMap hbij).toContinuousLinearEquiv
  exact LocalDiffeoAt.of_local_inverse
    ⟨OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of hcd, A,
      (hcd.differentiable (by simp) (z, 0)).hasFDerivAt⟩

lemma kinkFramed_thickeningAt (σ : Bool) (z : ℂ) :
    ThickeningAt (kinkFramed σ) (kinkCore σ) z :=
  ⟨kinkFramed_localDiffeoAt σ z, Filter.Eventually.of_forall (kinkFramed_zero σ)⟩

lemma kinkCore_transverseAt (σ : Bool) :
    TransverseAt (kinkCore σ) (kinkCore σ) ((1 / 4 : ℝ) • Complex.I) (-((1 / 4 : ℝ) • Complex.I)) := by
  let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (realScaleCLE (1 / 4) (by norm_num)).prodCongr (realScaleCLE (1 / 4) (by norm_num))
  let R : ℂ ≃L[ℝ] ℂ := realScaleCLE 4 (by norm_num)
  have heq : kinkCore σ = (S : complexTwoSpace → complexTwoSpace) ∘ kinkCoreRaw σ ∘ R := by
    funext z; apply Prod.ext <;> simp [kinkCore, S, R, realScaleCLE]
  rw [heq]
  have h1 : R ((1 / 4 : ℝ) • Complex.I) = Complex.I := by simp [R, realScaleCLE]
  have h2 : R (-((1 / 4 : ℝ) • Complex.I)) = -Complex.I := by simp [R, realScaleCLE]
  have htr : TransverseAt (kinkCoreRaw σ ∘ R) (kinkCoreRaw σ ∘ R)
      ((1 / 4 : ℝ) • Complex.I) (-((1 / 4 : ℝ) • Complex.I)) := by
    have ht1 : TransverseAt (kinkCoreRaw σ) (kinkCoreRaw σ) (R ((1 / 4 : ℝ) • Complex.I)) (R (-((1 / 4 : ℝ) • Complex.I))) := by
      rw [h1, h2]; exact kinkCoreRaw_transverseAt σ
    exact ((ht1.front (LocalDiffeoAt.lin R _).smoothAt (LocalDiffeoAt.lin R _).surjectiveDifferential).swap.front
      (LocalDiffeoAt.lin R _).smoothAt (LocalDiffeoAt.lin R _).surjectiveDifferential).swap
  exact htr.join (LocalDiffeoAt.lin S _).smoothAt (LocalDiffeoAt.lin S _).surjectiveDifferential

lemma fderiv_kinkCore_I_neg_I (σ : Bool) :
    let s : ℝ := if σ then 1 else -1
    fderiv ℝ (kinkCore σ) ((1 / 4 : ℝ) • Complex.I) 1 = (1, toComplex 0 (s / 2)) ∧
    fderiv ℝ (kinkCore σ) ((1 / 4 : ℝ) • Complex.I) Complex.I = (Complex.I, toComplex (-1 / 2) 0) ∧
    fderiv ℝ (kinkCore σ) (-((1 / 4 : ℝ) • Complex.I)) 1 = (1, toComplex 0 (-s / 2)) ∧
    fderiv ℝ (kinkCore σ) (-((1 / 4 : ℝ) • Complex.I)) Complex.I = (Complex.I, toComplex (1 / 2) 0) := by
  let S : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
    (realScaleCLE (1 / 4) (by norm_num)).prodCongr (realScaleCLE (1 / 4) (by norm_num))
  let R : ℂ ≃L[ℝ] ℂ := realScaleCLE 4 (by norm_num)
  have heq : kinkCore σ = (S : complexTwoSpace → complexTwoSpace) ∘ kinkCoreRaw σ ∘ R := by
    funext z; apply Prod.ext <;> simp [kinkCore, S, R, realScaleCLE]
  have hcomp : ∀ z u, fderiv ℝ (kinkCore σ) z u = S (fderiv ℝ (kinkCoreRaw σ) (R z) (R u)) := fun z u => by
    rw [heq]
    have hd1 : DifferentiableAt ℝ (kinkCoreRaw σ ∘ R) z :=
      ((contDiff_kinkCoreRaw σ).differentiable (by simp) _).comp z R.differentiableAt
    rw [fderiv_comp z S.differentiableAt hd1,
      fderiv_comp z ((contDiff_kinkCoreRaw σ).differentiable (by simp) _) R.differentiableAt,
      S.fderiv, R.fderiv]
    rfl
  have hR1 : R ((1 / 4 : ℝ) • Complex.I) = Complex.I := by simp [R, realScaleCLE]
  have hR2 : R (-((1 / 4 : ℝ) • Complex.I)) = -Complex.I := by simp [R, realScaleCLE]
  have hSR : ∀ p : complexTwoSpace, S ((4 : ℝ) • p) = p := fun ⟨a, b⟩ => by
    apply Prod.ext <;> simp [S, realScaleCLE]
  obtain ⟨h1, h2, h3, h4⟩ := fderiv_kinkCoreRaw_I_neg_I σ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcomp, hR1]; change S (fderiv ℝ (kinkCoreRaw σ) Complex.I ((4 : ℝ) • (1 : ℂ))) = _
    rw [map_smul, h1, hSR]
  · rw [hcomp, hR1]; change S (fderiv ℝ (kinkCoreRaw σ) Complex.I ((4 : ℝ) • Complex.I)) = _
    rw [map_smul, h2, hSR]
  · rw [hcomp, hR2]; change S (fderiv ℝ (kinkCoreRaw σ) (-Complex.I) ((4 : ℝ) • (1 : ℂ))) = _
    rw [map_smul, h3, hSR]
  · rw [hcomp, hR2]; change S (fderiv ℝ (kinkCoreRaw σ) (-Complex.I) ((4 : ℝ) • Complex.I)) = _
    rw [map_smul, h4, hSR]

end OAIBridge

#print axioms OAIBridge.kinkFramed_localDiffeoAt
#print axioms OAIBridge.kinkFramed_detSign
#print axioms OAIBridge.kinkCore_eq_iff
#print axioms OAIBridge.kinkCore_transverseAt
#print axioms OAIBridge.kinkFramed_outer

