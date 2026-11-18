import B7FullRimPlacement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff Filter
namespace Poincare4D.B7SectorSplice

/-- The two cutoff radii and the two positive normal scales. -/
structure Scale where
  a : ℝ
  b : ℝ
  c : ℝ
  lam : ℝ
  a_pos : 0 < a
  a_lt_b : a < b
  c_pos : 0 < c
  lam_pos : 0 < lam
  scale_le : c ≤ lam * a ^ (1/3 : ℝ)

variable (P : Scale)

def cutoff (s : ℝ) : ℝ := Real.smoothTransition ((s - P.a) / (P.b - P.a))

def R (s : ℝ) : ℝ :=
  (1 - cutoff P s) * (P.c * s ^ (2/3 : ℝ)) + cutoff P s * (P.lam * s)

def K (s : ℝ) : ℝ := 2/3 + cutoff P s / 3

theorem cutoff_zero {s : ℝ} (hs : s ≤ P.a) : cutoff P s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (sub_nonneg.mpr P.a_lt_b.le))

theorem cutoff_one {s : ℝ} (hs : P.b ≤ s) : cutoff P s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr P.a_lt_b)).2 (by linarith))

theorem cutoff_bounds (s : ℝ) : 0 ≤ cutoff P s ∧ cutoff P s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoff_mono : Monotone (cutoff P) := by
  exact Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr P.a_lt_b.le))

theorem cutoff_smooth : ContDiff ℝ ∞ (cutoff P) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem R_near {s : ℝ} (hs : s ≤ P.a) : R P s = P.c * s ^ (2/3 : ℝ) := by
  simp [R, cutoff_zero P hs]

theorem R_far {s : ℝ} (hs : P.b ≤ s) : R P s = P.lam * s := by
  simp [R, cutoff_one P hs]

theorem K_near {s : ℝ} (hs : s ≤ P.a) : K P s = 2/3 := by simp [K, cutoff_zero P hs]
theorem K_far {s : ℝ} (hs : P.b ≤ s) : K P s = 1 := by norm_num [K, cutoff_one P hs]

theorem K_bounds (s : ℝ) : (2/3 : ℝ) ≤ K P s ∧ K P s ≤ 1 := by
  obtain ⟨hl, hu⟩ := cutoff_bounds P s
  unfold K
  constructor <;> linarith

theorem R_zero : R P 0 = 0 := by
  rw [R_near P P.a_pos.le, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0), mul_zero]

theorem R_pos {s : ℝ} (hs : 0 < s) : 0 < R P s := by
  obtain ⟨hl, hu⟩ := cutoff_bounds P s
  have hc := mul_pos P.c_pos (Real.rpow_pos_of_pos hs (2/3 : ℝ))
  have ha := mul_pos P.lam_pos hs
  unfold R
  rcases hl.eq_or_lt with h | h
  · simpa [← h] using hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hc.le) (mul_pos h ha)

theorem R_continuous : Continuous (R P) :=
  ((continuous_const.sub (cutoff_smooth P).continuous).mul
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).add
    ((cutoff_smooth P).continuous.mul (continuous_const.mul continuous_id))

theorem R_smooth {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ (R P) s :=
  ((contDiffAt_const.sub (cutoff_smooth P).contDiffAt).mul
    (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hs.ne'))).add
    ((cutoff_smooth P).contDiffAt.mul (contDiffAt_const.mul contDiffAt_id))

theorem K_smooth : ContDiff ℝ ∞ (K P) :=
  contDiff_const.add ((cutoff_smooth P).div_const _)

/-- The monotone cutoff contributes a nonnegative derivative term, also at its join. -/
theorem cutoff_term_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ deriv (cutoff P) s * (P.lam * s - P.c * s ^ (2/3 : ℝ)) := by
  by_cases h : s < P.a
  · have he : cutoff P =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact cutoff_zero P hx.le
    rw [he.deriv_eq, deriv_const, zero_mul]
  have hb := Real.rpow_le_rpow P.a_pos.le (le_of_not_gt h) (by norm_num : 0 ≤ (1/3 : ℝ))
  have hscale := P.scale_le.trans (mul_le_mul_of_nonneg_left hb P.lam_pos.le)
  have hm := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hs.le (2/3 : ℝ))
  have hpower : s ^ (1/3 : ℝ) * s ^ (2/3 : ℝ) = s := by
    rw [← Real.rpow_add hs]
    norm_num
  rw [mul_assoc, hpower] at hm
  exact mul_nonneg ((cutoff_mono P).deriv_nonneg) (sub_nonneg.mpr hm)

theorem hasDerivAt_R {s : ℝ} (hs : 0 < s) :
    HasDerivAt (R P)
      ((1 - cutoff P s) * (P.c * ((2/3 : ℝ) * s ^ ((2/3 : ℝ) - 1))) +
        cutoff P s * P.lam +
        deriv (cutoff P) s * (P.lam * s - P.c * s ^ (2/3 : ℝ))) s := by
  have hχ := ((cutoff_smooth P).differentiable (by simp) s).hasDerivAt
  have hp := (hasDerivAt_id s).rpow_const (p := (2/3 : ℝ)) (Or.inl hs.ne')
  have h := ((hasDerivAt_const s (1 : ℝ)).sub hχ).mul (hp.const_mul P.c) |>.add
      (hχ.mul ((hasDerivAt_id s).const_mul P.lam))
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, one_mul, mul_one, zero_sub]
    ring

theorem R_deriv_pos {s : ℝ} (hs : 0 < s) : 0 < deriv (R P) s := by
  rw [(hasDerivAt_R P hs).deriv]
  obtain ⟨hl, hu⟩ := cutoff_bounds P s
  have hp := mul_pos P.c_pos (mul_pos (by norm_num : 0 < (2/3 : ℝ))
    (Real.rpow_pos_of_pos hs ((2/3 : ℝ)-1)))
  have hd : 0 < (1 - cutoff P s) * (P.c * ((2/3 : ℝ) * s ^ ((2/3 : ℝ) - 1))) +
      cutoff P s * P.lam := by
    rcases hl.eq_or_lt with h | h
    · simpa [← h] using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hp.le) (mul_pos h P.lam_pos)
  exact add_pos_of_pos_of_nonneg hd (cutoff_term_nonneg P hs)

theorem R_strictMono : StrictMonoOn (R P) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (R_continuous P).continuousOn
  rw [interior_Ici]
  exact fun _ h => R_deriv_pos P h

end Poincare4D.B7SectorSplice
