import RadialThresholdTarget
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! DS-206 explicit threshold radial homeomorphism of the complex plane.

The map `thresholdMap c k` fixes the closed disk of radius `c` and scales the
outside radially by the positive affine factor `k + (1-k)*c/‖z‖`.  The inverse
is `thresholdMap c (1/k)`.  Everything below is proved for the actual complex
plane map; no radial equivalence is assumed as an input. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RadialThreshold

/-- On the closed threshold disk the map is the identity. -/
theorem thresholdMap_fixed {c k : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ c) :
    thresholdMap c k z = z := by
  rw [thresholdMap, max_eq_left hz]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hscalar : k + (1 - k) * c / c = 1 := by
    field_simp
    ring
  rw [hscalar, one_smul]

/-- Outside the threshold disk the denominator is the norm itself. -/
theorem thresholdMap_outer {c k : ℝ} {z : ℂ} (hz : c ≤ ‖z‖) :
    thresholdMap c k z = (k + (1-k)*c/‖z‖) • z := by
  rw [thresholdMap, max_eq_right hz]

/-- Outside the threshold disk the scaling factor is strictly positive. -/
theorem thresholdMap_outer_scalar_pos {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    {z : ℂ} (hz : c ≤ ‖z‖) : 0 < k + (1-k)*c/‖z‖ := by
  have hr : 0 < ‖z‖ := lt_of_lt_of_le hc hz
  have hratio_le : c / ‖z‖ ≤ 1 := (div_le_one hr).mpr hz
  have hratio_nonneg : 0 ≤ c / ‖z‖ := div_nonneg hc.le hr.le
  by_cases hk1 : k ≤ 1
  · have h1mk : 0 ≤ 1 - k := sub_nonneg.mpr hk1
    have hnonneg : 0 ≤ (1 - k) * c / ‖z‖ :=
      div_nonneg (mul_nonneg h1mk hc.le) hr.le
    linarith
  · have hkgt : 1 < k := lt_of_not_ge hk1
    have h1mk : 1 - k ≤ 0 := sub_nonpos.mpr hkgt.le
    have hle : (1 - k) * 1 ≤ (1 - k) * (c / ‖z‖) :=
      mul_le_mul_of_nonpos_left hratio_le h1mk
    have heq : (1 - k) * c / ‖z‖ = (1 - k) * (c / ‖z‖) := by ring
    have hge : 1 - k ≤ (1 - k) * c / ‖z‖ := by
      rw [heq]
      simpa using hle
    linarith

/-- Exact outer radial norm of the threshold map. -/
theorem thresholdMap_outer_norm {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    {z : ℂ} (hz : c ≤ ‖z‖) :
    ‖thresholdMap c k z‖ = c + k * (‖z‖ - c) := by
  have hr : 0 < ‖z‖ := lt_of_lt_of_le hc hz
  have hrne : ‖z‖ ≠ 0 := ne_of_gt hr
  have hpos := thresholdMap_outer_scalar_pos hc hk hz
  rw [thresholdMap_outer hz, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  field_simp [hrne]
  ring

/-- The threshold map is continuous: the denominator `max c ‖z‖` is bounded
below by `c > 0`, including at `z = 0`. -/
theorem continuous_thresholdMap (c k : ℝ) (hc : 0 < c) :
    Continuous (thresholdMap c k) := by
  unfold thresholdMap
  have hden : Continuous (fun z : ℂ => max c ‖z‖) :=
    continuous_const.max continuous_norm
  have hne : ∀ z : ℂ, max c ‖z‖ ≠ 0 := by
    intro z
    exact ne_of_gt (lt_of_lt_of_le hc (le_max_left c ‖z‖))
  exact (continuous_const.add (continuous_const.div hden hne)).smul continuous_id

/-- Exact left inverse law for the genuine plane map. -/
theorem thresholdMap_leftInverse (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    Function.LeftInverse (thresholdMap c (1/k)) (thresholdMap c k) := by
  intro z
  by_cases hz : ‖z‖ ≤ c
  · rw [thresholdMap_fixed hc hz, thresholdMap_fixed hc hz]
  · have hz' : c ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
    have hr : 0 < ‖z‖ := lt_of_lt_of_le hc hz'
    have hrne : ‖z‖ ≠ 0 := ne_of_gt hr
    have hkne : k ≠ 0 := ne_of_gt hk
    have hnorm : ‖thresholdMap c k z‖ = c + k * (‖z‖ - c) :=
      thresholdMap_outer_norm hc hk hz'
    have hr' : 0 < c + k * (‖z‖ - c) := by
      have hnonneg : 0 ≤ k * (‖z‖ - c) :=
        mul_nonneg hk.le (sub_nonneg.mpr hz')
      linarith
    have hr'ne : c + k * (‖z‖ - c) ≠ 0 := ne_of_gt hr'
    have hlarge : c ≤ ‖thresholdMap c k z‖ := by
      have hnonneg : 0 ≤ k * (‖z‖ - c) :=
        mul_nonneg hk.le (sub_nonneg.mpr hz')
      rw [hnorm]
      linarith
    rw [thresholdMap_outer (k := 1/k) hlarge, hnorm,
      thresholdMap_outer (k := k) hz', smul_smul]
    have hscalar :
        (1 / k + (1 - 1 / k) * c / (c + k * (‖z‖ - c))) *
          (k + (1 - k) * c / ‖z‖) = 1 := by
      field_simp [hkne, hrne, hr'ne]
      ring
    rw [hscalar, one_smul]

/-- Exact right inverse law, obtained from the left law with `k` replaced by
its positive reciprocal. -/
theorem thresholdMap_rightInverse (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    Function.RightInverse (thresholdMap c (1/k)) (thresholdMap c k) := by
  have hk' : 0 < 1 / k := one_div_pos.mpr hk
  have h := thresholdMap_leftInverse c (1/k) hc hk'
  change Function.LeftInverse (thresholdMap c k) (thresholdMap c (1/k))
  simpa only [one_div_one_div] using h

/-- On the closed threshold disk the map is the identity, so it fixes the
entire disk, in particular the origin. -/
theorem thresholdMap_zero (c k : ℝ) (hc : 0 < c) :
    thresholdMap c k 0 = 0 := by
  rw [thresholdMap, max_eq_left (by simpa using hc.le)]
  have hcne : c ≠ 0 := ne_of_gt hc
  have hscalar : k + (1 - k) * c / c = 1 := by
    field_simp
    ring
  rw [hscalar, one_smul]

/-- The map commutes with conjugation (`star` on `ℂ`), because conjugation
preserves the norm and acts trivially on real scalars. -/
theorem thresholdMap_commutes_conj (c k : ℝ) (z : ℂ) :
    thresholdMap c k (star z) = star (thresholdMap c k z) := by
  unfold thresholdMap
  have hnorm : ‖star z‖ = ‖z‖ := by simp
  rw [hnorm]
  simp only [Complex.star_def]
  rw [Complex.real_smul, Complex.real_smul]
  rw [map_mul, Complex.conj_ofReal]

/-- The explicit threshold radial homeomorphism of `ℂ`. -/
def thresholdHomeomorph (c k : ℝ) (hc : 0 < c) (hk : 0 < k) : ℂ ≃ₜ ℂ where
  toFun := thresholdMap c k
  invFun := thresholdMap c (1/k)
  left_inv := thresholdMap_leftInverse c k hc hk
  right_inv := thresholdMap_rightInverse c k hc hk
  continuous_toFun := continuous_thresholdMap c k hc
  continuous_invFun := continuous_thresholdMap c (1/k) hc

@[simp]
theorem thresholdHomeomorph_apply (c k : ℝ) (hc : 0 < c) (hk : 0 < k) (z : ℂ) :
    thresholdHomeomorph c k hc hk z = thresholdMap c k z := rfl

@[simp]
theorem thresholdHomeomorph_symm_apply (c k : ℝ) (hc : 0 < c) (hk : 0 < k)
    (z : ℂ) :
    (thresholdHomeomorph c k hc hk).symm z = thresholdMap c (1/k) z := rfl

theorem thresholdHomeomorph_fixed (c k : ℝ) (hc : 0 < c) (hk : 0 < k)
    {z : ℂ} (hz : ‖z‖ ≤ c) : thresholdHomeomorph c k hc hk z = z :=
  thresholdMap_fixed hc hz

theorem thresholdHomeomorph_outer_norm (c k : ℝ) (hc : 0 < c) (hk : 0 < k)
    {z : ℂ} (hz : c ≤ ‖z‖) :
    ‖thresholdHomeomorph c k hc hk z‖ = c + k * (‖z‖ - c) :=
  thresholdMap_outer_norm hc hk hz

theorem thresholdHomeomorph_zero (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    thresholdHomeomorph c k hc hk 0 = 0 := by
  rw [thresholdHomeomorph_apply]
  exact thresholdMap_zero c k hc

theorem thresholdHomeomorph_commutes_conj (c k : ℝ) (hc : 0 < c) (hk : 0 < k)
    (z : ℂ) :
    thresholdHomeomorph c k hc hk (star z) =
      star (thresholdHomeomorph c k hc hk z) := by
  rw [thresholdHomeomorph_apply, thresholdHomeomorph_apply]
  exact thresholdMap_commutes_conj c k z

/-- The frozen original target, with the homeomorphism constructed as output. -/
theorem radialThresholdTarget_holds : radialThresholdTarget := by
  unfold radialThresholdTarget
  intro c k hc hk
  refine ⟨thresholdHomeomorph c k hc hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact thresholdHomeomorph_apply c k hc hk z
  · intro z
    exact thresholdHomeomorph_symm_apply c k hc hk z
  · intro z hz
    exact thresholdHomeomorph_fixed c k hc hk hz
  · intro z hz
    exact thresholdHomeomorph_outer_norm c k hc hk hz
  · exact thresholdHomeomorph_zero c k hc hk
  · intro z
    exact thresholdHomeomorph_commutes_conj c k hc hk z

end Poincare4D.RadialThreshold
