import RelativeConnectedFinger
import ConnectedFingerStart

/-! The normalized relative finger never increases its base radius.
Consequently a modification supported inside a source disk cannot reach the
unchanged old core outside that disk through the actual free chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.NormalizedConnectedBounds
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos weight)

def factor (t : ℝ) (z : Plane) : ℝ :=
  (z.im ^ 2 + a - (t + a) * weight z) / (z.im ^ 2 + a)

theorem factor_bounds {t : ℝ} (ht : t ∈ Icc (-a) a) (z : Plane) :
    -1 ≤ factor t z ∧ factor t z ≤ 1 := by
  have hd : 0 < z.im ^ 2 + a := ConnectedFingerStart.denominator_pos a_pos z.im
  have hw0 := RelativeConnectedFinger.weight_nonneg z
  have hw1 := RelativeConnectedFinger.weight_le_one z
  have ht0 : 0 ≤ t + a := by linarith [ht.1]
  have hm0 : 0 ≤ (t + a) * weight z := mul_nonneg ht0 hw0
  have hm1 : (t + a) * weight z ≤ t + a := by nlinarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [ht.2, sq_nonneg z.im]
  · apply (div_le_iff₀ hd).mpr
    linarith

theorem base_formula (t : ℝ) (z : Plane) :
    ((ConnectedFingerStart.neighborhood a_pos).symm (RelativeConnectedFinger.map t z)).1 =
      (⟨z.re * factor t z, z.im⟩ : Plane) := by
  apply Complex.ext <;>
    simp [ConnectedFingerStart.neighborhood, ConnectedFingerStart.backward,
      RelativeConnectedFinger.map, factor, -Complex.ofReal_pow, mul_div_assoc]

theorem base_norm_le {t : ℝ} (ht : t ∈ Icc (-a) a) (z : Plane) :
    ‖((ConnectedFingerStart.neighborhood a_pos).symm (RelativeConnectedFinger.map t z)).1‖ ≤
      ‖z‖ := by
  rw [base_formula, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  have hf : |factor t z| ≤ 1 := abs_le.mpr (factor_bounds ht z)
  have hh : |z.re * factor t z| ≤ |z.re| := by
    rw [abs_mul]
    nlinarith [abs_nonneg z.re]
  have hs : (z.re * factor t z) ^ 2 ≤ z.re ^ 2 := sq_le_sq.mpr hh
  exact add_le_add hs le_rfl

theorem scaled_base_norm_le {t : ℝ} (ht : t ∈ Icc (-a) a)
    (c : ℝ) (hc : 0 ≤ c) (z : Plane) :
    ‖(c • (ConnectedFingerStart.neighborhood a_pos).symm
      (RelativeConnectedFinger.map t z)).1‖ ≤ c * ‖z‖ := by
  change ‖c • ((ConnectedFingerStart.neighborhood a_pos).symm
    (RelativeConnectedFinger.map t z)).1‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (base_norm_le ht z) hc

end Poincare4D.CoreReembedding.NormalizedConnectedBounds
