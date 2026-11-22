import B2CZeroOneLiteralHeight
noncomputable section
set_option autoImplicit false
open Set Metric Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
namespace Poincare4D.B2S.HalfBirth
open Poincare4D.B2S ZeroOne
theorem axis_mem_supported_height {V : Set E5} (L : ZeroOne.LiteralSupportedHeight V) {t : ℝ}
    (ht : t ∈ Icc (-L.r) L.r) : axis t ∈ L.K := by
  obtain ⟨O, _, hO, hb⟩ := L.core
  by_contra h
  have hzero : L.bump (axis t) = 0 := L.support h
  have hone : L.bump (axis t) = 1 := hb (hO (mem_image_of_mem axis ht))
  exact zero_ne_one (hzero.symm.trans hone)
theorem half_birth_height_bound {δ : ℝ} (L : ZeroOne.LiteralSupportedHeight (ball (0 : E5) δ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : E5} (hx : x ∈ ball (0 : E5) δ) :
    |L.h x| ≤ 8 * δ := by
  have hx' : ‖x‖ < δ := by simpa only [mem_ball, dist_zero_right] using hx
  have hcoord (i : Fin 5) : |x i| ≤ δ :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx'.le
  have haxis : ‖axis L.r‖ < δ := by
    simpa only [mem_ball, dist_zero_right] using
      L.inside (axis_mem_supported_height L ⟨by linarith [L.positive], le_rfl⟩)
  have hr : L.r ≤ δ := by
    have h := norm_le_pi_norm (axis L.r) (0 : Fin 5)
    simpa [axis, Real.norm_eq_abs, abs_of_pos L.positive] using h.trans haxis.le
  have hsquare (i : Fin 5) : (x i)^2 ≤ δ := by
    calc
      (x i)^2 = |x i| * |x i| := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]; ring
      _ ≤ 1 * δ := mul_le_mul ((hcoord i).trans hδ1) (hcoord i) (abs_nonneg _) zero_le_one
      _ = δ := one_mul _
  have hcubic : |x 0 ^ 3| ≤ δ := by
    rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      x 0 ^ 2 * |x 0| ≤ δ * 1 :=
        mul_le_mul (hsquare 0) ((hcoord 0).trans hδ1) (abs_nonneg _) hδ.le
      _ = δ := mul_one _
  have hrsq : L.r^2 ≤ δ := by
    simpa only [pow_two, one_mul] using mul_le_mul (hr.trans hδ1) hr L.positive.le zero_le_one
  have hlinear : |3 * L.r^2 * x 0| ≤ 3 * δ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * L.r^2)]
    calc
      3 * L.r^2 * |x 0| ≤ 3 * δ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrsq (by norm_num)) ((hcoord 0).trans hδ1)
          (abs_nonneg _) (by positivity)
      _ = 3 * δ := mul_one _
  have hb : |ZeroOne.birth (3 * L.r^2) x| ≤ 8 * δ := by
    rw [abs_le, ZeroOne.birth]
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hcubic
    obtain ⟨hl₁, hl₂⟩ := abs_le.mp hlinear
    constructor <;> linarith [hsquare 1, hsquare 2, hsquare 3, hsquare 4,
      sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbump := L.bump_range x
  have hβ : 0 ≤ L.bump x := hbump.1
  have hβ' : 0 ≤ 1 - L.bump x := sub_nonneg.mpr hbump.2
  rw [L.formula, show x 0 + L.bump x * (ZeroOne.birth (3 * L.r^2) x - x 0) =
    (1 - L.bump x) * x 0 + L.bump x * ZeroOne.birth (3 * L.r^2) x by ring]
  calc
    _ ≤ |(1 - L.bump x) * x 0| + |L.bump x * ZeroOne.birth (3 * L.r^2) x| := abs_add_le _ _
    _ = (1 - L.bump x) * |x 0| + L.bump x * |ZeroOne.birth (3 * L.r^2) x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ', abs_of_nonneg hβ]
    _ ≤ (1 - L.bump x) * (8 * δ) + L.bump x * (8 * δ) :=
      add_le_add (mul_le_mul_of_nonneg_left ((hcoord 0).trans (by linarith)) hβ')
        (mul_le_mul_of_nonneg_left hb hβ)
    _ = 8 * δ := by ring

end Poincare4D.B2S.HalfBirth
