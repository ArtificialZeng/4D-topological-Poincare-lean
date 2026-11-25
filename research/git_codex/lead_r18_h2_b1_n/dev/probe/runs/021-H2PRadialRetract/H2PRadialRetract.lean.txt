import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Continuous radial retraction of `closedBall y0 r \ {q0}` onto `sphere y0 r`
fixing `sphere y0 r` pointwise, for any `q0 ∈ ball y0 r` in `EuclideanSpace ℝ (Fin 5)`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped RealInnerProductSpace

namespace Poincare4D.H2N

abbrev E5G := EuclideanSpace ℝ (Fin 5)

/-- Continuous radial retraction of `closedBall y0 r \ {q0}` onto `sphere y0 r`,
fixing `sphere y0 r` pointwise, for any `q0 ∈ ball y0 r`. -/
def ballRadialRetract (y0 q0 : E5G) {r : ℝ} (_hq : q0 ∈ Metric.ball y0 r) (y : E5G) : E5G :=
  let u := q0 - y0
  let v := y - q0
  let a := ‖v‖ ^ 2
  let b := ⟪u, v⟫
  let c := r ^ 2 - ‖u‖ ^ 2
  q0 + ((-b + Real.sqrt (b ^ 2 + a * c)) / a) • v

theorem ballRadialRetract_mem_sphere (y0 q0 : E5G) {r : ℝ} (hq : q0 ∈ Metric.ball y0 r)
    {y : E5G} (hy : y ≠ q0) :
    ballRadialRetract y0 q0 hq y ∈ Metric.sphere y0 r := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hq
  have hu_lt : ‖q0 - y0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hv0 : ‖y - q0‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have ha : 0 < ‖y - q0‖ ^ 2 := by positivity
  have hc : 0 < r ^ 2 - ‖q0 - y0‖ ^ 2 := by nlinarith [norm_nonneg (q0 - y0)]
  set u := q0 - y0; set v := y - q0; set a := ‖v‖ ^ 2; set b := ⟪u, v⟫; set c := r ^ 2 - ‖u‖ ^ 2
  set t := (-b + Real.sqrt (b ^ 2 + a * c)) / a
  have hdisc : 0 ≤ b ^ 2 + a * c := by positivity
  have hquad : a * t ^ 2 + 2 * b * t - c = 0 := by
    dsimp only [t]; field_simp [ha.ne']
    have hsq : Real.sqrt (b ^ 2 + a * c) ^ 2 = b ^ 2 + a * c := Real.sq_sqrt hdisc
    nlinarith
  rw [Metric.mem_sphere, dist_eq_norm]
  have hnorm_sq : ‖ballRadialRetract y0 q0 hq y - y0‖ ^ 2 = r ^ 2 := by
    have heq : ballRadialRetract y0 q0 hq y - y0 = u + t • v := by dsimp [ballRadialRetract, u, v, t]; abel
    rw [heq, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖u‖ ^ 2 + 2 * (t * b) + t ^ 2 * a = r ^ 2
    linarith
  nlinarith [norm_nonneg (ballRadialRetract y0 q0 hq y - y0), hr]

theorem ballRadialRetract_fixes_sphere (y0 q0 : E5G) {r : ℝ} (hq : q0 ∈ Metric.ball y0 r)
    {y : E5G} (hy : y ∈ Metric.sphere y0 r) :
    ballRadialRetract y0 q0 hq y = y := by
  have hu_lt : ‖q0 - y0‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hy_eq : ‖y - y0‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
  have hne : y ≠ q0 := fun h => by subst h; linarith
  have ha : 0 < ‖y - q0‖ ^ 2 := by positivity [norm_ne_zero_iff.2 (sub_ne_zero.2 hne)]
  set u := q0 - y0; set v := y - q0; set a := ‖v‖ ^ 2; set b := ⟪u, v⟫; set c := r ^ 2 - ‖u‖ ^ 2
  have hrel : ‖u‖ ^ 2 + 2 * b + a = r ^ 2 := by
    have : u + v = y - y0 := by dsimp [u, v]; abel
    have hsq := norm_add_sq_real u v
    rw [this, hy_eq] at hsq; linarith
  have hba : 0 ≤ b + a := by nlinarith [norm_nonneg u]
  have hsq : b ^ 2 + a * c = (b + a) ^ 2 := by
    have hc_eq : c = 2 * b + a := by dsimp [c]; linarith
    rw [hc_eq]; ring
  have ht1 : (-b + Real.sqrt (b ^ 2 + a * c)) / a = 1 := by
    rw [hsq, Real.sqrt_sq hba, show -b + (b + a) = a by ring, div_self ha.ne']
  change q0 + ((-b + Real.sqrt (b ^ 2 + a * c)) / a) • v = y
  rw [ht1, one_smul]; dsimp [v]; abel

theorem ballRadialRetract_continuousOn (y0 q0 : E5G) {r : ℝ} (hq : q0 ∈ Metric.ball y0 r) :
    ContinuousOn (ballRadialRetract y0 q0 hq) ({q0}ᶜ) := by
  intro y hy
  have hv : ContinuousAt (fun z : E5G => z - q0) y := (continuous_id.sub continuous_const).continuousAt
  have ha : ContinuousAt (fun z : E5G => ‖z - q0‖ ^ 2) y := (hv.norm.pow 2)
  have hb : ContinuousAt (fun z : E5G => ⟪q0 - y0, z - q0⟫) y := continuousAt_const.inner hv
  have ha0 : ‖y - q0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
  have ht : ContinuousAt (fun z : E5G =>
      (-⟪q0 - y0, z - q0⟫ + Real.sqrt (⟪q0 - y0, z - q0⟫ ^ 2 + ‖z - q0‖ ^ 2 * (r ^ 2 - ‖q0 - y0‖ ^ 2))) /
        ‖z - q0‖ ^ 2) y :=
    ((hb.neg.add (Real.continuous_sqrt.continuousAt.comp ((hb.pow 2).add (ha.mul continuousAt_const)))).div ha ha0)
  exact (continuousAt_const.add (ht.smul hv)).continuousWithinAt

end Poincare4D.H2N
