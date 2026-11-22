import B7ARimRankAnalytic
import SSRimCharts

/-!
# VAA Wedge Analytic Obstruction

The `180°` parent half-plane `{q.1.im ≤ 0}` at a top-level seam maps under the `2/3`-power
rim chart `SSRimCharts.forwardNormal` + `SSLeafPow.pow23` into the `120°` convex wedge
`{0 ≤ y 0 ∧ 0 ≤ y 0 + √3 * y 2}`. Applying an invertible linear shear reduces this directly
to `B7A.not_injective_of_halfSpace_bounds`, ruling out any injective half-space derivative.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace Poincare4D.VAA

open SmoothStageLead SSRimCharts

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "H" => Set.ofPred (fun y : E => 0 ≤ y 0)

theorem neg_pi_div_four_le_arg_of_add_nonneg {u : ℂ} (hu : u ≠ 0)
    (hadd : 0 ≤ u.re + u.im) : -(Real.pi / 4) ≤ u.arg := by
  by_cases hi : 0 ≤ u.im
  · linarith [Complex.arg_nonneg_iff.mpr hi, Real.pi_pos]
  · push Not at hi
    have hre : 0 < u.re := by linarith
    let r : ℂ := Circle.exp (Real.pi / 4)
    have hr : r.arg = Real.pi / 4 :=
      Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hr0 : r ≠ 0 := by simp [r, Circle.coe_exp, Complex.exp_ne_zero]
    have ha : (u * r).arg = u.arg + Real.pi / 4 := by
      rw [(Complex.arg_mul_eq_add_arg_iff hu hr0).mpr ?_, hr]
      rw [hr]
      have harg_neg : u.arg < 0 := Complex.arg_neg_iff.mpr hi
      have harg_gt : -(Real.pi / 2) < u.arg :=
        (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have him : 0 ≤ (u * r).im := by
      change 0 ≤ (u * (Circle.exp (Real.pi / 4) : ℂ)).im
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
      simp [Complex.mul_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have : u.re * (Real.sqrt 2 / 2) + u.im * (Real.sqrt 2 / 2) =
          (u.re + u.im) * (Real.sqrt 2 / 2) := by ring
      rw [this]
      exact mul_nonneg hadd (by positivity)
    have h0 : 0 ≤ (u * r).arg := Complex.arg_nonneg_iff.mpr him
    linarith

theorem pow23_wedge_of_im_nonpos {δ : ℝ} {q : GlobalSelfPlumbing.Ambient}
    (hs : forwardNormal δ q ∈ SSLeafPow.sector) (him : q.1.im ≤ 0) :
    0 ≤ (SSLeafPow.pow23 (forwardNormal δ q)).re ∧
      0 ≤ (SSLeafPow.pow23 (forwardNormal δ q)).re +
        Real.sqrt 3 * (SSLeafPow.pow23 (forwardNormal δ q)).im := by
  refine ⟨SSLeafPow.pow23_mem hs, ?_⟩
  let u := forwardNormal δ q
  let w := SSLeafPow.pow23 u
  by_cases hu : u = 0
  · change 0 ≤ w.re + Real.sqrt 3 * w.im
    simp [w, hu, SSLeafPow.pow23]
  · have hadd : 0 ≤ u.re + u.im := by
      change 0 ≤ (rotateNormal _).re + (rotateNormal _).im
      rw [rotateNormal_re, rotateNormal_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have : -(‖q.2‖ - δ + q.1.im) * (Real.sqrt 2 / 2) +
          (‖q.2‖ - δ - q.1.im) * (Real.sqrt 2 / 2) = (-2 * q.1.im) * (Real.sqrt 2 / 2) := by ring
      rw [this]
      exact mul_nonneg (by linarith) (by positivity)
    have hu_lo : -(Real.pi / 4) ≤ u.arg := neg_pi_div_four_le_arg_of_add_nonneg hu hadd
    have hu_hi : u.arg ≤ 3 * Real.pi / 4 := by
      rcases hs with h0 | h
      · exact (hu h0).elim
      · exact (abs_le.mp h).2
    have hw_arg : w.arg = u.arg * (2 / 3 : ℝ) := SSLeafPow.arg_pow23 hs
    have hw_lo : -(Real.pi / 6) ≤ w.arg := by linarith
    have hw_hi : w.arg ≤ Real.pi / 2 := by linarith
    have hw_re : w.re = ‖w‖ * Real.cos w.arg := (Complex.norm_mul_cos_arg w).symm
    have hw_im : w.im = ‖w‖ * Real.sin w.arg := (Complex.norm_mul_sin_arg w).symm
    have hsin_eq : Real.cos w.arg + Real.sqrt 3 * Real.sin w.arg =
        2 * Real.sin (w.arg + Real.pi / 6) := by
      rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
      ring
    rw [hw_re, hw_im]
    have hfac : ‖w‖ * Real.cos w.arg + Real.sqrt 3 * (‖w‖ * Real.sin w.arg) =
        2 * ‖w‖ * Real.sin (w.arg + Real.pi / 6) := by
      calc
        ‖w‖ * Real.cos w.arg + Real.sqrt 3 * (‖w‖ * Real.sin w.arg)
            = ‖w‖ * (Real.cos w.arg + Real.sqrt 3 * Real.sin w.arg) := by ring
        _ = ‖w‖ * (2 * Real.sin (w.arg + Real.pi / 6)) := by rw [hsin_eq]
        _ = 2 * ‖w‖ * Real.sin (w.arg + Real.pi / 6) := by ring
    rw [hfac]
    exact mul_nonneg (by positivity)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))

/-- Invertible shear turning `{0 ≤ y 0 ∧ 0 ≤ y 0 + √3 * y 2}` into `{0 ≤ y' 0 ∧ y' 2 ≤ 0}`. -/
def wedgeShear : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, -(y 0 + Real.sqrt 3 * y 2), y 3]
      map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r a => by ext i; fin_cases i <;> (simp; try ring) }

theorem wedgeShear_injective : Function.Injective wedgeShear := by
  intro a b h
  have h0 : a 0 = b 0 := by simpa [wedgeShear] using congrArg (fun v : E => v 0) h
  have h1 : a 1 = b 1 := by simpa [wedgeShear] using congrArg (fun v : E => v 1) h
  have h2 : -(a 0 + Real.sqrt 3 * a 2) = -(b 0 + Real.sqrt 3 * b 2) := by
    simpa [wedgeShear] using congrArg (fun v : E => v 2) h
  have h3 : a 3 = b 3 := by simpa [wedgeShear] using congrArg (fun v : E => v 3) h
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have ha2 : a 2 = b 2 := mul_left_cancel₀ hs3 (by linarith)
  ext i; fin_cases i <;> assumption

theorem not_injective_of_halfSpace_wedge {x : E} (hx : x ∈ H)
    {F : E → E} {L : E →L[ℝ] E} (hF : HasFDerivWithinAt F L H x)
    (h₀ : F x 0 = 0) (h₂ : F x 2 = 0)
    (hb : ∀ᶠ z in 𝓝[H] x, 0 ≤ F z 0 ∧ 0 ≤ F z 0 + Real.sqrt 3 * F z 2) :
    ¬ Function.Injective L := by
  intro hLi
  have hcomp : HasFDerivWithinAt (fun z => wedgeShear (F z)) (wedgeShear.comp L) H x :=
    wedgeShear.hasFDerivAt.comp_hasFDerivWithinAt x hF
  have h0' : wedgeShear (F x) 0 = 0 := by simpa [wedgeShear] using h₀
  have h2' : wedgeShear (F x) 2 = 0 := by simp [wedgeShear, h₀, h₂]
  have hb' : ∀ᶠ z in 𝓝[H] x, 0 ≤ wedgeShear (F z) 0 ∧ wedgeShear (F z) 2 ≤ 0 :=
    hb.mono fun z hz => ⟨by simpa [wedgeShear] using hz.1, by simp [wedgeShear]; linarith [hz.2]⟩
  exact B7A.not_injective_of_halfSpace_bounds hx hcomp h0' h2' hb'
    (wedgeShear_injective.comp hLi)

end Poincare4D.VAA
