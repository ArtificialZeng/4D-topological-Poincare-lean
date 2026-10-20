import ActualBoundaryPsiWindowCols
import ActualBoundaryPsiSlabMap

/-!
# E2.6d: the window columns over the band are the forced coface points

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SIGMA-SOURCE-DESIGN.md`. In the small filled source (radius `ρ`):

* **`windowCol_zero_band`**: for `vR θF ≤ u ≤ π - vL θF` the bottom of the window column over the strip point
  `ρ cos u` is the small tube point `(z, ρ e^{iu})` (the floor band, upper half of the tube);
* **`windowCol_one_band`**: if `τ p = pageChart (z, ρ cos u)` with `π - vL θC ≤ u ≤ 2π + vR θC`, the top of the window
  column over `p` is `(z, ρ e^{iu})` (the ceiling band, lower half of the tube);
* **`tubeAt_seam`**: in the small filled space every small tube point `(z, ρ e^{iu})` IS the normalized coface cell
  `(homeomorphCircle z, ρ e^{iu})`; so (**`tubeAt_eq_coface`**) the small tube point `(loopOf z, ρ e^{iu})` IS the small
  normalized source coface `smallSourceCoface (u, z)`, `‖z‖ = 2`.
* **`windowCol_zero_coface`, `windowCol_one_coface`**: the bottom (top) of the window column over the floor (ceiling)
  band point is the small source coface at `(u, z)`.

So on the band the window columns realize the source coface exactly, at the SAME parameter `(u, z)`: the floor band
for `u ∈ [vR θF, π - vL θF]`, the ceiling band (after `τ`) for `u ∈ [π - vL θC, 2π + vR θC]`.

Not claimed: the source chart, `Λ_n`, the isotopy, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

/-- The strip coordinate `ρ cos u` of the meridian angle `u`. -/
def bandStrip (u : ℝ) : Strip s :=
  ⟨rho s * Real.cos u, by
    have hr := rho_pos s
    have hc := Real.abs_cos_le_one u
    have : |rho s * Real.cos u| ≤ rho s := by
      rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg (Real.cos u)]
    exact abs_lt.mp (lt_of_le_of_lt this (by unfold rhoTwo; linarith))⟩

theorem circle_exp_eq (u : ℝ) : ((Circle.exp u : Circle) : ℂ) = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem sqrt_rho_cos {u : ℝ} (hs : 0 ≤ Real.sin u) :
    Real.sqrt (rho s ^ 2 - (rho s * Real.cos u) ^ 2) = rho s * Real.sin u := by
  have h := Real.sin_sq_add_cos_sq u
  rw [show rho s ^ 2 - (rho s * Real.cos u) ^ 2 = (rho s * Real.sin u) ^ 2 by nlinarith,
    Real.sqrt_sq (mul_nonneg (rho_pos s).le hs)]

theorem neg_sqrt_rho_cos {u : ℝ} (hs : Real.sin u ≤ 0) :
    -Real.sqrt (rho s ^ 2 - (rho s * Real.cos u) ^ 2) = rho s * Real.sin u := by
  have h := Real.sin_sq_add_cos_sq u
  rw [show rho s ^ 2 - (rho s * Real.cos u) ^ 2 = (rho s * (-Real.sin u)) ^ 2 by nlinarith,
    Real.sqrt_sq (mul_nonneg (rho_pos s).le (by linarith))]
  ring

theorem vR_thF_mem : 0 ≤ vR thF ∧ vR thF ≤ Real.pi := by
  unfold vR; rw [thF_eq]; constructor <;> linarith [Real.two_le_pi]

theorem vL_thF_mem : 0 ≤ vL thF ∧ vL thF ≤ Real.pi := by
  unfold vL; rw [thF_eq]; constructor <;> linarith [Real.two_le_pi]

/-- **The floor over the band is the upper half of the small tube.** -/
theorem windowCol_zero_band (z : loopCircle) {u : ℝ} (h1 : vR thF ≤ u) (h2 : u ≤ Real.pi - vL thF) :
    windowCol s (pageChart s (z, bandStrip s u), 0) =
      tubeAt s z ((rho s : ℂ) * (Circle.exp u : ℂ)) (norm_rho_circle s u) := by
  have hR := vR_thF_mem
  have hL := vL_thF_mem
  have hu0 : 0 ≤ u := by linarith
  have hupi : u ≤ Real.pi := by linarith
  have he1 : eL s thF ≤ ((bandStrip s u : Strip s) : ℝ) := by
    show -(rho s * Real.cos (vL thF)) ≤ rho s * Real.cos u
    have : Real.cos (Real.pi - vL thF) ≤ Real.cos u :=
      Real.cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith) h2
    rw [show -(rho s * Real.cos (vL thF)) = rho s * Real.cos (Real.pi - vL thF) by rw [Real.cos_pi_sub]; ring]
    exact mul_le_mul_of_nonneg_left this (rho_pos s).le
  have he2 : ((bandStrip s u : Strip s) : ℝ) ≤ eR s thF := by
    show rho s * Real.cos u ≤ rho s * Real.cos (vR thF)
    exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hR.1 hupi h1) (rho_pos s).le
  rw [windowCol_zero, floorAt_tube s z _ he1 he2, pageChart_val_tubeAt]
  apply boundaryAction_tubeAt
  show (rho s : ℂ) * (Circle.exp u : ℂ) = ((rho s * Real.cos u : ℝ) : ℂ) + ((Real.sqrt (rho s ^ 2 - (rho s * Real.cos u) ^ 2) : ℝ) : ℂ) * Complex.I
  rw [sqrt_rho_cos s (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hupi), circle_exp_eq]
  push_cast; ring

theorem vR_thC_mem : -Real.pi ≤ vR thC ∧ vR thC ≤ 0 := by
  unfold vR; rw [thC_eq]; constructor <;> linarith [Real.two_le_pi]

theorem vL_thC_mem : -Real.pi ≤ vL thC ∧ vL thC ≤ 0 := by
  unfold vL; rw [thC_eq]; constructor <;> linarith [Real.two_le_pi]

/-- **The ceiling over the band is the lower half of the small tube.** -/
theorem windowCol_one_band {p : Page s} (z : loopCircle) {u : ℝ} (h1 : Real.pi - vL thC ≤ u)
    (h2 : u ≤ 2 * Real.pi + vR thC) (hτ : pageTau s p = pageChart s (z, bandStrip s u)) :
    windowCol s (p, 1) = tubeAt s z ((rho s : ℂ) * (Circle.exp u : ℂ)) (norm_rho_circle s u) := by
  have hR := vR_thC_mem
  have hL := vL_thC_mem
  have hupi : Real.pi ≤ u := by linarith
  have hu2 : u ≤ 2 * Real.pi := by linarith
  -- `cos u = cos (2π - u)` with `2π - u ∈ [0, π]`
  have hcos : Real.cos u = Real.cos (2 * Real.pi - u) := by rw [Real.cos_two_pi_sub]
  have he1 : eL s thC ≤ ((bandStrip s u : Strip s) : ℝ) := by
    show -(rho s * Real.cos (vL thC)) ≤ rho s * Real.cos u
    rw [show -(rho s * Real.cos (vL thC)) = rho s * Real.cos (Real.pi + vL thC) by
      rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring, hcos]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
      (rho_pos s).le
  have he2 : ((bandStrip s u : Strip s) : ℝ) ≤ eR s thC := by
    show rho s * Real.cos u ≤ rho s * Real.cos (vR thC)
    rw [hcos, show Real.cos (vR thC) = Real.cos (-vR thC) by rw [Real.cos_neg]]
    exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
      (rho_pos s).le
  rw [windowCol_one, hτ, ceilAt_tube s z _ he1 he2, pageChart_val_tubeAt]
  apply boundaryAction_tubeAt
  show (rho s : ℂ) * (Circle.exp u : ℂ) =
    ((rho s * Real.cos u : ℝ) : ℂ) + ((-Real.sqrt (rho s ^ 2 - (rho s * Real.cos u) ^ 2) : ℝ) : ℂ) * Complex.I
  have hsin : Real.sin u ≤ 0 := by
    rw [show u = (u - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ u - Real.pi by linarith) (show u - Real.pi ≤ Real.pi by linarith)]
  rw [neg_sqrt_rho_cos s hsin, circle_exp_eq]
  push_cast; ring

/-- **The small tube points are the normalized coface cells.** -/
theorem tubeAt_seam (z : loopCircle) (u : ℝ) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((tubeAt s z ((rho s : ℂ) * (Circle.exp u : ℂ)) (norm_rho_circle s u) :
          GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      adjunctionCell (GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        (⟨(AddCircle.homeomorphCircle one_ne_zero z : Circle), by simp⟩,
          ⟨rho s • ((Circle.exp u : Circle) : ℂ), rho_circle_mem s _⟩) := by
  change _ = adjunctionCell _ _ (GeneratorRadiusChange.handleAttach (rho s) (z, ⟨_, rho_circle_mem s _⟩))
  rw [adjunction_coherence]
  congr 1

/-- **The band seam**: the small tube point `(loopOf z, ρ e^{iu})` is the small normalized source coface at `(u, z)`. -/
theorem tubeAt_eq_coface (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) (u : ℝ) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((tubeAt s (loopOf z hz) ((rho s : ℂ) * (Circle.exp u : ℂ)) (norm_rho_circle s u) :
          GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      ((smallSourceCoface s (((u : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  rw [tubeAt_seam]
  show _ = normalizedCoface s (rho_pos s) (rho_protected s) _
  unfold normalizedCoface
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact homeomorphCircle_loopOf z hz
  · change rho s • ((Circle.exp u : Circle) : ℂ) = rho s • (((((u : ℝ) : Real.Angle)).toCircle : Circle) : ℂ)
    rw [Real.Angle.toCircle_coe]

/-- **The floor band column bottoms are the source coface** at the same parameter. -/
theorem windowCol_zero_coface (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) {u : ℝ} (h1 : vR thF ≤ u)
    (h2 : u ≤ Real.pi - vL thF) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s (pageChart s (loopOf z hz, bandStrip s u), 0) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
          GlobalSelfPlumbing.Space s) =
      ((smallSourceCoface s (((u : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  rw [windowCol_zero_band s (loopOf z hz) h1 h2, tubeAt_eq_coface]

/-- **The ceiling band column tops are the source coface** at the same parameter. -/
theorem windowCol_one_coface {p : Page s} (z : closedBall (0 : ℂ) 2) (hz : ‖(z : ℂ)‖ = 2) {u : ℝ}
    (h1 : Real.pi - vL thC ≤ u) (h2 : u ≤ 2 * Real.pi + vR thC)
    (hτ : pageTau s p = pageChart s (loopOf z hz, bandStrip s u)) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s (p, 1) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      ((smallSourceCoface s (((u : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  rw [windowCol_one_band s (loopOf z hz) h1 h2 hτ, tubeAt_eq_coface]

end Poincare4D.ActualBoundaryPsi
