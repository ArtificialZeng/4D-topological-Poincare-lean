import ActualBoundaryPsiWindowBand
import ActualBoundaryPsiSigmaPage
import ActualBoundaryPsiTorusChartSurf

/-!
# E2.7e: the forced band value in torus coordinates

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md`. On the floor band the source coface `(u, z)`
(`‖z‖ = 2`, `vR θF ≤ u ≤ π - vL θF`) must go to the target coface `target s true rN (u, z)`. In tube-chart parameters
this is `bandPar (u, z) = (2π - u, e^{-2iu} gaugeNormal rN z)` (gauge `rL = true`: `σ = -u`, the zero-framed twist
`e^{2iσ}`).

* `bandPar_mem`: these parameters are floor band parameters (`Bpar`): `2π - u ∈ [sI, sIII]` exactly when `u` is in the
  source floor band range.
* **`bandChart_bandPar`**: for the gauge `rN = s`, the band chart value is
  `(bandX (2π - u), loopOf z + ν_C u/π)`, with `ν_C = 1` for `s = true` and `-1` for `s = false`.
  So the loop angle of the source coface is the torus height, up to the forced shear `ν_C u/π`.

Not claimed: the identification of target points with window coordinates (CP2), the chart `A`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

/-- The sign of the forced shear. -/
def nuC : ℝ := if s then 1 else -1

/-- The tube-chart parameters of the target coface at `(u, z)`, gauge `(rL, rN) = (true, rN)`. -/
def bandPar (rN : Bool) (z : closedBall (0 : ℂ) 2) (u : ℝ) : ℝ × ℂ :=
  (2 * Real.pi - u, Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) * gaugeNormal rN z)

theorem band_range_iff {u : ℝ} : (vR thF ≤ u ∧ u ≤ Real.pi - vL thF) ↔
    (TorusCore.sI ≤ 2 * Real.pi - u ∧ 2 * Real.pi - u ≤ TorusCore.sIII) := by
  unfold vR vL TorusCore.sI TorusCore.sIII
  rw [thF_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem bandPar_mem (rN : Bool) {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) {u : ℝ} (h1 : vR thF ≤ u)
    (h2 : u ≤ Real.pi - vL thF) : bandPar rN z u ∈ TorusCore.Bpar := by
  obtain ⟨h1', h2'⟩ := band_range_iff.mp ⟨h1, h2⟩
  refine ⟨h1', h2', ?_⟩
  show ‖Complex.exp _ * gaugeNormal rN z‖ = 2
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_gaugeNormal, hz]

/-- The circle point of a loop angle. -/
theorem homeomorphCircle_coe (t : ℝ) :
    ((AddCircle.homeomorphCircle one_ne_zero ((t : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 2
  push_cast; ring

theorem loopOf_coe {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) :
    ∃ t : ℝ, loopOf z hz = (t : AddCircle (1 : ℝ)) ∧
      (z : ℂ) = 2 * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (loopOf z hz)
  refine ⟨t, ht.symm, ?_⟩
  have h := homeomorphCircle_loopOf z hz
  rw [← ht] at h
  change ((AddCircle.homeomorphCircle one_ne_zero ((t : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _ at h
  rw [homeomorphCircle_coe] at h
  have : (z : ℂ) = 2 * ((1 / 2 : ℝ) • (z : ℂ)) := by rw [Complex.real_smul]; push_cast; ring
  rw [this, ← h]

theorem angCls_two_exp (α : ℝ) :
    TorusCore.angCls (2 * Complex.exp ((α : ℂ) * Complex.I)) = ((-α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  have := TorusCore.angCls_exp α (by norm_num : (0 : ℝ) < 2)
  simpa using this

/-- **The forced band value.** For the gauge `rN = s`, the band chart of the target coface is
`(bandX (2π - u), loopOf z + ν_C u/π)`. -/
theorem bandChart_bandPar {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) (u : ℝ) :
    TorusCore.bandChart (xor s true) (bandPar s z u) =
      (((TorusCore.bandX (2 * Real.pi - u) : ℝ) : AddCircle (1 : ℝ)),
        loopOf z hz + ((nuC s * u / Real.pi : ℝ) : AddCircle (1 : ℝ))) := by
  obtain ⟨t, ht, hzt⟩ := loopOf_coe hz
  rw [ht]
  refine Prod.ext rfl ?_
  show TorusCore.angCls (TorusCore.bconj (xor s true) (Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) *
    gaugeNormal s z)) = _
  have hp := Real.pi_pos
  cases s
  · -- `s = false`: no gauge conjugation, base conjugation on
    simp only [gaugeNormal, Bool.false_eq_true, ↓reduceIte, Bool.false_bne, TorusCore.bconj, nuC]
    rw [hzt, show Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) * (2 * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) *
        Complex.I)) = 2 * Complex.exp ((((-2) * u + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
      rw [show (((-2) * u + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I = (((-2) * u : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]; ring]
    rw [map_mul, show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat _ 2, ← Complex.exp_conj]
    rw [show (starRingEnd ℂ) ((((-2) * u + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      (((2 * u - 2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring]
    rw [angCls_two_exp, ← AddCircle.coe_add]
    congr 1; field_simp; ring
  · -- `s = true`: gauge conjugation on, no base conjugation
    simp only [gaugeNormal, ↓reduceIte, Bool.true_bne, Bool.not_true, TorusCore.bconj, Bool.false_eq_true, nuC]
    rw [hzt, map_mul, show (starRingEnd ℂ) (2 : ℂ) = 2 from map_ofNat _ 2, ← Complex.exp_conj]
    rw [show (starRingEnd ℂ) (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      (((-(2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring]
    rw [show Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) * (2 * Complex.exp ((((-(2 * Real.pi * t)) : ℝ) : ℂ) *
        Complex.I)) = 2 * Complex.exp ((((-2) * u - 2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
      rw [show (((-2) * u - 2 * Real.pi * t : ℝ) : ℂ) * Complex.I = (((-2) * u : ℝ) : ℂ) * Complex.I +
        (((-(2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]; ring]
    rw [angCls_two_exp, ← AddCircle.coe_add]
    congr 1; field_simp; ring

end Poincare4D.ActualBoundaryPsi
