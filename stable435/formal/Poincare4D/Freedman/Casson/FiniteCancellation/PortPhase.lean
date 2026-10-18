import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorSeifertSurface
import Poincare4D.GlobalPlumbingBoundarySeam

/-! The actual outside-page phase extended over the entire open port annulus
by an explicit radial projection. This is the phase used by the closed-port
ambient-chart construction, with both signs and both ports retained. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonPortCharts
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingBoundarySeam
open CoreFramedTubeBridge GeneratorOutsideSurface

theorem annulus_norm_pos (x : baseAnnulus) : 0 < ‖(x : Plane)‖ := by
  have h := x.property.1
  norm_num [portRadius, width] at h
  linarith

def radialFactor (x : baseAnnulus) : ℝ := max portRadius ‖(x : Plane)‖ / ‖(x : Plane)‖

theorem radialFactor_pos (x : baseAnnulus) : 0 < radialFactor x :=
  div_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < portRadius) (le_max_left _ _))
    (annulus_norm_pos x)

def radialProjection (x : baseAnnulus) : Plane := radialFactor x • (x : Plane)

theorem continuous_radialProjection : Continuous radialProjection := by
  have h : Continuous radialFactor :=
    (continuous_const.max continuous_subtype_val.norm).div
      continuous_subtype_val.norm (fun x => (annulus_norm_pos x).ne')
  exact h.smul continuous_subtype_val

theorem norm_radialProjection (x : baseAnnulus) :
    ‖radialProjection x‖ = max portRadius ‖(x : Plane)‖ := by
  rw [radialProjection, norm_smul, Real.norm_of_nonneg (radialFactor_pos x).le,
    radialFactor, div_mul_cancel₀ _ (annulus_norm_pos x).ne']

theorem radialProjection_high (x : baseAnnulus) (hx : portRadius ≤ ‖(x : Plane)‖) :
    radialProjection x = (x : Plane) := by
  rw [radialProjection, radialFactor, max_eq_right hx,
    div_self (annulus_norm_pos x).ne', one_smul]

theorem radialProjection_mem (x : baseAnnulus) : radialProjection x ∈ baseAnnulus := by
  change portRadius - width < ‖radialProjection x‖ ∧
    ‖radialProjection x‖ < portRadius + width
  rw [norm_radialProjection]
  constructor
  · exact lt_of_lt_of_le (by norm_num [width]) (le_max_left _ _)
  · exact max_lt (by norm_num [width]) x.property.2

private def projectedSource (x : baseAnnulus) : Source :=
  ⟨(radialProjection x, (normalRadius : Plane)),
    (radialProjection_mem x).1, (radialProjection_mem x).2, by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ normalRadius)]⟩

private theorem projectedSource_high (x : baseAnnulus) : projectedSource x ∈ highPiece := by
  change portRadius ≤ ‖radialProjection x‖
  rw [norm_radialProjection]
  exact le_max_left _ _

def projectedOutside (b : Bool) : C(baseAnnulus, outsideBase) where
  toFun x := ⟨center b + radialProjection x,
    outsideBase_mem b ⟨projectedSource x, projectedSource_high x⟩⟩
  continuous_toFun := (continuous_const.add continuous_radialProjection).subtype_mk _

def seamPhase (negative b : Bool) : C(baseAnnulus, Circle) :=
  (surfacePhase negative).comp (projectedOutside b)

theorem seamPhase_high (negative b : Bool) (x : baseAnnulus)
    (hx : portRadius ≤ ‖(x : Plane)‖) (z : outsideBase)
    (hz : (z : Plane) = center b + (x : Plane)) :
    seamPhase negative b x = surfacePhase negative z := by
  apply congrArg (surfacePhase negative)
  apply Subtype.ext
  change center b + radialProjection x = (z : Plane)
  rw [radialProjection_high x hx, hz]

theorem phase_radialProjection (x : baseAnnulus) :
    FramingInvariant.phase (radialProjection x)
      (norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < portRadius)
        (by rw [norm_radialProjection]; exact le_max_left _ _)).ne') =
    FramingInvariant.phase (x : Plane) (norm_ne_zero_iff.mp (annulus_norm_pos x).ne') := by
  apply Subtype.ext
  change radialProjection x / (‖radialProjection x‖ : Plane) =
    (x : Plane) / (‖(x : Plane)‖ : Plane)
  rw [radialProjection, norm_smul, Real.norm_of_nonneg (radialFactor_pos x).le,
    Complex.real_smul, Complex.ofReal_mul]
  have ha : (radialFactor x : Plane) ≠ 0 := by
    exact_mod_cast (radialFactor_pos x).ne'
  field_simp

theorem seamPhase_low (negative b : Bool) (x : baseAnnulus)
    (hx : ‖(x : Plane)‖ ≤ portRadius) :
    seamPhase negative b x = Circle.exp (BoundaryPeriodicLocal.phaseConstant negative) *
      (if negative then FramingInvariant.phase (x : Plane)
          (norm_ne_zero_iff.mp (annulus_norm_pos x).ne')
        else (FramingInvariant.phase (x : Plane)
          (norm_ne_zero_iff.mp (annulus_norm_pos x).ne'))⁻¹) := by
  let z : sphere (center b) portRadius := ⟨center b + radialProjection x, by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_radialProjection, max_eq_left hx]⟩
  have hp : projectedOutside b x = portBase b z := rfl
  change surfacePhase negative (projectedOutside b x) = _
  rw [hp, surfacePhase_port]
  change Circle.exp (BoundaryPeriodicLocal.phaseConstant negative) *
    (if negative then FramingInvariant.phase (center b + radialProjection x - center b) _
      else (FramingInvariant.phase (center b + radialProjection x - center b) _)⁻¹) = _
  simp only [add_sub_cancel_left, phase_radialProjection]

end Poincare4D.CassonPortCharts
