import CompactConeAlgebra

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge PositiveRadialCompactCollar
variable {m : ℕ}

theorem scaleForward_eq_raw_factor (C : Config) (s : unitInterval) (w : Cone m)
    (hw : w≠0) (hrect : w∈rectangle C.r₀ C.h) :
    scaleForward C s w=factor C.r₀ C.h C.r₁ s w := by
  have hin : (radius w:ℝ)≤(parameters C w).a :=
    (radius_le_rayRadius_iff C.r₀ C.h C.r₀_pos C.h_pos w).mpr hrect
  change radial ((parameters C w).interpolate s) (radius w)/(radius w:ℝ)=_
  rw [radial,ite_eq_left (show (radius w:ℝ)≤((parameters C w).interpolate s).a from hin)]
  change (interpolatedRadius (parameters C w) s/rayRadius C.r₀ C.h w)*(radius w:ℝ)/
    (radius w:ℝ)=(1-(s:ℝ))+(s:ℝ)*alpha C.r₀ C.h C.r₁ w
  simp only [interpolatedRadius,parameters_a,parameters_b,
    rayRadius,alpha,ite_eq_right hw,coe_radius]
  have hρ := (Real.sqrt_pos.2 (energy_pos w hw)).ne'
  have hB := (gauge_pos C.r₀ C.h C.r₀_pos C.h_pos w hw).ne'
  field_simp

/-- On the WHOLE original rectangle, at every time, compactification agrees
with the already proved raw family. This is the exact cap-gluing consumer. -/
theorem compactForward_eq_raw_on_rectangle (C : Config) (s : unitInterval) (w : Cone m)
    (hrect : w∈rectangle C.r₀ C.h) :
    compactForward C s w=forward C.r₀ C.h C.r₁ s w := by
  by_cases hw : w=0
  · simp [hw]
  · unfold compactForward forward
    rw [scaleForward_eq_raw_factor C s w hw hrect]

theorem compactBackward_eq_raw_when_preimage_in_rectangle (C : Config)
    (s : unitInterval) (w : Cone m)
    (hrect : backward C.r₀ C.h C.r₁ s w∈rectangle C.r₀ C.h) :
    compactBackward C s w=backward C.r₀ C.h C.r₁ s w := by
  have heq : compactForward C s (backward C.r₀ C.h C.r₁ s w)=w := by
    rw [compactForward_eq_raw_on_rectangle C s _ hrect,
      forward_backward C.r₀ C.h C.r₁ C.r₀_pos C.h_pos C.r₁_pos]
  calc
    compactBackward C s w = compactBackward C s
        (compactForward C s (backward C.r₀ C.h C.r₁ s w)) := congrArg _ heq.symm
    _ = backward C.r₀ C.h C.r₁ s w := compactBackward_forward C s _

end Poincare4D.PositiveConeCompactCollar
