import ParametricPortSeamTarget
import FiberedCollapseMark
import ExteriorPortRays

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParametricPortSeamProof
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualParametricPortSeamNext (radialMark)
open ActualStageSpineRelativeCollapse (widePositiveChart originalOpenCoordinates widePositiveChart_restrict)
open ActualOriginalPortRay (NormalDirection seamNormal portRay_inner)

/-- `radialMark` scales the ORIGINAL normal vector by `t`, base unchanged. -/
theorem radialMark_normal {c : ℕ} (t : unitInterval) (a : FiniteKinkPorts.OuterTorus c) :
    ((radialMark t a).2 : Plane) = (t : ℝ) • (a.2 : Plane) := by
  change (1 - (1 - (t : ℝ))) • (a.2 : Plane) = _
  rw [sub_sub_cancel]

/-- The explicit attaching coordinates scale the ORIGINAL normal by `r / normalRadius` (definitional). -/
theorem torusCoordinates_normal (c : ℕ) (r : ℝ) (hr : 0 < r) (a : FiniteKinkPorts.OuterTorus c) :
    ((FiniteOuterCoordinates.torusCoordinates c r hr a).2 : Plane) = (r / normalRadius) • (a.2 : Plane) := rfl

section Parent
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- The parent seam direction: the unit normal direction of the explicit attaching point. -/
def seamDirection (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k)) : NormalDirection :=
  ⟨(ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ •
      ((FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) a).2 : Plane), by
    have hr0 := ExplicitFiniteGeneratorTubes.radius_pos sign k
    have ha' : ‖(a.2 : Plane)‖ = normalRadius := ha
    have hs : (ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ * (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) =
        normalRadius⁻¹ := by
      field_simp
    rw [mem_sphere_zero_iff_norm, torusCoordinates_normal, smul_smul, norm_smul, ha', Real.norm_eq_abs, hs,
      abs_of_pos (by norm_num : (0:ℝ) < normalRadius⁻¹), inv_mul_cancel₀ (by norm_num : (normalRadius:ℝ) ≠ 0)]⟩

theorem seamDirection_smul (k : Fin n) (a : FiniteKinkPorts.OuterTorus (count k))
    (ha : a ∈ FiniteCorrectedOuterMark.torusBoundary (count k)) (s : ℝ) :
    (ExplicitFiniteGeneratorTubes.radius sign k * s) • ((seamDirection sign count k a ha : NormalDirection) : Plane) =
      s • ((FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
        (ExplicitFiniteGeneratorTubes.radius_pos sign k) a).2 : Plane) := by
  change _ • ((ExplicitFiniteGeneratorTubes.radius sign k)⁻¹ • _) = _
  rw [smul_smul, mul_comm (ExplicitFiniteGeneratorTubes.radius sign k) s, mul_assoc,
    mul_inv_cancel₀ (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne', mul_one]

end Parent
end Poincare4D.ActualParametricPortSeamProof
