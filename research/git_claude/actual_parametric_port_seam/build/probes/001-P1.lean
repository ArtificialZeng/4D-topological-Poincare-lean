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
    rw [mem_sphere_zero_iff_norm, norm_smul, ActualStagePositiveBlockCoverProof.norm_torusCoordinates_snd, ha',
      norm_inv, Real.norm_eq_abs, abs_of_pos hr0, div_mul_cancel₀ _ (by norm_num : (normalRadius:ℝ) ≠ 0),
      inv_mul_cancel₀ hr0.ne']⟩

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
