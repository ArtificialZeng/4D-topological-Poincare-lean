import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Actual Euclidean parameterizations of cubical cells

A continuous linear equivalence is normalized on the two unit spheres and
radially extended to a norm-preserving homeomorphism. For Euclidean four-space
and the sup-norm coordinate space this gives whole-space charts carrying the
Euclidean unit ball exactly to a coordinate cube. No cube-is-a-flat-cell
recognition principle is assumed.
-/

noncomputable section

namespace Poincare4D.EuclideanCubeCharts

open Set Metric Topology
open DifferentialGeometry.Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem linear_image_unit_ne_zero (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    L (x : E) ≠ 0 := by
  intro hx
  apply ne_zero_of_mem_unit_sphere x
  apply L.injective
  simpa using hx

/-- Normalize a linear equivalence to the two actual unit spheres. -/
def sphereNormalize (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖L (x : E)‖⁻¹ • L (x : E), mem_sphere_zero_iff_norm.mpr
    (norm_smul_inv_norm (linear_image_unit_ne_zero L x))⟩

private theorem sphereNormalize_inverse (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    sphereNormalize L.symm (sphereNormalize L x) = x := by
  apply Subtype.ext
  change ‖L.symm (‖L (x : E)‖⁻¹ • L (x : E))‖⁻¹ •
    L.symm (‖L (x : E)‖⁻¹ • L (x : E)) = (x : E)
  rw [L.symm.map_smul, L.symm_apply_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    norm_eq_of_mem_sphere x, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (linear_image_unit_ne_zero L x)), one_smul]

/-- The normalized linear maps are mutual continuous inverses. -/
def sphereNormHomeomorph (L : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := sphereNormalize L
  invFun := sphereNormalize L.symm
  left_inv := sphereNormalize_inverse L
  right_inv := sphereNormalize_inverse L.symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp (L.continuous.comp continuous_subtype_val)).inv₀
      (fun x => norm_ne_zero_iff.mpr (linear_image_unit_ne_zero L x))).smul
        (L.continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp (L.symm.continuous.comp continuous_subtype_val)).inv₀
      (fun x => norm_ne_zero_iff.mpr (linear_image_unit_ne_zero L.symm x))).smul
        (L.symm.continuous.comp continuous_subtype_val)

/-- Radial extension transports all centered norm balls exactly. -/
def normBallTransport (L : E ≃L[ℝ] F) : E ≃ₜ F :=
  sphereRadialHomeomorph (sphereNormHomeomorph L)

@[simp] theorem norm_normBallTransport (L : E ≃L[ℝ] F) (x : E) :
    ‖normBallTransport L x‖ = ‖x‖ := norm_sphereRadialHomeomorph _ _

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev CubeSpace4 := Fin 4 → ℝ

/-- The concrete whole-space norm transport from the Euclidean norm to the
coordinate sup norm. -/
def euclideanToCube : E4 ≃ₜ CubeSpace4 :=
  normBallTransport (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ))

@[simp] theorem norm_euclideanToCube (x : E4) : ‖euclideanToCube x‖ = ‖x‖ :=
  norm_normBallTransport _ _

/-- A centered cube of any positive radius has an actual whole-Euclidean-space
chart, hence an exterior collar. -/
def cubeChart (c : CubeSpace4) (r : ℝ) (hr : 0 < r) : E4 ≃ₜ CubeSpace4 :=
  (euclideanToCube.trans (Homeomorph.smulOfNeZero r hr.ne')).trans (Homeomorph.addRight c)

@[simp] theorem cubeChart_apply (c : CubeSpace4) (r : ℝ) (hr : 0 < r) (x : E4) :
    cubeChart c r hr x = r • euclideanToCube x + c := rfl

@[simp] theorem dist_cubeChart_center (c : CubeSpace4) (r : ℝ) (hr : 0 < r) (x : E4) :
    dist (cubeChart c r hr x) c = r * ‖x‖ := by
  rw [cubeChart_apply, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg hr.le, norm_euclideanToCube]

/-- The Euclidean unit open ball maps exactly to the open coordinate cube. -/
theorem cubeChart_image_ball (c : CubeSpace4) (r : ℝ) (hr : 0 < r) :
    cubeChart c r hr '' ball 0 1 = ball c r := by
  ext y
  obtain ⟨x, rfl⟩ := (cubeChart c r hr).surjective y
  rw [(cubeChart c r hr).injective.mem_set_image, mem_ball_zero_iff,
    mem_ball, dist_cubeChart_center]
  constructor <;> intro h <;> nlinarith

/-- The Euclidean unit closed ball maps exactly to the closed coordinate cube. -/
theorem cubeChart_image_closedBall (c : CubeSpace4) (r : ℝ) (hr : 0 < r) :
    cubeChart c r hr '' closedBall 0 1 = closedBall c r := by
  ext y
  obtain ⟨x, rfl⟩ := (cubeChart c r hr).surjective y
  rw [(cubeChart c r hr).injective.mem_set_image, mem_closedBall_zero_iff,
    mem_closedBall, dist_cubeChart_center]
  constructor <;> intro h <;> nlinarith

/-- The actual unit boundary maps exactly to the cubical boundary. -/
theorem cubeChart_image_sphere (c : CubeSpace4) (r : ℝ) (hr : 0 < r) :
    cubeChart c r hr '' sphere 0 1 = sphere c r := by
  ext y
  obtain ⟨x, rfl⟩ := (cubeChart c r hr).surjective y
  rw [(cubeChart c r hr).injective.mem_set_image, mem_sphere_zero_iff_norm,
    mem_sphere, dist_cubeChart_center]
  constructor <;> intro h <;> nlinarith

end Poincare4D.EuclideanCubeCharts
