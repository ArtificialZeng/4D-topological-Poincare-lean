import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.SphereExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A true global radial change of norm, including the zero-dimensional case.
The output norm equals the original norm at EVERY radius. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LashofNormChartBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem image_ne_zero (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    e x.val ≠ 0 := by
  exact e.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere x)

private def sphereNormalize (e : E ≃L[ℝ] F) : sphere (0 : E) 1 → sphere (0 : F) 1 :=
  fun x => ⟨‖e x.val‖⁻¹ • e x.val, by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (image_ne_zero e x))]⟩

private theorem normalize_inverse (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    sphereNormalize e.symm (sphereNormalize e x) = x := by
  apply Subtype.ext
  have hx : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
  have he : ‖e x.val‖ ≠ 0 := norm_ne_zero_iff.mpr (image_ne_zero e x)
  change ‖e.symm (‖e x.val‖⁻¹ • e x.val)‖⁻¹ •
    e.symm (‖e x.val‖⁻¹ • e x.val) = x.val
  rw [e.symm.map_smul,e.symm_apply_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hx,mul_one,inv_inv,smul_smul,
    mul_inv_cancel₀ he,one_smul]

private theorem continuous_sphereNormalize (e : E ≃L[ℝ] F) :
    Continuous (sphereNormalize e) := by
  have h : Continuous (fun x : sphere (0 : E) 1 => e x.val) :=
    e.continuous.comp continuous_subtype_val
  exact ((h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (image_ne_zero e x))).smul h).subtype_mk _

/-- Normalizing a genuine linear equivalence gives an actual sphere
homeomorphism; no positive dimension or supplied sphere map is required. -/
def unitSphereNormChange (e : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := sphereNormalize e
  invFun := sphereNormalize e.symm
  left_inv := normalize_inverse e
  right_inv := normalize_inverse e.symm
  continuous_toFun := continuous_sphereNormalize e
  continuous_invFun := continuous_sphereNormalize e.symm

/-- A global AMBIENT homeomorphism, not just a closed-ball pair map. -/
def normChange (e : E ≃L[ℝ] F) : E ≃ₜ F :=
  DifferentialGeometry.Topology.sphereRadialHomeomorph (unitSphereNormChange e)

@[simp] theorem norm_normChange (e : E ≃L[ℝ] F) (x : E) :
    ‖normChange e x‖ = ‖x‖ :=
  DifferentialGeometry.Topology.norm_sphereRadialHomeomorph _ _

@[simp] theorem norm_normChange_symm (e : E ≃L[ℝ] F) (y : F) :
    ‖(normChange e).symm y‖ = ‖y‖ := by
  rw [← norm_normChange e ((normChange e).symm y),Homeomorph.apply_symm_apply]

@[simp] theorem normChange_zero (e : E ≃L[ℝ] F) : normChange e 0 = 0 :=
  DifferentialGeometry.Topology.sphereRadialHomeomorph_zero _

/-- The literal sup-norm coordinates to the literal Euclidean factor. -/
def supToEuclidean (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  normChange (EuclideanSpace.equiv (Fin n) ℝ).symm

@[simp] theorem norm_supToEuclidean (n : ℕ) (x : Fin n → ℝ) :
    ‖supToEuclidean n x‖ = ‖x‖ := norm_normChange _ _

@[simp] theorem norm_supToEuclidean_symm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(supToEuclidean n).symm x‖ = ‖x‖ := norm_normChange_symm _ _

end LashofNormChartBridge
