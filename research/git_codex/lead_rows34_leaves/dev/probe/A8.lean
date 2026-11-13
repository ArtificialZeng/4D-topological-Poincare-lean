import R34Row3
import GeometricDualMeridian
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open CoreReembedding

/-- Radial normalization transports unit spheres across a real linear homeomorphism. -/
def linearSphereHomeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 := by
  have he (x : sphere (0 : E) 1) : e x.val ≠ 0 := by
    intro h
    have hx : x.val = 0 := e.injective (by simpa using h)
    simpa [hx] using (mem_sphere_zero_iff_norm.mp x.property)
  have hf (x : sphere (0 : F) 1) : e.symm x.val ≠ 0 := by
    intro h
    have hx : x.val = 0 := e.symm.injective (by simpa using h)
    simpa [hx] using (mem_sphere_zero_iff_norm.mp x.property)
  refine
    { toFun := fun x => ⟨‖e x.val‖⁻¹ • e x.val,?_⟩
      invFun := fun y => ⟨‖e.symm y.val‖⁻¹ • e.symm y.val,?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (he x))]
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf y))]
  · intro x
    apply Subtype.ext
    simp [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mem_sphere_zero_iff_norm.mp x.property,smul_smul,
      norm_ne_zero_iff.mpr (he x)]
  · intro y
    apply Subtype.ext
    simp [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mem_sphere_zero_iff_norm.mp y.property,smul_smul,
      norm_ne_zero_iff.mpr (hf y)]
  · exact (((e.continuous.comp continuous_subtype_val).norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (he x))).smul
      (e.continuous.comp continuous_subtype_val)).subtype_mk _
  · exact (((e.symm.continuous.comp continuous_subtype_val).norm.inv₀
      (fun x => norm_ne_zero_iff.mpr (hf x))).smul
      (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _

def cylinderMaxSphere : CylinderSphere ≃ₜ sphere (0 : ℂ × ℝ) 1 := by
  have bounds (p : CylinderSphere) : ‖(p.val.1 : ℂ)‖ ≤ 1 ∧ (0 : ℝ) ≤ p.val.2 ∧ (p.val.2 : ℝ) ≤ 1 :=
    ⟨mem_closedBall_zero_iff.mp p.val.1.property,p.val.2.property⟩
  have sphere_bounds (p : sphere (0 : ℂ × ℝ) 1) : ‖p.val.1‖ ≤ 1 ∧ |p.val.2| ≤ 1 := by
    have h := mem_sphere_zero_iff_norm.mp p.property
    change max ‖p.val.1‖ |p.val.2| = 1 at h
    exact max_le_iff.mp h.le
  refine
    { toFun := fun p => ⟨((p.val.1 : ℂ),2 * (p.val.2 : ℝ) - 1),?_⟩
      invFun := fun p => ⟨(⟨p.val.1,mem_closedBall_zero_iff.mpr (sphere_bounds p).1⟩,
        ⟨(p.val.2+1)/2,?_⟩),?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rw [mem_sphere_zero_iff_norm]
    change max ‖(p.val.1 : ℂ)‖ |2 * (p.val.2 : ℝ) - 1| = 1
    have hb := bounds p
    have habs : |2 * (p.val.2 : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hb.2.1],by linarith [hb.2.2]⟩
    rcases p.property with h | h | h
    · rw [h,max_eq_left habs]
    · rw [h]
      norm_num
      exact hb.1
    · rw [h]
      norm_num
      exact hb.1
  · have hb := abs_le.mp (sphere_bounds p).2
    constructor <;> linarith [hb.1,hb.2]
  · have h := mem_sphere_zero_iff_norm.mp p.property
    change max ‖p.val.1‖ |p.val.2| = 1 at h
    change ‖p.val.1‖ = 1 ∨ (⟨(p.val.2+1)/2,_⟩ : unitInterval) = 0 ∨ (⟨(p.val.2+1)/2,_⟩ : unitInterval) = 1
    rcases max_eq_iff.mp h with ⟨h,-⟩ | ⟨h,-⟩
    · exact Or.inl h
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
      · exact Or.inr (Or.inr (Subtype.ext (by change (p.val.2+1)/2 = 1; linarith)))
      · exact Or.inr (Or.inl (Subtype.ext (by change (p.val.2+1)/2 = 0; linarith)))
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (2 * (p.val.2 : ℝ) - 1 + 1) / 2 = (p.val.2 : ℝ)
      ring
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change 2 * ((p.val.2 + 1) / 2) - 1 = p.val.2
      ring
  · fun_prop
  · fun_prop

def cylinderSphereHomeomorph : CylinderSphere ≃ₜ GeometricDualMeridian.Sphere :=
  cylinderMaxSphere.trans (linearSphereHomeomorph
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ × ℝ) (F := GeometricDualMeridian.E3) (by simp)))
end Poincare4D.Thm51Rows34
