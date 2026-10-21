import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import Mathlib.Topology.UnitInterval

/-! Actual affine sup-norm ball coordinates and extension of a square-boundary
homeomorphism. This is a consumer of a proved boundary map, not a substitute
for constructing the four prescribed original edges. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.UnitSquareBoundaryExtension
open Set Metric Topology

abbrev Square := unitInterval × unitInterval

def boundary : Set Square := {p | p.1.val = 0 ∨ p.1.val = 1 ∨ p.2.val = 0 ∨ p.2.val = 1}

def affine (p : Square) : ℝ × ℝ := (2*p.1.val-1,2*p.2.val-1)

theorem affine_mem_ball (p : Square) : affine p ∈ closedBall (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> rw [Real.norm_eq_abs,abs_le] <;>
    dsimp [affine] <;> constructor <;>
    nlinarith [p.1.property.1,p.1.property.2,p.2.property.1,p.2.property.2]

def squareBall : Square ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨affine p,affine_mem_ball p⟩
  invFun z := (⟨(z.val.1+1)/2, by
    have h := z.property
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at h
    have hh := h.1
    rw [Real.norm_eq_abs,abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩⟩,
    ⟨(z.val.2+1)/2, by
    have h := z.property
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at h
    have hh := h.2
    rw [Real.norm_eq_abs,abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩⟩)
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [affine] <;> ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp [affine] <;> ring
  continuous_toFun := by apply Continuous.subtype_mk; unfold affine; fun_prop
  continuous_invFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

theorem affine_norm_eq_one_iff (p : Square) : ‖affine p‖ = 1 ↔ p ∈ boundary := by
  have hb : ‖affine p‖ ≤ 1 := by
    have h := affine_mem_ball p
    simpa [Metric.mem_closedBall,dist_zero_right] using h
  have hx : |2*p.1.val-1| ≤ 1 := by
    have h := hb
    rw [affine,Prod.norm_def,max_le_iff] at h
    exact h.1
  have hy : |2*p.2.val-1| ≤ 1 := by
    have h := hb
    rw [affine,Prod.norm_def,max_le_iff] at h
    exact h.2
  constructor
  · intro h
    by_contra hn
    change ¬ (p.1.val=0 ∨ p.1.val=1 ∨ p.2.val=0 ∨ p.2.val=1) at hn
    push Not at hn
    have hx0 : 0 < p.1.val := lt_of_le_of_ne p.1.property.1 (Ne.symm hn.1)
    have hx1 : p.1.val < 1 := lt_of_le_of_ne p.1.property.2 hn.2.1
    have hy0 : 0 < p.2.val := lt_of_le_of_ne p.2.property.1 (Ne.symm hn.2.2.1)
    have hy1 : p.2.val < 1 := lt_of_le_of_ne p.2.property.2 hn.2.2.2
    have hxlt : |2*p.1.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hylt : |2*p.2.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hh : ‖affine p‖ < 1 := by
      rw [affine,Prod.norm_def]
      exact max_lt hxlt hylt
    linarith
  · rintro (h | h | h | h)
    · change ‖(2*p.1.val-1,2*p.2.val-1)‖=1
      rw [Prod.norm_def,h]
      norm_num only [mul_zero,zero_sub,norm_neg,norm_one]
      exact max_eq_left hy
    · change ‖(2*p.1.val-1,2*p.2.val-1)‖=1
      rw [Prod.norm_def,h]
      norm_num only [mul_one,sub_self,sub_self,show (2:ℝ)-1=1 by norm_num,norm_one]
      exact max_eq_left hy
    · change ‖(2*p.1.val-1,2*p.2.val-1)‖=1
      rw [Prod.norm_def,h]
      norm_num only [mul_zero,zero_sub,norm_neg,norm_one]
      exact max_eq_right hx
    · change ‖(2*p.1.val-1,2*p.2.val-1)‖=1
      rw [Prod.norm_def,h]
      norm_num only [mul_one,show (2:ℝ)-1=1 by norm_num,norm_one]
      exact max_eq_right hx

/-- Boundary of the literal square, parameterized by its affine sup-norm sphere. -/
def boundarySphere : boundary ≃ₜ sphere (0 : ℝ × ℝ) 1 where
  toFun p := ⟨affine p.val, mem_sphere_zero_iff_norm.mpr ((affine_norm_eq_one_iff p.val).mpr p.property)⟩
  invFun z := ⟨squareBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩, by
    apply (affine_norm_eq_one_iff _).mp
    have he := congrArg Subtype.val (squareBall.apply_symm_apply ⟨z.val,sphere_subset_closedBall z.property⟩)
    change affine (squareBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩)=z.val at he
    rw [he]
    exact mem_sphere_zero_iff_norm.mp z.property⟩
  left_inv p := by
    apply Subtype.ext
    exact squareBall.symm_apply_apply p.val
  right_inv z := by
    apply Subtype.ext
    change affine (squareBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩) = z.val
    exact congrArg Subtype.val (squareBall.apply_symm_apply ⟨z.val,sphere_subset_closedBall z.property⟩)
  continuous_toFun := by apply Continuous.subtype_mk; unfold affine; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact squareBall.symm.continuous.comp (continuous_subtype_val.subtype_mk _)

/-- Extend an actually proved boundary homeomorphism using the existing
sphere radial extension. No four-arc compatibility is supplied by this definition. -/
def extend (f : boundary ≃ₜ boundary) : Square ≃ₜ Square :=
  squareBall.trans ((DifferentialGeometry.Topology.closedBallHomeomorphExtension
    ((boundarySphere.symm.trans f).trans boundarySphere)).trans squareBall.symm)

theorem extend_boundary (f : boundary ≃ₜ boundary) (p : boundary) :
    extend f p.val = (f p).val := by
  have h := DifferentialGeometry.Topology.closedBallHomeomorphExtension_apply_sphere
    ((boundarySphere.symm.trans f).trans boundarySphere) (boundarySphere p)
  have hp : (⟨(boundarySphere p).val,sphere_subset_closedBall (boundarySphere p).property⟩ :
      closedBall (0 : ℝ × ℝ) 1) = squareBall p.val := rfl
  rw [hp] at h
  change squareBall.symm (DifferentialGeometry.Topology.closedBallHomeomorphExtension
    ((boundarySphere.symm.trans f).trans boundarySphere) (squareBall p.val)) = _
  rw [h]
  change squareBall.symm (squareBall ((f (boundarySphere.symm (boundarySphere p))).val)) = _
  rw [boundarySphere.symm_apply_apply,squareBall.symm_apply_apply]

end Poincare4D.UnitSquareBoundaryExtension
