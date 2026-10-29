import FootCellAttachmentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology

lemma footCircle_sphere (c : ℂ) {r : ℝ} (hr : 0<r) (u : Circle) :
    c+r*(u:ℂ)∈sphere c r := by
  rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_mul]
  simp [Complex.norm_real,Real.norm_of_nonneg hr.le]

lemma footCircle_injective (c : ℂ) {r : ℝ} (hr : 0<r) :
    Injective (fun u : Circle => c+r*(u:ℂ)) := by
  intro u v h
  apply Subtype.ext
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_left_cancel h)

lemma footCircle_surjective (c : ℂ) {r : ℝ} (hr : 0<r) (z : ℂ)
    (hz : z∈sphere c r) : ∃ u : Circle,c+r*(u:ℂ)=z := by
  have hNorm : ‖(z-c)/(r:ℂ)‖=1 := by
    rw [norm_div]
    rw [show ‖z-c‖=r from mem_sphere_iff_norm.mp hz]
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le,div_self hr.ne']
  let u : Circle := ⟨(z-c)/(r:ℂ),mem_sphere_zero_iff_norm.mpr hNorm⟩
  refine ⟨u,?_⟩
  dsimp [u]
  rw [mul_div_cancel₀ _ (show (r:ℂ)≠0 by exact_mod_cast hr.ne')]
  exact add_sub_cancel _ _

lemma footCircle_continuous (c : ℂ) (r : ℝ) :
    Continuous (fun u : Circle => c+r*(u:ℂ)) :=
  continuous_const.add (continuous_const.mul continuous_subtype_val)

end Poincare4D.ActualOriginalFootCell
