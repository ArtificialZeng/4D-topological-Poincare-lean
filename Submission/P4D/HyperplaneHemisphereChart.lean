import Submission.P4D.Port436
import Submission.P4D.HemisphereSelfChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric
open scoped RealInnerProductSpace

namespace LashofHyperplaneHemisphereChart
open LashofHemisphereSelfChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v : E} (hv : ‖v‖ = 1)

theorem inverse_coordinates_unit (w : (ℝ ∙ v)ᗮ) :
    (chart hv).symm (coordinates hv (w,1)) = ((stereographic hv).symm w : E) := by
  change (LashofAmbientStereographicChart.chart hv).symm
    ((coordinates hv).symm (coordinates hv (w,1))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    LashofAmbientStereographicChart.chart_inverse hv (w,1) (by norm_num)]
  simp

/-- The actual inverse ambient chart preserves every linear hyperplane
containing its unit pole, on the complete original flat carrier. -/
theorem inverse_flat_zero_iff (L : E →L[ℝ] ℝ) (hLv : L v = 0)
    {y : E} (hy : y ∈ flatDisk hv) :
    L ((chart hv).symm y) = 0 ↔ L y = 0 := by
  rcases hy with ⟨⟨w,r⟩,⟨_,hr⟩,rfl⟩
  have hr' : r = 1 := hr
  subst r
  rw [inverse_coordinates_unit]
  change L (stereoInvFun hv w : E) = 0 ↔ _
  rw [stereoInvFun_apply,coordinates_apply]
  simp only [map_smul,map_add,hLv,smul_eq_mul,mul_zero,add_zero,one_smul]
  have hd : (‖(w : E)‖ ^ 2 + 4 : ℝ) ≠ 0 := ne_of_gt (by positivity)
  simp [hd]

/-- Exact image identity for the original closed hemisphere with its extra
linear equation; no change to ambient type or chart model. -/
theorem image_hemisphere_inter_kernel (L : E →L[ℝ] ℝ) (hLv : L v = 0) :
    chart hv '' (LashofAmbientStereographicChart.hemisphere (v := v) ∩ {x | L x = 0}) =
      flatDisk hv ∩ {x | L x = 0} := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hLx⟩,rfl⟩
    have hy : chart hv x ∈ flatDisk hv := by
      rw [← image_hemisphere hv]
      exact ⟨x,hx,rfl⟩
    refine ⟨hy,?_⟩
    apply (inverse_flat_zero_iff hv L hLv hy).mp
    rwa [(chart hv).left_inv (hemisphere_subset_source hv hx)]
  · rintro ⟨hy,hLy⟩
    refine ⟨(chart hv).symm y,⟨inverse_mapsTo_flatDisk hv hy,
      (inverse_flat_zero_iff hv L hLv hy).mpr hLy⟩,?_⟩
    exact (chart hv).right_inv (flatDisk_subset_target hv hy)

end LashofHyperplaneHemisphereChart
#print axioms LashofHyperplaneHemisphereChart.inverse_coordinates_unit
#print axioms LashofHyperplaneHemisphereChart.inverse_flat_zero_iff
#print axioms LashofHyperplaneHemisphereChart.image_hemisphere_inter_kernel
