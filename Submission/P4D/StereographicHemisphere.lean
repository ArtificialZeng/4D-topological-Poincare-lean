import Submission.P4D.Port436
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric
open scoped RealInnerProductSpace

namespace LashofStereographicHemisphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : E} (hv : ‖v‖ = 1)

/-- The actual closed hemisphere opposite the projection pole. -/
def hemisphere : Set (sphere (0 : E) 1) := {x | ⟪v,(x:E)⟫ ≤ 0}
/-- The actual equator perpendicular to the pole. -/
def equator : Set (sphere (0 : E) 1) := {x | ⟪v,(x:E)⟫ = 0}

/-- Inner-coordinate formula for Mathlib's actual inverse stereographic map.
Its scale makes the equator correspond to radius two. -/
theorem inverse_inner (w : (ℝ ∙ v)ᗮ) :
    ⟪v,((stereographic hv).symm w : E)⟫ = (‖w‖^2 - 4) / (‖w‖^2 + 4) := by
  change ⟪v,(stereoInvFun hv w : E)⟫ = _
  have hw : ⟪v,(w:E)⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  rw [stereoInvFun_apply,inner_smul_right,inner_add_right,inner_smul_right,
    inner_smul_right,hw,real_inner_self_eq_norm_sq,hv]
  simp only [one_pow,mul_zero,mul_one,zero_add,div_eq_mul_inv]
  exact mul_comm _ _

theorem inverse_mem_hemisphere_iff (w : (ℝ ∙ v)ᗮ) :
    (stereographic hv).symm w ∈ hemisphere (v := v) ↔ w ∈ closedBall 0 2 := by
  change ⟪v,((stereographic hv).symm w : E)⟫ ≤ 0 ↔ _
  rw [inverse_inner hv,div_le_iff₀ (by positivity : 0 < ‖w‖^2+4),zero_mul]
  simp only [mem_closedBall,dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

theorem inverse_mem_equator_iff (w : (ℝ ∙ v)ᗮ) :
    (stereographic hv).symm w ∈ equator (v := v) ↔ w ∈ sphere 0 2 := by
  change ⟪v,((stereographic hv).symm w : E)⟫ = 0 ↔ _
  rw [inverse_inner hv,div_eq_zero_iff]
  simp only [mem_sphere,dist_zero_right]
  have hd : ‖w‖^2+4 ≠ 0 := ne_of_gt (by positivity)
  constructor
  · intro h
    rcases h with h | h
    · nlinarith [norm_nonneg w]
    · exact (hd h).elim
  · intro h
    left
    rw [h]
    norm_num

theorem inverse_preimage_hemisphere :
    (stereographic hv).symm ⁻¹' hemisphere (v := v) = closedBall 0 2 :=
  Set.ext (inverse_mem_hemisphere_iff hv)

theorem inverse_preimage_equator :
    (stereographic hv).symm ⁻¹' equator (v := v) = sphere 0 2 :=
  Set.ext (inverse_mem_equator_iff hv)

/-- No point of the closed opposite hemisphere is the excluded pole. -/
theorem hemisphere_subset_source : hemisphere (v := v) ⊆ (stereographic hv).source := by
  intro x hx
  rw [stereographic_source]
  intro he
  have he' : (x:E) = v := congrArg Subtype.val he
  change ⟪v,(x:E)⟫ ≤ 0 at hx
  rw [he',real_inner_self_eq_norm_sq,hv] at hx
  norm_num at hx

theorem equator_subset_source : equator (v := v) ⊆ (stereographic hv).source :=
  fun _ hx => hemisphere_subset_source hv hx.le

/-- Exact forward carrier identity on the original entire closed hemisphere. -/
theorem image_hemisphere :
    stereographic hv '' hemisphere (v := v) = closedBall 0 2 := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (inverse_mem_hemisphere_iff hv _).mp
    rw [(stereographic hv).left_inv (hemisphere_subset_source hv hx)]
    exact hx
  · intro hw
    refine ⟨(stereographic hv).symm w,(inverse_mem_hemisphere_iff hv w).mpr hw,?_⟩
    exact (stereographic hv).right_inv (by rw [stereographic_target]; trivial)

/-- Exact forward carrier identity on the original equator, including its
boundary role in the closed hemisphere. -/
theorem image_equator : stereographic hv '' equator (v := v) = sphere 0 2 := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (inverse_mem_equator_iff hv _).mp
    rw [(stereographic hv).left_inv (equator_subset_source hv hx)]
    exact hx
  · intro hw
    refine ⟨(stereographic hv).symm w,(inverse_mem_equator_iff hv w).mpr hw,?_⟩
    exact (stereographic hv).right_inv (by rw [stereographic_target]; trivial)

end LashofStereographicHemisphere
#print axioms LashofStereographicHemisphere.inverse_inner
#print axioms LashofStereographicHemisphere.inverse_mem_hemisphere_iff
#print axioms LashofStereographicHemisphere.inverse_mem_equator_iff
#print axioms LashofStereographicHemisphere.inverse_preimage_hemisphere
#print axioms LashofStereographicHemisphere.inverse_preimage_equator
#print axioms LashofStereographicHemisphere.hemisphere_subset_source
#print axioms LashofStereographicHemisphere.equator_subset_source
#print axioms LashofStereographicHemisphere.image_hemisphere
#print axioms LashofStereographicHemisphere.image_equator
