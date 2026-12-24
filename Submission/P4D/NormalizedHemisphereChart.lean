import Submission.P4D.Port436
import Submission.P4D.CompactNormalThickening
import Submission.P4D.HemisphereSelfChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped RealInnerProductSpace
open LashofCompactNormalThickening

namespace LashofNormalizedHemisphereChart
universe u
variable {E A F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F]
  {v : E} (hv : ‖v‖ = 1) (a : A ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)

/-- The radius-two stereographic disk is scaled to radius one, and its radial
coordinate one is translated to the genuine ambient normal coordinate zero. -/
def coordinates : (((ℝ ∙ v)ᗮ × ℝ) × F) ≃ₜ (A × (ℝ × F)) :=
  let b := (a.symm.toHomeomorph.trans
    (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num))).prodCongr
    (Homeomorph.addRight (-1 : ℝ))
  (b.prodCongr (Homeomorph.refl F)).trans (Homeomorph.prodAssoc A ℝ F)

@[simp] theorem coordinates_apply (z : ((ℝ ∙ v)ᗮ × ℝ) × F) :
    coordinates a z = ((1/2 : ℝ) • a.symm z.1.1,(z.1.2 - 1,z.2)) := rfl

private theorem image_disk :
    coordinates a '' ((closedBall (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ)) ×ˢ closedBall (0:F) 1) =
      thin (closedBall (0:A) 1) (closedBall (0:F) 1) := by
  ext z
  constructor
  · rintro ⟨⟨⟨w,r⟩,y⟩,⟨⟨hw,hr⟩,hy⟩,rfl⟩
    have hr' : r = 1 := hr
    refine ⟨?_,?_,hy⟩
    · rw [mem_closedBall_zero_iff]
      change ‖(1/2:ℝ) • a.symm w‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),a.symm.norm_map]
      have hw' : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.mp hw
      linarith
    · change r - 1 = 0
      exact sub_eq_zero.mpr hr'
  · intro hz
    refine ⟨(((2:ℝ) • a z.1,1),z.2.2),⟨⟨?_,rfl⟩,hz.2.2⟩,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),a.norm_map]
      have hz' : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
      linarith
    · rw [coordinates_apply]
      have hzero : z.2.1 = 0 := hz.2.1
      simp only [map_smul,a.symm_apply_apply,smul_smul,show (1/2:ℝ)*2=1 by norm_num,
        one_smul,sub_self]
      exact Prod.ext rfl (Prod.ext hzero.symm rfl)

private theorem image_sphere :
    coordinates a '' ((sphere (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ)) ×ˢ closedBall (0:F) 1) =
      thin (sphere (0:A) 1) (closedBall (0:F) 1) := by
  ext z
  constructor
  · rintro ⟨⟨⟨w,r⟩,y⟩,⟨⟨hw,hr⟩,hy⟩,rfl⟩
    have hr' : r = 1 := hr
    refine ⟨?_,?_,hy⟩
    · rw [mem_sphere_zero_iff_norm]
      change ‖(1/2:ℝ) • a.symm w‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),a.symm.norm_map]
      have hw' : ‖w‖ = 2 := mem_sphere_zero_iff_norm.mp hw
      rw [hw']; norm_num
    · change r - 1 = 0
      exact sub_eq_zero.mpr hr'
  · intro hz
    refine ⟨(((2:ℝ) • a z.1,1),z.2.2),⟨⟨?_,rfl⟩,hz.2.2⟩,?_⟩
    · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),a.norm_map]
      rw [mem_sphere_zero_iff_norm.mp hz.1]; norm_num
    · rw [coordinates_apply]
      have hzero : z.2.1 = 0 := hz.2.1
      simp only [map_smul,a.symm_apply_apply,smul_smul,show (1/2:ℝ)*2=1 by norm_num,
        one_smul,sub_self]
      exact Prod.ext rfl (Prod.ext hzero.symm rfl)

/-- The original ambient half-space chart, retaining its actual inverse. -/
def chart : OpenPartialHomeomorph (E × F) (A × (ℝ × F)) :=
  ((LashofAmbientStereographicChart.chart hv).prod (OpenPartialHomeomorph.refl F)).trans
    (coordinates a).toOpenPartialHomeomorph

theorem half_subset_source : LashofHemisphereSelfChart.half (v:=v) (F:=F) ⊆
    (chart hv a).source := by
  intro x hx
  refine ⟨⟨LashofAmbientStereographicChart.hemisphere_subset_source hv hx.1,mem_univ _⟩,
    mem_univ _⟩

theorem seam_subset_source : LashofHemisphereSelfChart.seam (v:=v) (F:=F) ⊆
    (chart hv a).source := by
  intro x hx
  refine ⟨⟨LashofAmbientStereographicChart.equator_subset_source hv hx.1,mem_univ _⟩,
    mem_univ _⟩

theorem image_half : chart hv a '' LashofHemisphereSelfChart.half (v:=v) (F:=F) =
    thin (closedBall (0:A) 1) (closedBall (0:F) 1) := by
  have h : ((LashofAmbientStereographicChart.chart hv).prod (OpenPartialHomeomorph.refl F)) ''
      LashofHemisphereSelfChart.half (v:=v) (F:=F) =
      (closedBall (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ)) ×ˢ closedBall (0:F) 1 := by
    change Prod.map (LashofAmbientStereographicChart.chart hv) id '' _ = _
    rw [LashofHemisphereSelfChart.half,Set.prodMap_image_prod,LashofAmbientStereographicChart.image_hemisphere]
    simp only [image_id]
  change (coordinates a ∘ ((LashofAmbientStereographicChart.chart hv).prod (OpenPartialHomeomorph.refl F))) '' _ = _
  calc
    _ = coordinates a '' (((LashofAmbientStereographicChart.chart hv).prod
      (OpenPartialHomeomorph.refl F)) '' LashofHemisphereSelfChart.half (v:=v)) :=
      (Set.image_image _ _ _).symm
    _ = _ := by rw [h,image_disk]

theorem image_seam : chart hv a '' LashofHemisphereSelfChart.seam (v:=v) (F:=F) =
    thin (sphere (0:A) 1) (closedBall (0:F) 1) := by
  have h : ((LashofAmbientStereographicChart.chart hv).prod (OpenPartialHomeomorph.refl F)) ''
      LashofHemisphereSelfChart.seam (v:=v) (F:=F) =
      (sphere (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ)) ×ˢ closedBall (0:F) 1 := by
    change Prod.map (LashofAmbientStereographicChart.chart hv) id '' _ = _
    rw [LashofHemisphereSelfChart.seam,Set.prodMap_image_prod,LashofAmbientStereographicChart.image_equator]
    simp only [image_id]
  change (coordinates a ∘ ((LashofAmbientStereographicChart.chart hv).prod (OpenPartialHomeomorph.refl F))) '' _ = _
  calc
    _ = coordinates a '' (((LashofAmbientStereographicChart.chart hv).prod
      (OpenPartialHomeomorph.refl F)) '' LashofHemisphereSelfChart.seam (v:=v)) :=
      (Set.image_image _ _ _).symm
    _ = _ := by rw [h,image_sphere]

#print axioms coordinates
#print axioms coordinates_apply
#print axioms image_disk
#print axioms image_sphere
#print axioms chart
#print axioms half_subset_source
#print axioms seam_subset_source
#print axioms image_half
#print axioms image_seam
end LashofNormalizedHemisphereChart
