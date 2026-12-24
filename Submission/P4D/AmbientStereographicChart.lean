import Submission.P4D.Port436
import Submission.P4D.StereographicHemisphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology
open scoped RealInnerProductSpace

namespace LashofAmbientStereographicChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : E} (hv : ‖v‖ = 1)

private abbrev puncture : TopologicalSpace.Opens E := ⟨{0}ᶜ,isOpen_compl_singleton⟩
include hv in
omit [InnerProductSpace ℝ E] in
private theorem puncture_nonempty : Nonempty (puncture (E := E)) := by
  refine ⟨⟨v,?_⟩⟩
  change v ≠ 0
  exact norm_ne_zero_iff.mp (by rw [hv]; norm_num)

private abbrev radial : TopologicalSpace.Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩
private theorem radial_nonempty : Nonempty radial := ⟨⟨1,by norm_num [radial]⟩⟩

/-- The existing puncture polar homeomorphism, on its original open domain. -/
def polar : OpenPartialHomeomorph E (sphere (0:E) 1 × Ioi (0:ℝ)) :=
  ((puncture (E := E)).openPartialHomeomorphSubtypeCoe (puncture_nonempty hv)).symm.trans
    (homeomorphUnitSphereProd E).toOpenPartialHomeomorph

/-- The ambient angular-radial chart. The angular map is exactly Mathlib's
stereographic projection; the radial coordinate is the unchanged positive norm. -/
def chart : OpenPartialHomeomorph E ((ℝ ∙ v)ᗮ × ℝ) :=
  (polar hv).trans ((stereographic hv).prod (radial.openPartialHomeomorphSubtypeCoe radial_nonempty))

theorem polar_source : (polar hv).source = {0}ᶜ := by
  rw [polar,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  change (puncture.openPartialHomeomorphSubtypeCoe (puncture_nonempty hv)).target ∩
    _ ⁻¹' univ = _
  rw [preimage_univ,inter_univ,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

theorem polar_target : (polar hv).target = univ := by
  rw [polar,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target]
  change univ ∩ _ ⁻¹' (puncture.openPartialHomeomorphSubtypeCoe (puncture_nonempty hv)).source = univ
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,preimage_univ,inter_self]

theorem polar_apply (x : E) (hx : x ≠ 0) :
    polar hv x = homeomorphUnitSphereProd E ⟨x,hx⟩ := by
  let inc := (puncture (E := E)).openPartialHomeomorphSubtypeCoe (puncture_nonempty hv)
  have he : inc.symm x = ⟨x,hx⟩ := inc.left_inv (x := ⟨x,hx⟩) (mem_univ _)
  change homeomorphUnitSphereProd E (inc.symm x) = _
  rw [he]

theorem polar_inverse (z : sphere (0:E) 1 × Ioi (0:ℝ)) :
    (polar hv).symm z = z.2.val • z.1.val := by
  exact homeomorphUnitSphereProd_symm_apply_coe E z

theorem chart_apply (x : E) (hx : x ≠ 0) :
    chart hv x =
      (stereographic hv (homeomorphUnitSphereProd E ⟨x,hx⟩).1, ‖x‖) := by
  change ((stereographic hv) (polar hv x).1, ((polar hv x).2:ℝ)) = _
  rw [polar_apply hv x hx,homeomorphUnitSphereProd_apply_snd_coe]

theorem chart_inverse (z : (ℝ ∙ v)ᗮ × ℝ) (hz : 0 < z.2) :
    (chart hv).symm z = z.2 • ((stereographic hv).symm z.1:E) := by
  let inc := radial.openPartialHomeomorphSubtypeCoe radial_nonempty
  have he : inc.symm z.2 = ⟨z.2,hz⟩ := inc.left_inv (x := ⟨z.2,hz⟩) (mem_univ _)
  change (polar hv).symm ((stereographic hv).symm z.1,inc.symm z.2) = _
  rw [he,polar_inverse]

theorem chart_source_of_normalized (x : E) (hx : x ≠ 0)
    (hdir : (homeomorphUnitSphereProd E ⟨x,hx⟩).1 ∈ (stereographic hv).source) :
    x ∈ (chart hv).source := by
  change x ∈ (polar hv).source ∧ (polar hv x).1 ∈ (stereographic hv).source ∧
    (polar hv x).2 ∈ (radial.openPartialHomeomorphSubtypeCoe radial_nonempty).source
  refine ⟨?_,?_,mem_univ _⟩
  · rwa [polar_source]
  · rwa [polar_apply hv x hx]

theorem chart_target : (chart hv).target = {z | 0 < z.2} := by
  ext z
  change (z.1 ∈ (stereographic hv).target ∧
    z.2 ∈ (radial.openPartialHomeomorphSubtypeCoe radial_nonempty).target) ∧
    ((stereographic hv).symm z.1,
      (radial.openPartialHomeomorphSubtypeCoe radial_nonempty).symm z.2) ∈
        (polar hv).target ↔ _
  simp only [stereographic_target,polar_target,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  change (True ∧ 0 < z.2) ∧ True ↔ 0 < z.2
  tauto

/-- The original ambient unit closed hemisphere, before any chart transport. -/
def hemisphere : Set E := {x | ‖x‖ = 1 ∧ ⟪v,x⟫ ≤ 0}
def equator : Set E := {x | ‖x‖ = 1 ∧ ⟪v,x⟫ = 0}

private theorem normalized_unit (x : E) (hx : ‖x‖ = 1) :
    (homeomorphUnitSphereProd E ⟨x,norm_ne_zero_iff.mp (by rw [hx]; norm_num)⟩).1 =
      ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩ := by
  apply Subtype.ext
  simp [homeomorphUnitSphereProd_apply_fst_coe,hx]

theorem hemisphere_subset_source : hemisphere (v := v) ⊆ (chart hv).source := by
  intro x hx
  apply chart_source_of_normalized hv x (norm_ne_zero_iff.mp (by rw [hx.1]; norm_num))
  rw [normalized_unit x hx.1]
  exact LashofStereographicHemisphere.hemisphere_subset_source hv hx.2

theorem equator_subset_source : equator (v := v) ⊆ (chart hv).source :=
  fun _ hx => hemisphere_subset_source hv ⟨hx.1,hx.2.le⟩

/-- Literal thin carrier; the original radius-one hypersurface stays radial=1. -/
theorem image_hemisphere :
    chart hv '' hemisphere (v := v) = closedBall (0 : (ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [chart_apply hv x (norm_ne_zero_iff.mp (by rw [hx.1]; norm_num)),normalized_unit x hx.1]
    refine ⟨?_,hx.1⟩
    rw [← LashofStereographicHemisphere.image_hemisphere hv]
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx.1⟩,hx.2,rfl⟩
  · intro hz
    have hdir := (LashofStereographicHemisphere.inverse_mem_hemisphere_iff hv z.1).mpr hz.1
    have hzn : z.2 = 1 := hz.2
    let x : E := ((stereographic hv).symm z.1:E)
    have hx : x ∈ hemisphere (v := v) :=
      ⟨mem_sphere_zero_iff_norm.mp ((stereographic hv).symm z.1).property,hdir⟩
    refine ⟨x,hx,?_⟩
    have ht : z ∈ (chart hv).target := by rw [chart_target]; change 0 < z.2; rw [hzn]; norm_num
    have hinv : (chart hv).symm z = x := by rw [chart_inverse hv z (by rw [hzn]; norm_num),hzn,one_smul]
    rw [← hinv]
    exact (chart hv).right_inv ht

/-- The actual equator is sent to the boundary of that thin angular disk. -/
theorem image_equator :
    chart hv '' equator (v := v) = sphere (0 : (ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [chart_apply hv x (norm_ne_zero_iff.mp (by rw [hx.1]; norm_num)),normalized_unit x hx.1]
    refine ⟨?_,hx.1⟩
    rw [← LashofStereographicHemisphere.image_equator hv]
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hx.1⟩,hx.2,rfl⟩
  · intro hz
    have hdir := (LashofStereographicHemisphere.inverse_mem_equator_iff hv z.1).mpr hz.1
    have hzn : z.2 = 1 := hz.2
    let x : E := ((stereographic hv).symm z.1:E)
    have hx : x ∈ equator (v := v) :=
      ⟨mem_sphere_zero_iff_norm.mp ((stereographic hv).symm z.1).property,hdir⟩
    refine ⟨x,hx,?_⟩
    have ht : z ∈ (chart hv).target := by rw [chart_target]; change 0 < z.2; rw [hzn]; norm_num
    have hinv : (chart hv).symm z = x := by rw [chart_inverse hv z (by rw [hzn]; norm_num),hzn,one_smul]
    rw [← hinv]
    exact (chart hv).right_inv ht

end LashofAmbientStereographicChart
#print axioms LashofAmbientStereographicChart.polar
#print axioms LashofAmbientStereographicChart.chart
#print axioms LashofAmbientStereographicChart.polar_source
#print axioms LashofAmbientStereographicChart.polar_target
#print axioms LashofAmbientStereographicChart.polar_apply
#print axioms LashofAmbientStereographicChart.polar_inverse
#print axioms LashofAmbientStereographicChart.chart_apply
#print axioms LashofAmbientStereographicChart.chart_inverse
#print axioms LashofAmbientStereographicChart.chart_source_of_normalized
#print axioms LashofAmbientStereographicChart.chart_target
#print axioms LashofAmbientStereographicChart.hemisphere_subset_source
#print axioms LashofAmbientStereographicChart.equator_subset_source
#print axioms LashofAmbientStereographicChart.image_hemisphere
#print axioms LashofAmbientStereographicChart.image_equator
