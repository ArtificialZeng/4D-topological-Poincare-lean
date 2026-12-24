import Submission.P4D.Port436
import Submission.P4D.AmbientStereographicChart
import Submission.P4D.NormedCompactConvexDifferential
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology
open scoped RealInnerProductSpace

namespace LashofHemisphereSelfChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v : E} (hv : ‖v‖ = 1)

/-- Actual orthogonal coordinates returned to the original ambient vector space.
This linear equivalence keeps the old source/model/target type available. -/
def coordinates : ((ℝ ∙ v)ᗮ × ℝ) ≃L[ℝ] E :=
  ((LinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ ∙ v)ᗮ)
    (LinearEquiv.toSpanNonzeroSingleton ℝ E v
      (norm_ne_zero_iff.mp (by rw [hv]; norm_num)))).trans
    (Submodule.prodEquivOfIsCompl (ℝ ∙ v)ᗮ (ℝ ∙ v)
      (Submodule.isCompl_orthogonal (ℝ ∙ v)).symm)).toContinuousLinearEquiv

@[simp] theorem coordinates_apply (z : (ℝ ∙ v)ᗮ × ℝ) :
    coordinates hv z = (z.1:E) + z.2 • v := rfl

/-- The actual radial-stereographic chart, now with original ambient codomain. -/
def chart : OpenPartialHomeomorph E E :=
  (LashofAmbientStereographicChart.chart hv).trans
    (coordinates hv).toHomeomorph.toOpenPartialHomeomorph

/-- Exact flat thin disk, expressed in the original ambient vector space. -/
def flatDisk : Set E := coordinates hv '' (closedBall (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ))
def flatBoundary : Set E := coordinates hv '' (sphere (0:(ℝ ∙ v)ᗮ) 2 ×ˢ ({1}:Set ℝ))

theorem chart_source : (chart hv).source = (LashofAmbientStereographicChart.chart hv).source := by
  rw [chart,OpenPartialHomeomorph.trans_source]
  change _ ∩ _ ⁻¹' univ = _
  rw [preimage_univ,inter_univ]

theorem hemisphere_subset_source : LashofAmbientStereographicChart.hemisphere (v:=v) ⊆
    (chart hv).source := by
  rw [chart_source]
  exact LashofAmbientStereographicChart.hemisphere_subset_source hv

theorem equator_subset_source : LashofAmbientStereographicChart.equator (v:=v) ⊆
    (chart hv).source := by
  rw [chart_source]
  exact LashofAmbientStereographicChart.equator_subset_source hv

theorem image_hemisphere : chart hv '' LashofAmbientStereographicChart.hemisphere (v:=v) =
    flatDisk hv := by
  change (coordinates hv ∘ LashofAmbientStereographicChart.chart hv) '' _ = _
  calc
    _ = coordinates hv '' (LashofAmbientStereographicChart.chart hv ''
      LashofAmbientStereographicChart.hemisphere (v:=v)) := (Set.image_image _ _ _).symm
    _ = _ := by rw [LashofAmbientStereographicChart.image_hemisphere]; rfl

theorem image_equator : chart hv '' LashofAmbientStereographicChart.equator (v:=v) =
    flatBoundary hv := by
  change (coordinates hv ∘ LashofAmbientStereographicChart.chart hv) '' _ = _
  calc
    _ = coordinates hv '' (LashofAmbientStereographicChart.chart hv ''
      LashofAmbientStereographicChart.equator (v:=v)) := (Set.image_image _ _ _).symm
    _ = _ := by rw [LashofAmbientStereographicChart.image_equator]; rfl

theorem flatDisk_compact : IsCompact (flatDisk hv) :=
  ((isCompact_closedBall (0:(ℝ ∙ v)ᗮ) 2).prod (isCompact_singleton (x:=(1:ℝ)))).image
    (coordinates hv).continuous

theorem flatDisk_convex : Convex ℝ (flatDisk hv) :=
  ((convex_closedBall (0:(ℝ ∙ v)ᗮ) 2).prod (convex_singleton (1:ℝ))).linear_image
    (coordinates hv).toLinearMap

theorem pole_mem_flatDisk : v ∈ flatDisk hv := by
  refine ⟨(0,1),⟨?_,rfl⟩,?_⟩
  · simp
  · simp

theorem flatDisk_subset_target : flatDisk hv ⊆ (chart hv).target := by
  rw [← image_hemisphere]
  rintro _ ⟨x,hx,rfl⟩
  exact (chart hv).map_source (hemisphere_subset_source hv hx)

theorem inverse_mapsTo_flatDisk : MapsTo (chart hv).symm (flatDisk hv)
    (LashofAmbientStereographicChart.hemisphere (v:=v)) := by
  rw [← image_hemisphere]
  rintro _ ⟨x,hx,rfl⟩
  rwa [(chart hv).left_inv (hemisphere_subset_source hv hx)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def productChart : OpenPartialHomeomorph (E × F) (E × F) :=
  (chart hv).prod (OpenPartialHomeomorph.refl F)
def half : Set (E × F) := LashofAmbientStereographicChart.hemisphere (v:=v) ×ˢ closedBall (0:F) 1
def seam : Set (E × F) := LashofAmbientStereographicChart.equator (v:=v) ×ˢ closedBall (0:F) 1
def flatProduct : Set (E × F) := flatDisk hv ×ˢ closedBall (0:F) 1

omit [NormedSpace ℝ F] in
theorem half_subset_source : half (v:=v) (F:=F) ⊆ (productChart hv).source :=
  fun _ hx => ⟨hemisphere_subset_source hv hx.1,mem_univ _⟩

omit [NormedSpace ℝ F] in
theorem image_half : productChart hv '' half (v:=v) (F:=F) = flatProduct hv := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,hx.2⟩
    rw [← image_hemisphere]
    exact ⟨x.1,hx.1,rfl⟩
  · intro hz
    obtain ⟨x,hx,he⟩ := (show z.1 ∈ chart hv '' LashofAmbientStereographicChart.hemisphere (v:=v) by
      rw [image_hemisphere]; exact hz.1)
    exact ⟨(x,z.2),⟨hx,hz.2⟩,Prod.ext he rfl⟩

omit [NormedSpace ℝ F] in
theorem flatProduct_subset_target : flatProduct hv (F:=F) ⊆ (productChart hv).target :=
  fun _ hx => ⟨flatDisk_subset_target hv hx.1,mem_univ _⟩

omit [NormedSpace ℝ F] in
theorem inverse_mapsTo_flatProduct : MapsTo (productChart hv).symm (flatProduct hv (F:=F))
    (half (v:=v)) := fun _ hx => ⟨inverse_mapsTo_flatDisk hv hx.1,hx.2⟩

omit [NormedSpace ℝ F] in
theorem image_seam : productChart hv '' seam (v:=v) (F:=F) =
    flatBoundary hv ×ˢ closedBall (0:F) 1 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,hx.2⟩
    rw [← image_equator]
    exact ⟨x.1,hx.1,rfl⟩
  · intro hz
    obtain ⟨x,hx,he⟩ := (show z.1 ∈ chart hv '' LashofAmbientStereographicChart.equator (v:=v) by
      rw [image_equator]; exact hz.1)
    exact ⟨(x,z.2),⟨hx,hz.2⟩,Prod.ext he rfl⟩

theorem flatProduct_convex : Convex ℝ (flatProduct hv (F:=F)) :=
  (flatDisk_convex hv).prod (convex_closedBall 0 1)

omit [NormedSpace ℝ F] in
theorem pole_mem_flatProduct : (v,(0:F)) ∈ flatProduct hv := by
  exact ⟨pole_mem_flatDisk hv,by simp⟩

variable [FiniteDimensional ℝ F]
theorem flatProduct_compact : IsCompact (flatProduct hv (F:=F)) :=
  (flatDisk_compact hv).prod (isCompact_closedBall 0 1)

end LashofHemisphereSelfChart
#print axioms LashofHemisphereSelfChart.coordinates
#print axioms LashofHemisphereSelfChart.coordinates_apply
#print axioms LashofHemisphereSelfChart.chart
#print axioms LashofHemisphereSelfChart.chart_source
#print axioms LashofHemisphereSelfChart.hemisphere_subset_source
#print axioms LashofHemisphereSelfChart.equator_subset_source
#print axioms LashofHemisphereSelfChart.image_hemisphere
#print axioms LashofHemisphereSelfChart.image_equator
#print axioms LashofHemisphereSelfChart.flatDisk_compact
#print axioms LashofHemisphereSelfChart.flatDisk_convex
#print axioms LashofHemisphereSelfChart.pole_mem_flatDisk
#print axioms LashofHemisphereSelfChart.flatDisk_subset_target
#print axioms LashofHemisphereSelfChart.inverse_mapsTo_flatDisk
#print axioms LashofHemisphereSelfChart.productChart
#print axioms LashofHemisphereSelfChart.half_subset_source
#print axioms LashofHemisphereSelfChart.image_half
#print axioms LashofHemisphereSelfChart.flatProduct_subset_target
#print axioms LashofHemisphereSelfChart.inverse_mapsTo_flatProduct
#print axioms LashofHemisphereSelfChart.image_seam
#print axioms LashofHemisphereSelfChart.flatProduct_convex
#print axioms LashofHemisphereSelfChart.pole_mem_flatProduct
#print axioms LashofHemisphereSelfChart.flatProduct_compact
