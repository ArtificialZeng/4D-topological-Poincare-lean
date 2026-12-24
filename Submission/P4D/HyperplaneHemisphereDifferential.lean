import Submission.P4D.Port436
import Submission.P4D.HyperplaneHemisphereChart

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric CategoryTheory
open scoped RealInnerProductSpace

namespace LashofHyperplaneHemisphereChart
open LashofHemisphereSelfChart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v : E} (hv : ‖v‖ = 1)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def sectionHalf (L : E →L[ℝ] ℝ) : Set (E × F) :=
  (LashofAmbientStereographicChart.hemisphere (v := v) ∩ {x | L x = 0}) ×ˢ closedBall (0:F) 1

def sectionFlat (L : E →L[ℝ] ℝ) : Set (E × F) :=
  (flatDisk hv ∩ {x | L x = 0}) ×ˢ closedBall (0:F) 1

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem sectionHalf_subset_source (L : E →L[ℝ] ℝ) :
    sectionHalf (v := v) (F := F) L ⊆ (productChart hv).source :=
  fun _ hx => ⟨hemisphere_subset_source hv hx.1.1, mem_univ _⟩

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem image_sectionHalf (L : E →L[ℝ] ℝ) (hLv : L v = 0) :
    productChart hv '' sectionHalf (v := v) (F := F) L = sectionFlat hv L := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,hx.2⟩
    rw [← image_hemisphere_inter_kernel hv L hLv]
    exact ⟨x.1,hx.1,rfl⟩
  · intro hy
    obtain ⟨x,hx,he⟩ := (show y.1 ∈ chart hv ''
        (LashofAmbientStereographicChart.hemisphere (v := v) ∩ {x | L x = 0}) by
      rw [image_hemisphere_inter_kernel hv L hLv]; exact hy.1)
    exact ⟨(x,y.2),⟨hx,hy.2⟩,Prod.ext he rfl⟩

theorem sectionFlat_compact (L : E →L[ℝ] ℝ) :
    IsCompact (sectionFlat hv (F := F) L) :=
  ((flatDisk_compact hv).inter_right (isClosed_eq L.continuous continuous_const)).prod
    (isCompact_closedBall _ _)

omit [FiniteDimensional ℝ F] in
theorem sectionFlat_convex (L : E →L[ℝ] ℝ) :
    Convex ℝ (sectionFlat hv (F := F) L) := by
  apply Convex.prod _ (convex_closedBall _ _)
  apply (flatDisk_convex hv).inter
  exact (convex_singleton (0 : ℝ)).linear_preimage L.toLinearMap

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem sectionFlat_mem (L : E →L[ℝ] ℝ) (hLv : L v = 0) :
    (v,(0:F)) ∈ sectionFlat hv L := by
  exact ⟨⟨pole_mem_flatDisk hv,hLv⟩,by simp⟩

include hv in
/-- Actual original-model comparison on a hemisphere with one additional
linear equation, times the original free disk. The entire flattened carrier
and both homotopies are constructed; no equivalence premise is assumed. -/
theorem sectionHalf_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ (E × F) = 4) (L : E →L[ℝ] ℝ) (hLv : L v = 0) :
    ∃ r : LashofFormalGermSSet.formal (E := E × F) (E × F) (E × F) (sectionHalf (v := v) L) ⟶
        LashofRegularGermSSet.regular (E × F) (E × F) (sectionHalf (v := v) L),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F)
          (sectionHalf (v := v) L) ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F)
          (sectionHalf (v := v) L)) (𝟙 _)) := by
  let e := productChart (F := F) hv
  have hsrc : sectionHalf (v := v) L ⊆ e.source := sectionHalf_subset_source hv L
  have htgt : sectionFlat hv L ⊆ e.target :=
    fun _ hx => ⟨flatDisk_subset_target hv hx.1.1,mem_univ _⟩
  have hf : MapsTo e (sectionHalf (v := v) L) (sectionFlat hv L) := by
    intro x hx
    rw [← image_sectionHalf hv L hLv]
    exact mem_image_of_mem e hx
  have hb : MapsTo e.symm (sectionFlat hv L) (sectionHalf (v := v) L) := by
    rw [← image_sectionHalf hv L hLv]
    rintro _ ⟨x,hx,rfl⟩
    rwa [e.left_inv (hsrc hx)]
  let a := LashofRegularSourceChart.chartIso (Q := E × F) e.symm htgt hsrc hb hf
  let b := LashofFormalSourceChart.sourceIsoTo (E := E × F) (Q := E × F) e.symm htgt hsrc hb hf
  obtain ⟨r,h0,h1⟩ :=
    LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
      h4 (sectionFlat_compact hv L) (sectionFlat_convex hv L) (v,0) (sectionFlat_mem hv L hLv)
  exact DS030.nonempty_transport a b
    (LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F) (sectionHalf (v := v) L))
    (LashofFormalGermSSet.differential (E := E × F) (E × F) (E × F) (sectionFlat hv L))
    (LashofSourceChartDifferential.differential_square e.symm htgt hb) r h0 h1

end LashofHyperplaneHemisphereChart
#print axioms LashofHyperplaneHemisphereChart.sectionHalf_differential_homotopy_equivalence
