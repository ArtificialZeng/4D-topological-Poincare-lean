import ActualAttachingTubeRadial

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract

theorem actualAttachingTubeTarget_holds : actualAttachingTubeTarget := by
  intro n sign k
  obtain ⟨R,hR,hscope⟩ := exists_original_larger_radius sign k
  let e := widePositiveChart sign k R hscope
  have he : IsOpenEmbedding e := isOpenEmbedding_widePositiveChart sign k R hscope
  refine ⟨R,hR,e,he,widePositiveChart_restrict sign k R hscope hR,
    wideBoundaryChart_avoids_collar sign k R hscope,
    localRadialDeformation e he,localRadialDeformation_formula e he,
    localRadialDeformation_zero e he,
    localRadialDeformation_center e he ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR),?_⟩
  intro x
  obtain ⟨⟨z,w⟩,rfl⟩ := (chartRangeHomeomorph e he).surjective x
  refine ⟨z,?_⟩
  have hh := congrArg (fun p : PositiveBoundary sign => p.val)
    (localRadialDeformation_formula e he 1 z w)
  change ExplicitFiniteGeneratorTubes.coreCircle sign k z =
    (localRadialDeformation e he (1,⟨e (z,w),⟨(z,w),rfl⟩⟩)).val.val
  rw [hh]
  have hr : radialDisk R 1 w =
      ⟨0,by simpa using (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans hR⟩ :=
    Subtype.ext (radialDisk_one_val R w)
  rw [hr]
  exact (widePositiveChart_restrict sign k R hscope hR z
    (ExplicitFiniteGeneratorTubes.center sign k)).symm

#print axioms actualAttachingTubeTarget_holds
end Poincare4D.ActualStageSpineRelativeCollapse
