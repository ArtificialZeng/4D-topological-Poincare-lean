import OriginalCenterCompression

noncomputable section
set_option autoImplicit false
namespace DSOriginalChartCompression
open Set Metric Topology
open OriginalCenterCompression

#check @OriginalCenterCompression.exists_original_center_compression
#check @Homeomorph.toOpenPartialHomeomorph
#check @OpenPartialHomeomorph.trans
#check @OpenPartialHomeomorph.trans_apply
#check @OpenPartialHomeomorph.trans_source
#check @Homeomorph.image_eq_preimage_symm
#check @LocallyFinite.preimage_continuous
#check @Set.image_inter
#check @Set.disjoint_iff_inter_eq_empty
#check @Homeomorph.toOpenPartialHomeomorph_apply
#check @Homeomorph.toOpenPartialHomeomorph_source

example {M : Type*} [TopologicalSpace M] (H : M ≃ₜ M) :
    H.toOpenPartialHomeomorph.source = univ := by simp

example {M : Type*} [TopologicalSpace M] (H : M ≃ₜ M) (x : M) :
    H.toOpenPartialHomeomorph x = H x := by simp

example {M : Type*} [MetricSpace M] (c : OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) :
    (c.trans H.toOpenPartialHomeomorph).source = c.source := by
  rw [OpenPartialHomeomorph.trans_source]; simp

variable {M : Type*} [MetricSpace M]
example (c : OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (s : Set E4) :
    (c.trans H.toOpenPartialHomeomorph) '' s = H '' (c '' s) := by
  rw [OpenPartialHomeomorph.coe_trans, Set.image_image]

end DSOriginalChartCompression
