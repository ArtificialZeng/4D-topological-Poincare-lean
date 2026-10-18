import OriginalCenterCompression

noncomputable section
set_option autoImplicit false
namespace DSOriginalChartCompression
open Set Metric Topology
open OriginalCenterCompression

#check @Set.image_comp

example {M : Type*} [MetricSpace M] (c : OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (s : Set E4) :
    (c.trans H.toOpenPartialHomeomorph) '' s = H '' (c '' s) := by
  rw [OpenPartialHomeomorph.coe_trans, Set.image_comp]
  simp

end DSOriginalChartCompression
