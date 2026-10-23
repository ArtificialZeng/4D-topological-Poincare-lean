import BlockNegativeCollapseCore
import CornerEdgeNDRMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockNegativeFaceCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder RelativeMappingCylinderCollapse
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

/-- Original full-negative-face relative collapse; edge NDR is constructed, not assumed. -/
theorem actualBlockNegativeFaceCollapseTarget_holds :
    actualBlockNegativeFaceCollapseTarget := by
  intro n sign
  obtain ⟨D⟩ := ActualCornerEdgeNDR.actualCornerEdgeNDRTarget_holds n sign
  obtain ⟨H,h0,hfixed,hfinish,hray⟩ := exists_negative_motion sign D
  let R := negativeMotionRetract sign H h0 hfixed hfinish
  refine ⟨D,H,R,h0,hfixed,hfinish,?_,hray,rfl,fun _ => rfl⟩
  intro s z w
  exact hfixed s _ (Or.inr ⟨(z,w),rfl⟩)

#print axioms actualBlockNegativeFaceCollapseTarget_holds
end Poincare4D.ActualBlockNegativeFaceCollapse
