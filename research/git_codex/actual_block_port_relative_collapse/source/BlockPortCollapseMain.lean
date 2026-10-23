import BlockPortCollapseCore
import AttachingCoreNDRMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockPortRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR
open RelativeMappingCylinderCollapse

/-- A genuine single-port relative collapse on the original signed plumbing block.
Both the actual tube NDR and the homotopy are constructed from `n`, `sign`, and `k`. -/
theorem actualBlockPortRelativeCollapseTarget_holds :
    actualBlockPortRelativeCollapseTarget := by
  intro n sign k
  obtain ⟨D,hmotion,hdist,hK⟩ := actualAttachingCoreNDRTarget_holds n sign k
  obtain ⟨H,h0,hcore,hray,hfixed,hfinish,hformula⟩ := exists_port_motion sign k D
  refine ⟨D,hmotion,hdist,hK,H,h0,hcore,hray,hfixed,hfinish,hformula,?_⟩
  intro s z w t
  rw [hformula]
  change blockRay sign
      (D.motion (motionTime s t (D.distance (originalPositiveTube sign k (z,w))),
        originalPositiveTube sign k (z,w)),
       cylinderHeight s t (D.distance (originalPositiveTube sign k (z,w)))) = _
  rw [hmotion]

#print axioms actualBlockPortRelativeCollapseTarget_holds
end Poincare4D.ActualBlockPortRelativeCollapse
