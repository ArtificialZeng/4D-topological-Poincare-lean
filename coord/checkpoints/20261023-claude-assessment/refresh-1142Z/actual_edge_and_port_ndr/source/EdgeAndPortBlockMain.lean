import EdgeAndPortNDRMain
import EdgeAndPortBlockGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualKinkyBlockMappingCylinder ActualMultiportCoreNDR ActualBlockNegativeFaceCollapse
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)

theorem actualEdgeAndPortBlockTarget_holds : actualEdgeAndPortBlockTarget := by
  intro n sign
  obtain ⟨D⟩ := actualEdgeAndPortNDRTarget_holds n sign
  let e := (blockPresentation sign).realization
  let S := relativeSDR D (blockProjection sign)
  let R := StrongDeformationRetract.congr (joint_relativeCore_realization sign) (S.homeomorphImage e)
  let H := R.homotopy.toHomotopy.toContinuousMap
  have hfixed (s : I) (x : Block sign) (hx : x∈edgeAndPortSpine sign) : H (s,x)=x :=
    R.homotopy_fixed_on s hx
  refine ⟨D,H,R,?_,hfixed,?_,?_,?_,?_,rfl,?_⟩
  · intro x
    exact R.homotopy.apply_zero x
  · intro x
    change R.homotopy (1,x)∈edgeAndPortSpine sign
    rw [R.homotopy.apply_one]
    exact (R.retraction x).property
  · intro s z w
    exact hfixed s _ (Or.inl (Or.inr (mem_range_self (z,w))))
  · intro k s z t
    exact hfixed s _ (Or.inr ⟨k,z,t,rfl⟩)
  · intro s b t
    change e (relativeMotion D (blockProjection sign) (s,e.symm (blockRay sign (b,t)))) = _
    rw [←realization_ray sign b t,e.symm_apply_apply,relativeMotion_product]
    exact realization_ray sign _ _
  · intro x
    exact (R.homotopy.apply_one x).symm

#print axioms actualEdgeAndPortBlockTarget_holds
end Poincare4D.ActualEdgeAndPortNDR
