import FlatGeometry
import FlatQuotient
import FlatBottom
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

theorem actualDiskQuotientTarget_holds : actualDiskQuotientTarget := by
  refine ⟨?_,actual_decomposition,reading_joint_continuous,bottom_coordinates,bottom_nonzero,
    null_continuous,null_nonzero,null_start,null_finish,null_endpoint_coherent⟩
  intro p
  exact ⟨reading_kernel p,reading_surjective p,quotientEquiv p,quotientEquiv_mk p,
    (quotientEquiv_mk p (n1 p)).trans (reading_columns p).1,
    (quotientEquiv_mk p e3).trans (reading_columns p).2,
    (quotientEquiv_mk p e1).trans (reading_e1 p)⟩

/-- Both unchanged frozen raw targets, produced without successful geometry/frame premises. -/
theorem endpointFlatPacket : endpointFlatStripTarget ∧ actualDiskQuotientTarget :=
  ⟨endpointFlatStripTarget_holds,actualDiskQuotientTarget_holds⟩
end Poincare4D.EndpointFlatTwistStrip
