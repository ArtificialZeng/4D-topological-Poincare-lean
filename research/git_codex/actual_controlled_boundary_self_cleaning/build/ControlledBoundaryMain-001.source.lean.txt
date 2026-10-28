import ControlledCurvesCore
import CircleBoundaryParameter

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- The actual unit circle is supplied by a globally smooth curve with proved
coverage. Its full-source cleanliness and all controls hold for ONE final map. -/
theorem controlledBoundarySelfCleaningTarget_holds : controlledBoundarySelfCleaningTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hno hprotected hSphere
    A hA hdUA ι _ Bs Os hBs hOs hdBsOs
  obtain ⟨β,hReplacement,hClean⟩ := controlledProtectedCurvesTarget_holds X d hd S U hS hU
    himm hint htrans hno hprotected 1 (fun _ : Fin 1 => boundaryCircle)
    (fun _ => boundaryCircle_smooth)
    (fun _ t _ => hSphere (boundaryCircle_mem_sphere t))
    A hA hdUA ι Bs Os hBs hOs hdBsOs
  refine ⟨β,hReplacement,?_⟩
  intro x hx z hz heq
  obtain ⟨t,ht,htx⟩ := boundaryCircle_covers x hx
  have h := hClean 0 t ht z hz (by simpa only [htx] using heq)
  simpa only [htx] using h

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundarySelfCleaningTarget_holds
