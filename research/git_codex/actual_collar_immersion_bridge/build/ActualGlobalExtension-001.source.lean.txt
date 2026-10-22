import LensGlobalExtension

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualCollarImmersionBridge
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- CP1 is produced from the original lens filling. The original interior
condition shrinks the actual outer collar, and is retained by the extension. -/
theorem actualGlobalCollarExtensionTarget_holds : actualGlobalCollarExtensionTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N hNo hNf hNC hag hinterior
  have hI : IsOpen {x : X | JFour.IsInteriorPoint x} :=
    JFour.isOpen_interior (n := ∞) (by simp)
  obtain ⟨δ,V,hVo,hVf,hVN,hδF,hδC,hδI,x₀,hfar⟩ := lens_global_extension F C.map N
    hNo hNf (C.smooth.continuousOn.mono hNC) hag _ hI hinterior
  refine ⟨δ,V,3,hVo,hVf,hVN,by norm_num,?_,hδF,hδC,hδI,⟨x₀,hfar⟩,?_⟩
  · intro z hz
    simpa only [mem_ball,dist_zero_right] using
      (lens_norm_le ⟨z,hz⟩).trans_lt (by norm_num : (1:ℝ)<3)
  · intro z hz
    rcases hz with hz | hz
    · have hCz := C.smooth.contMDiffAt (C.open_neighborhood.mem_nhds (hNC (hVN hz)))
      exact hCz.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hz)
        (fun w hw => hδC w hw))
    · have ho : IsOpen {w : Plane | 3<‖w‖} := isOpen_lt continuous_const continuous_norm
      exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds hz) (fun w hw => hfar w hw))

end Poincare4D.ActualCollarImmersionBridge
#print axioms Poincare4D.ActualCollarImmersionBridge.actualGlobalCollarExtensionTarget_holds
