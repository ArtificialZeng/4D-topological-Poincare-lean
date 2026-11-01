import UnitPolarPrescribedRay

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs

lemma unitPolarTwistTarget_holds : unitPolarTwistTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m bound hb
  obtain ⟨epsilon,he,hcaller,hquarter,V,hV,hRect,hfit⟩ := exists_actual_fit E m bound hb
  have hBottom (u : ℝ) (hu : u∈Icc (0 : ℝ) 1) : (u,0)∈ClosedBoundaryTwistPatch.rectangle :=
    ⟨hu,by norm_num⟩
  refine ⟨{
    epsilon := epsilon
    positive := he
    below_caller := hcaller
    below_quarter := hquarter
    V := V
    open_V := hV
    rectangle_in := hRect
    fit := hfit
    patch_smooth := actual_patch_smooth E epsilon m V (fun q hq => (hfit q hq).2)
    baseline_smooth := actual_baseline_smooth E epsilon V (fun q hq => (hfit q hq).1)
    patch_rank := fun q hq => physical_patch_rank E he m q (hfit q hq).2
    patch_injective := actual_patch_injective E he m (fun q hq => (hfit q (hRect hq)).2)
    patch_embedding := actual_patch_embedding E he m V hRect (fun q hq => (hfit q hq).2)
    values_U := fun q hq => ⟨E.source_values _ (hfit q hq).2,E.source_values _ (hfit q hq).1⟩
    baseline_formula := fun q hq => actual_baseline E epsilon q (hfit q hq).1
    bottom := ?_
    ray := actual_ray E epsilon
    chart_e1_not_tangent := fun u hu => pushed_e1_not_tangent E epsilon m u
      (hfit (u,0) (hRect (hBottom u hu))).2
    prescribed_normal := fun u hu => actual_prescribed_normal E he m u
      (hfit (u,0) (hRect (hBottom u hu))).2
    source_in_disk := unitSource_in_disk he hquarter
    source_interior := unitSource_interior he hquarter
    source_boundary := unitSource_boundary he hquarter }⟩
  intro u hu
  have h := actual_baseline E epsilon (u,0) (hfit (u,0) (hRect (hBottom u hu))).1
  simpa only [physicalPatch,physicalBaseline,multi_bottom,ClosedBoundaryTwistPatch.straightBaseline] using h
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget_holds
