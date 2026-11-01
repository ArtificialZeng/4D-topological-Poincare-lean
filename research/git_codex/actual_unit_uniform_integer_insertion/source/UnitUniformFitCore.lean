import UnitUniformTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitUniformIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualUnitPolarTwistPatch ActualIntegerFrequencyTwistPatch ActualIntegerUniformFitting
abbrev Four := ActualUnitPolarTwistPatch.Four
abbrev Plane := ActualUnitPolarTwistPatch.Plane

lemma unitUniformPhysicalTarget_holds : unitUniformPhysicalTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E bound hb
  let H : Set Four := E.chart.source ∩ {q | |q 2|<min bound (1/4)}
  have hH : IsOpen H := E.chart.open_source.inter
    (isOpen_lt (by fun_prop) continuous_const)
  have h0 : ActualNativeTwistRoom.center∈H := by
    refine ⟨E.center_source,?_⟩
    change |(0 : ℝ)|<min bound (1/4)
    rw [abs_zero]
    exact lt_min hb (by norm_num)
  obtain ⟨epsilon,he,hall⟩ := uniformCompactFittingTarget_holds (1/2) H hH h0
  obtain ⟨V0,_hV0,hRect0,hfit0⟩ := hall 0
  have hsample : ((1/2 : ℝ),1)∈ClosedBoundaryTwistPatch.rectangle := by
    norm_num [ClosedBoundaryTwistPatch.rectangle]
  have hbound := (hfit0 ((1/2 : ℝ),1) (hRect0 hsample)).1.2
  change |epsilon*1|<min bound (1/4) at hbound
  rw [mul_one,abs_of_pos he] at hbound
  have hcaller := (lt_min_iff.mp hbound).1
  have hquarter := (lt_min_iff.mp hbound).2
  refine ⟨epsilon,he,hcaller,hquarter,?_⟩
  intro m
  obtain ⟨V,hV,hRect,hFit⟩ := hall m
  have hfit : ∀ q∈V,
      centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)∈E.chart.source ∧
      centeredScale epsilon (multiPatch m q)∈E.chart.source := by
    intro q hq
    constructor
    · rw [scale_eq_affine]
      exact (hFit q hq).1.1
    · rw [scale_eq_affine]
      exact (hFit q hq).2.1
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
    source_boundary := unitSource_boundary he hquarter },rfl⟩
  intro u hu
  have h := actual_baseline E epsilon (u,0) (hfit (u,0) (hRect (hBottom u hu))).1
  simpa only [physicalPatch,physicalBaseline,multi_bottom,ClosedBoundaryTwistPatch.straightBaseline] using h
end Poincare4D.ActualUnitUniformIntegerInsertion
#print axioms Poincare4D.ActualUnitUniformIntegerInsertion.unitUniformPhysicalTarget_holds
