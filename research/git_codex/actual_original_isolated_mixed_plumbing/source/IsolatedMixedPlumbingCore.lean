import PlumbingAtRadius
import MixedBranchIsolation
import ControlledPlumbingRadius

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualDoublePointPlumbing

/-- The neighborhood excludes ALL other actual source branches. The radius is
selected from this neighborhood AND both true source domains, then the actual
closed plumbing and native quotient bases are constructed at THAT radius. -/
theorem isolatedMixedPlumbingTarget_holds : isolatedMixedPlumbingTarget := by
  intro X _ _ _ _ f g hf hg S K hS hK x y q hx hy hxInt hyInt hint htrans hleft hright
  obtain ⟨C⟩ := doublePointTarget_holds X f g hf hg x y q hx hy hint htrans
  obtain ⟨N,hN,hqN,hNC,hLeftIso,hRightIso⟩ :=
    mixed_branch_isolation hf.continuous hg.continuous S K hS hK C hleft hright
  obtain ⟨r,hr,hrc,htarget,hLeftClosed,hRightClosed,hLeftActual,hRightActual⟩ :=
    controlled_mixed_plumbing_radius C S K hxInt hyInt N hN hqN
  obtain ⟨P,hPC,hPr⟩ := plumbing_at_radius hf hg C r hr hrc htarget
  refine ⟨{
    plumbing := P
    neighborhood := N
    neighborhood_open := hN
    center_mem := hqN
    neighborhood_chart := by simpa only [hPC] using hNC
    left_closed_in := by simpa only [hPC,hPr] using hLeftClosed
    right_closed_in := by simpa only [hPC,hPr] using hRightClosed
    left_actual_source := by simpa only [hPr] using hLeftActual
    right_actual_source := by simpa only [hPr] using hRightActual
    left_source_isolation := by simpa only [hPC] using hLeftIso
    right_source_isolation := by simpa only [hPC] using hRightIso
    left_entire_axis := ?_
    right_entire_axis := ?_ }⟩
  · intro z hz hzN
    have hu : z-x∈ball (0:ℂ) C.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hLeftIso z hz hzN
    have heq : x+(z-x)=z := by abel
    simpa only [hPC,heq] using C.left_axis (z-x) hu
  · intro z hz hzN
    have hv : z-y∈ball (0:ℂ) C.radius := by
      simpa only [mem_ball,dist_zero_right,dist_eq_norm,sub_zero] using hRightIso z hz hzN
    have heq : y+(z-y)=z := by abel
    simpa only [hPC,heq] using C.right_axis (z-y) hv

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget_holds
