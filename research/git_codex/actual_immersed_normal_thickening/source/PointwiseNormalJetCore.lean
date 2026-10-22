import NativeNormalBlock

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualSmoothNormalFrameApproximation

/-- Original raw data produce the actual native smooth frame and an invertible
normal first-jet candidate everywhere on its actual open neighbourhood. -/
theorem pointwiseNormalJetTarget_holds : pointwiseNormalJetTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨Ω,hΩ,hSΩ,hr,hi,v,hv,hbasis⟩ := actualSmoothNormalFrameTarget_holds X d hd S hS himm hint
  refine ⟨Ω,hΩ,hSΩ,hr,hi,v,hv,?_⟩
  intro z hz
  obtain ⟨b,hb⟩ := hbasis z hz
  obtain ⟨L,hLh,hLv⟩ := native_normal_block d z (hr z hz) (fun i=>v i z) b hb
  exact ⟨b,hb,L,hLh,hLv⟩

end Poincare4D.ActualImmersedNormalThickening
