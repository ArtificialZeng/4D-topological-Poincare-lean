import HandleAnnularComparison
noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Topology

theorem handleQuotientTopology_holds : handleQuotientTopologyTarget := by
  intro _ P θ hA
  obtain ⟨Y,mY,q,hq,hproper⟩ := exists_handle_metric_quotient hA
  refine ⟨⟨Y,mY,q,hq⟩,?_⟩
  intro Z _ q hq
  have hs := annularImage_saturated P θ hq
  have hc := collar_saturated hA hq
  exact ⟨handle_quotient_proper hA q hq,central_fibre hq,
    open_image_saturated q annularImage hq.1 annularImage_open hs,hs,
    open_image_saturated q collarRegion hq.1 collarRegion_open hc,
    quotient_imageRestriction q collarRegion hq.1 collarRegion_open hc,
    collar_restriction_injective hA hq,fun qa hqa => annular_quotient_diagram hA hq qa hqa⟩

end Poincare4D.IdealHandleModel
