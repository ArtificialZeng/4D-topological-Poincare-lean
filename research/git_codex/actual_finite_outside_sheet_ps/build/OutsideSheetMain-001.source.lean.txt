import OutsideSheetGeometry
import OutsideSheetRank

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open Set Metric Topology GlobalSelfPlumbing
open scoped ContDiff

/-- Both original outside boundary sheets have actual regular halfspace charts,
including every physical boundary point belonging to these sheets. -/
theorem outsideSheetTarget_holds : outsideSheetTarget := by
  refine ⟨isOpen_domain,?_,?_,?_⟩
  · intro n sign b c
    exact ⟨chart sign b c,isOpenEmbedding_chart sign b c,chart_representative sign b c,
      chart_boundary_iff sign b c⟩
  · intro n sign b q hq
    obtain ⟨c,p,hp,ht,hθ⟩ := sheet_coverage sign b q hq
    exact ⟨c,p,chart sign b c,isOpenEmbedding_chart sign b c,
      chart_representative sign b c,hp,ht,hθ⟩
  · intro n b c
    exact ⟨physical_contDiff n b c,physical_derivative_injective n b c⟩

end Poincare4D.ActualFiniteOutsideSheetPS
