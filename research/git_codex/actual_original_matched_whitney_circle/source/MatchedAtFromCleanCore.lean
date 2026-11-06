import MatchedAtFromCleanLiteral
import MatchedSheetWhitneyCircleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMatchedWhitneyCircle
open ActualMatchedWhitneyBoundary (actual_matched_sheet_whitney_circle)

/-- Use the original label function after its supplied transport. This extends
the same repaired sphere, original disk, and endpoint incidence equivalence. -/
theorem actual_matched_at_from_clean : matchedAtFromCleanTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit
    hR hSmoothG hRankG hOld
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,hTransport⟩ := hOld
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,hTransport,?_⟩
  intro L hOriginal i j hij hEqual
  exact actual_matched_sheet_whitney_circle X _ S' g R hR hg E' qUnit y0 hu'
    L (hTransport L hOriginal) hSmooth hSmoothG hRank hRankG hArcs i j hij hEqual

theorem actual_matched_at_forget : matchedAtForgetTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit h
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,hTransport,_⟩ := h
  exact ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,hTransport⟩

end Poincare4D.ActualOriginalMatchedWhitneyCircle
#print axioms Poincare4D.ActualOriginalMatchedWhitneyCircle.actual_matched_at_from_clean
#print axioms Poincare4D.ActualOriginalMatchedWhitneyCircle.actual_matched_at_forget
