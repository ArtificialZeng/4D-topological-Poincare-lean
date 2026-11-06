import RepairedAtCleanLiteral
import CleanPhysicalArcsCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCleanBoundaryArcs

/-- Apply the clean arc construction to the given repair and its retained
incidence equivalence. The original feet are transported by exact equality. -/
theorem actual_repaired_at_clean : repairedAtCleanTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit
    hRadius hDiskPairs hOldFeet hOld
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hUnit⟩ := hOld
  have hNewFeet (i : Option (Sum J J)) :
      ((E' i).val.2 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [hValues i]
    exact hOldFeet i
  have hArcs : cleanArcPairProperty S' g R E' := by
    intro i j hij
    exact ActualRepairedSphereCleanArcs.actual_clean_physical_arcs X _ S' g R
      hRadius E' hPhysicalInj hSpherePairs hDiskPairs i j hij (hNewFeet i) (hNewFeet j)
  exact ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hUnit⟩

theorem actual_repaired_at_clean_forget : repairedAtCleanForgetTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit h
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,_hArcs,hUnit⟩ := h
  exact ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hUnit⟩

end Poincare4D.ActualOriginalCleanBoundaryArcs
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean
#print axioms Poincare4D.ActualOriginalCleanBoundaryArcs.actual_repaired_at_clean_forget
