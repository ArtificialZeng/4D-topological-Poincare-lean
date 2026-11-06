import OriginalSignedCornerAtLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalSignedWhitneyCorners
open ActualRetainedWhitneyCorners (actual_retained_signed_corner_pair)

/-- Keep the complete repaired witness and use the same original realizing
label function for each of its lower and upper signed pairs. -/
theorem actual_original_signed_corners_at : originalSignedCornerAtTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit
    hSmoothG hMu hLower hUpper hOld
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle⟩ := hOld
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,?_⟩
  intro L hRealizes k hMatch
  have hNonzero : mu k ≠ 0 := by
    rcases hMu k with h | h <;> simp [h]
  have hDifferent : (some (Sum.inl k) : Option (Sum J J)) ≠ some (Sum.inr k) := by simp
  exact actual_retained_signed_corner_pair X (Option (Sum J J)) oX S S' g R E E'
    (some (Sum.inl k)) (some (Sum.inr k)) (-mu k) (mu k) hSmooth hSmoothG
    hCoefficients (hLower k) (hUpper k) (neg_ne_zero.mpr hNonzero) hNonzero
    (hCircle L hRealizes _ _ hDifferent hMatch)

end Poincare4D.ActualOriginalSignedWhitneyCorners
#print axioms Poincare4D.ActualOriginalSignedWhitneyCorners.actual_original_signed_corners_at
