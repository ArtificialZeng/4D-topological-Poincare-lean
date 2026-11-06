import OriginalWhitneyThickenedAtTarget
import OriginalSignedPairSquaresCore
import OriginalPairCornerThickeningCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalWhitneyThickenedFamily
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualOriginalSignedPairSquares (originalSignedPairSquaresTarget_holds)
open ActualOriginalPairCornerThickening
  (matchedCircleWithBothThickeningsForPairProperty originalPairCornerThickeningTarget_holds)
open ActualRetainedWhitneyCorners (matchedCircleWithCornersForPairProperty)
open ActualOriginalSignedWhitneyCorners (repairedSphereAtWithSignedCornersProperty)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Keep the complete repaired witness and the original realizing labels. -/
theorem actual_original_thickened_corners_at : originalWhitneyThickenedAtTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit
    hSmoothG hMu hLower hUpper hOld
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,hCorners⟩ := hOld
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,?_⟩
  intro L hRealizes k hMatch
  have hNonzero : mu k ≠ 0 := by
    rcases hMu k with h | h <;> simp [h]
  have hSquares := originalSignedPairSquaresTarget_holds X (Option (Sum J J)) oX S S' g R E E'
    (some (Sum.inl k)) (some (Sum.inr k)) (-mu k) (mu k)
    hSmooth hSmoothG hInterior hPhysicalInj hCoefficients (hLower k) (hUpper k)
    (neg_ne_zero.mpr hNonzero) hNonzero (hCorners L hRealizes k hMatch)
  exact originalPairCornerThickeningTarget_holds X (Option (Sum J J)) S' g R E'
    (some (Sum.inl k)) (some (Sum.inr k)) hSquares

private theorem matched_corners_of_thickened {X J : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : J ≃ expandedSphereHits S g R) (i j : J)
    (h : matchedCircleWithBothThickeningsForPairProperty S g R E i j) :
    matchedCircleWithCornersForPairProperty S g R E i j := by
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1,_,_⟩ := h
  exact ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1⟩

theorem actual_original_thickened_corners_at_forget {X J : Type}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] [Fintype J]
    (S : C(CellBoundary 3,X)) (g : ℂ → X) (R : ℝ)
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (mu : J → ℤ) (sigmaUnit : ℤ)
    (h : repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit) :
    repairedSphereAtWithSignedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit := by
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,hCorners⟩ := h
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,?_⟩
  intro L hRealizes k hMatch
  exact matched_corners_of_thickened S' g R E' _ _ (hCorners L hRealizes k hMatch)

end Poincare4D.ActualOriginalWhitneyThickenedFamily
#print axioms Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_thickened_corners_at
#print axioms Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_thickened_corners_at_forget
