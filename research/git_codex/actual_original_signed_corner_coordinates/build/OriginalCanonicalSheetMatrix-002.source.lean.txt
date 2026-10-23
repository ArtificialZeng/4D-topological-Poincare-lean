import OriginalComplexJointAlgebra
import OriginalCoordinateDerivativeTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ActualOriginalStationarySourceChart CanonicalSphereArcNormal
open ManifoldRelativeImmersion CleanArcRealization ActualNativeColumnChartTransport
open ActualIntersectionSign ActualEndpointIntersectionCoefficients

/-- Fixed basis conversion matches the existing ambient coordinates exactly. -/
theorem nativeFourCoordinates_repr (v : FourSpace) :
    euclideanCoordinates4 (nativeFourCoordinates.symm v) = fourBasis.repr v := by
  change euclideanCoordinates4 (euclideanCoordinates4.symm (fourBasis.equivFunL v)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Canonical source columns after the actual chart transition, as the same
finite matrix used by the original intersection coefficients. -/
theorem canonical_sheet_matrix_transport
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : CellBoundary 3 → X) (hf : ContMDiff 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour ∞ f)
    (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) ∞ γ)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hc : ∀ u ∈ Icc (-1:ℝ) 1, (u:ℂ) ∈ c.target ∧ c.symm (u:ℂ)=γ ((u+1)/2))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (hx : f (γ t) ∈ Φ.target) :
    transportedComplexSheetMatrix
      (fderiv ℝ (Φ.symm ∘ f ∘ c.symm) ((2*t-1:ℝ):ℂ))
      (fderiv ℝ (sourceTransition γ (nativeSourceChart c)) (t,0)) =
    sheetMatrix ((nativeAmbientDerivative Φ (f (γ t)) hx).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour f (γ t)).comp
        (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γ t 1)
          (canonicalNativeNormal γ t)))) := by
  have hcol (v : ℝ×ℝ) := coordinate_source_derivative_transport f hf γ hγ c Φ hc t ht hx v
  ext i j
  fin_cases j
  · dsimp only [transportedComplexSheetMatrix]
    simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, ite_true]
    rw [hcol,sphereVariation_first_column γ hγ]
    change _ = euclideanCoordinates4 (nativeFourCoordinates.symm
      (mfderiv JFour (IPlane.prod IPlane) Φ.symm (f (γ t))
        ((mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour f (γ t))
          (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γ t 1)
            (canonicalNativeNormal γ t) (euclideanCoordinates2.symm (Pi.single 0 1)))))) i
    rw [nativeFourCoordinates_repr]
    simp [sourcePair]
  · dsimp only [transportedComplexSheetMatrix]
    simp only [show (⟨1, by decide⟩ : Fin 2) ≠ 0 from by decide, ite_false]
    rw [hcol,sphereVariation_second_column]
    change _ = euclideanCoordinates4 (nativeFourCoordinates.symm
      (mfderiv JFour (IPlane.prod IPlane) Φ.symm (f (γ t))
        ((mfderiv 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) JFour f (γ t))
          (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualSmoothMorseNormalProducts.E2) γ t 1)
            (canonicalNativeNormal γ t) (euclideanCoordinates2.symm (Pi.single 1 1)))))) i
    rw [nativeFourCoordinates_repr]
    simp [sourcePair]

end Poincare4D.ActualOriginalSignedCornerCoordinates
