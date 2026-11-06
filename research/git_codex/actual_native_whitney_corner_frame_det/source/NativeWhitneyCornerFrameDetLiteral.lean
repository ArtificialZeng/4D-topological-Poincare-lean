import NativeWhitneyCornerFrameDetTarget

noncomputable section
set_option autoImplicit false
open Function

namespace Poincare4D.ActualNativeWhitneyCornerFrameDet
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open MixedCornerFrame (quarterTurn)

theorem nativeWhitneyCornerQuarterTurnCoordinatesTarget_literal :
    nativeWhitneyCornerQuarterTurnCoordinatesTarget ↔
      ∀ a : E2, sphereComplexCoordinates (quarterTurn a) =
        Complex.I * sphereComplexCoordinates a := Iff.rfl

theorem nativeWhitneyCornerFrameDetTarget_literal :
    nativeWhitneyCornerFrameDetTarget ↔
      ∀ (L : ℂ →L[ℝ] ℂ) (a : E2) (A : ℂ ≃L[ℝ] ℂ),
        Bijective L → a ≠ 0 →
        A 1 = L (sphereComplexCoordinates a) →
        A Complex.I = L (sphereComplexCoordinates (quarterTurn a)) →
        0 < Complex.normSq (sphereComplexCoordinates a) ∧
        LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) =
          Complex.normSq (sphereComplexCoordinates a) * LinearMap.det L.toLinearMap ∧
        SignType.sign (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) =
          SignType.sign (LinearMap.det L.toLinearMap) := Iff.rfl

end Poincare4D.ActualNativeWhitneyCornerFrameDet
#print axioms Poincare4D.ActualNativeWhitneyCornerFrameDet.nativeWhitneyCornerQuarterTurnCoordinatesTarget_literal
#print axioms Poincare4D.ActualNativeWhitneyCornerFrameDet.nativeWhitneyCornerFrameDetTarget_literal
