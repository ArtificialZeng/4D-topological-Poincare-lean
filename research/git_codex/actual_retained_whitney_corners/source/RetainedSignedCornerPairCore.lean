import RetainedSignedCornerPairLiteral
import RetainedCornerPairCore
import NativeMixedFromCoefficientCore

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedWhitneyCorners
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeSpherePositiveFrame (actual_sphere_positive_frame_exists)

/-- The original sign, evaluated in a positive source frame, yields native
transversality at each of the same retained repaired intersections. -/
theorem actual_retained_signed_corner_pair : retainedSignedCornerPairTarget := by
  intro X ι _ _ _ _ oX S S' g R E E' i j σi σj hS hg hTransport hSignI hSignJ hnzi hnzj hCircle
  have hMix (k : ι) (σ : ℤ)
      (hSign : ∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E k).val.1 u w →
        orientedSpherePlaneCoefficient oX S g (E k).val.1 (E k).val.2
          (E k).property u w = σ) (hnz : σ ≠ 0) :
      NativeMixedSurjectiveOn g S' ({((E' k).val.2.val, (E' k).val.1)} : Set MixedSpace) := by
    obtain ⟨u, w, hPositive⟩ := actual_sphere_positive_frame_exists (E k).val.1
    refine actual_native_mixed_from_coefficient X oX S' g (E' k).val.1 (E' k).val.2
      (E' k).property u w (hS.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) ?_
    rwa [hTransport k u w, hSign u w hPositive]
  exact actual_retained_corners_from_mixed X ι S' g R E' i j hS hg
    (hMix i σi hSignI hnzi) (hMix j σj hSignJ hnzj) hCircle

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.actual_retained_signed_corner_pair
