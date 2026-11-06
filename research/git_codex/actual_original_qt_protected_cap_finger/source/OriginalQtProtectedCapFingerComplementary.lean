import OriginalQtProtectedCapFingerTarget
import NativePairDerivativeAlgebra

noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalQtProtectedCapFinger
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)

/-- A fixed germ at the selected lens source preserves the two native tangent ranges. -/
theorem complementary_of_cap_hit_germ
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {β β₁ g : ℂ → X} {p y : ℂ}
    (hGerm : β₁ =ᶠ[𝓝 p] β)
    (hOld : ∀ h : g y = β p, IsCompl (mfderiv IPlane JFour β p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) :
    ∀ h : g y = β₁ p, IsCompl (mfderiv IPlane JFour β₁ p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) := by
  intro hNew
  let hOldPoint : g y = β p := hNew.trans hGerm.eq_of_nhds
  have hOldCompl := hOld hOldPoint
  have hDerivative :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour β₁ p) =
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour β p) :=
    (hGerm.mfderiv_eq (I := IPlane) (I' := JFour)).trans (by rfl)
  have hTransport {z : X} (h : g y = z) :
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).toLinearMap :
        ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (mfderiv IPlane JFour g y).toLinearMap := by
    apply LinearMap.ext
    intro u
    exact ActualLocalPairTransversality.tangentTransport_apply_native h (mfderiv IPlane JFour g y u)
  change IsCompl (mfderiv IPlane JFour β₁ p).toLinearMap.range
    (((tangentTransport hNew).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g y)).toLinearMap.range)
  change IsCompl (mfderiv IPlane JFour β p).toLinearMap.range
    (((tangentTransport hOldPoint).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g y)).toLinearMap.range) at hOldCompl
  rw [hTransport hNew, congrArg ContinuousLinearMap.toLinearMap hDerivative]
  rw [hTransport hOldPoint] at hOldCompl
  exact hOldCompl

end Poincare4D.ActualOriginalQtProtectedCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedCapFinger.complementary_of_cap_hit_germ
