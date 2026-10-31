import SameGPushNativeJet
import NormalTransition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualNormalTransition

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- Explicit ambient model avoids leaving the native tangent-space normed
module implicit. These are the SAME actual G-jet quotient coordinates. -/
def actualNormalRead (G : CompatiblePlumbingData cap unitDisk P)
    (z : ℂ) (hz : z∈unitDisk) : DiskNormalQuotient cap z ≃ₗ[ℝ] ℂ :=
  trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap z)
    (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from (actualFreeJet G z hz).val)
    (actualFreeJet G z hz).property.2

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.actualNormalRead
