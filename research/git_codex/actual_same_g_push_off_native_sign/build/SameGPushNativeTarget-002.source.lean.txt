import SameGPushNativeCoordinates
import DifferentialGeometry.Topology.Manifold.Orientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualTriangularPlumbingIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- The actual derivative, transported by the real physical intersection
equality, and then projected into the SAME G-free normal quotient. -/
def leftNativeOperator (G : CompatiblePlumbingData cap unitDisk P)
    (i : P.representatives) (δ : ℂ) (hz : leftBase G i δ∈unitDisk)
    (h : leftPush G i δ (leftOffset G i δ)=cap (leftBase G i δ)) : ℂ →ₗ[ℝ] ℂ :=
  (actualNormalRead G _ hz).toLinearMap.comp
    ((Submodule.mkQ
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv IPlane JFour cap (leftBase G i δ)).range).comp
      ((show EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from
        tangentTransport h).toLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv IPlane JFour (leftPush G i δ) (leftOffset G i δ)).toLinearMap))

def rightNativeOperator (G : CompatiblePlumbingData cap unitDisk P)
    (i : P.representatives) (δ : ℂ) (hz : rightBase G i δ∈unitDisk)
    (h : rightPush G i δ (rightOffset G i δ)=cap (rightBase G i δ)) : ℂ →ₗ[ℝ] ℂ :=
  (actualNormalRead G _ hz).toLinearMap.comp
    ((Submodule.mkQ
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv IPlane JFour cap (rightBase G i δ)).range).comp
      ((show EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from
        tangentTransport h).toLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv IPlane JFour (rightPush G i δ) (rightOffset G i δ)).toLinearMap))

def nativeSign (A : ℂ →ₗ[ℝ] ℂ) : ℤ :=
  ((SignType.sign (LinearMap.det A) : SignType) : ℤ)

structure NativePushOperators (G : CompatiblePlumbingData cap unitDisk P)
    (i : P.representatives) (δ : ℂ) where
  left_mem : leftBase G i δ∈unitDisk
  right_mem : rightBase G i δ∈unitDisk
  left_eq : leftPush G i δ (leftOffset G i δ)=cap (leftBase G i δ)
  right_eq : rightPush G i δ (rightOffset G i δ)=cap (rightBase G i δ)
  left_operator : leftNativeOperator G i δ left_mem left_eq =
    (G.jets.right i).change.B.symm.toLinearMap
  right_operator : rightNativeOperator G i δ right_mem right_eq =
    (G.jets.left i).change.B.symm.toLinearMap

/-- Full shifted native operator. The input hfree is the actual old ledger
identity, not a successful normal operator hypothesis. -/
def sameGPushNativeOperatorTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H=G.H) (i : P.representatives) (δ : ℂ),
    NativePushBounds G i δ → Nonempty (NativePushOperators G i δ)

/-- Native signs are in the actual G quotient coordinates. Ambient oX is
used for consistency of the two source orders; its mere existence is NOT a
claim that this selected free frame is positively oriented. -/
def sameGPushNativeSignTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap unitDisk) (G : CompatiblePlumbingData cap unitDisk P)
    (_hfree : G.jets.free.H=G.H)
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (i : P.representatives) (δ : ℂ), NativePushBounds G i δ →
    ∃ D : NativePushOperators G i δ,
      LinearMap.det (leftNativeOperator G i δ D.left_mem D.left_eq)≠0 ∧
      LinearMap.det (rightNativeOperator G i δ D.right_mem D.right_eq)≠0 ∧
      nativeSign (leftNativeOperator G i δ D.left_mem D.left_eq)=
        (if normalDet (G.jets.left i).change<0 then (-1:ℤ) else 1) ∧
      nativeSign (rightNativeOperator G i δ D.right_mem D.right_eq)=
        (if normalDet (G.jets.left i).change<0 then (-1:ℤ) else 1)

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeOperatorTarget
#print axioms Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget
