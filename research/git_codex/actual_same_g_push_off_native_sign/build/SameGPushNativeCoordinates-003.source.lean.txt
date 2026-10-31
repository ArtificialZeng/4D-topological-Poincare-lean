import SameGPushNativeQuotient
import TriangularIsotopyTarget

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

def leftPush (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives)
    (δ : ℂ) (u : ℂ) : X := G.H (i.val.val.1+u,δ)
def rightPush (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives)
    (δ : ℂ) (v : ℂ) : X := G.H (i.val.val.2+v,δ)
def leftOffset (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ) : ℂ :=
  -(G.jets.left i).change.A δ
def rightOffset (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ) : ℂ :=
  -(G.jets.right i).change.A δ
def leftBase (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ) : ℂ :=
  i.val.val.2+(G.jets.left i).change.B δ
def rightBase (G : CompatiblePlumbingData cap unitDisk P) (i : P.representatives) (δ : ℂ) : ℂ :=
  i.val.val.1+(G.jets.right i).change.B δ

/-- Primitive actual numeric bounds, supplied by the finite geometry packet.
No intersection, matrix identity, orientation sign, Euler or zero input. -/
structure NativePushBounds (G : CompatiblePlumbingData cap unitDisk P)
    (i : P.representatives) (δ : ℂ) : Prop where
  nonzero : δ≠0
  normal : ‖δ‖<G.rho
  left_source : ‖leftOffset G i δ‖<G.delta
  right_source : ‖rightOffset G i δ‖<G.delta
  left_other : ‖(G.jets.left i).change.B δ‖<G.delta
  right_other : ‖(G.jets.right i).change.B δ‖<G.delta


#check NativePushBounds
end Poincare4D.ActualSameGPushOffNativeSign
