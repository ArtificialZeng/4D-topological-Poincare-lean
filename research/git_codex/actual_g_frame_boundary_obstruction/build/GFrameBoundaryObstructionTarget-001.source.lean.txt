import NativeFreeBoundaryJetTarget
import SourceDiskCoordinates
import BoundaryExtensionConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGFrameBoundaryObstruction
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming
open ActualOriginalSameCapBoundaryFrame

/-- The independently prescribed section is read in the ACTUAL global G-frame.
No successful coordinates, determinant sign, nullity, zero, or extension input. -/
def actualGFrameBoundaryObstructionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H = G.H)
    (E : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)))
    (_hactual : ∀ u : Circle, (E u).toContinuousLinearMap =
      mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0))
    (horizontal : ∀ (u : Circle) (z : ℂ),
      E u (z,0) = mfderiv IPlane JFour cap (u:ℂ) z)
    (sigma : ActualBoundarySection cap disk (Homeomorph.refl _))
    (loop : C(Circle,Punctured))
    (_reading : ∀ u : Circle, (loop u).val =
      trueNormalQuotientEquiv (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from E u)
        (horizontal u) (sigma.value u)),
      HasNonzeroExtension sigma ↔ loop.Nullhomotopic

end Poincare4D.ActualGFrameBoundaryObstruction
#print axioms Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget
