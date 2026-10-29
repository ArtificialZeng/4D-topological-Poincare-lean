import OriginalMarkedBoundaryTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual normalized map G.H, not an unrelated full splitting. -/
def nativeFreeBoundaryJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (_hfree : G.jets.free.H=G.H),
    ∃ E : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)),
      (∀ u : Circle, (E u).toContinuousLinearMap =
        mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0)) ∧
      ∀ (u : Circle) (z : ℂ), E u (z,0)=mfderiv IPlane JFour cap (u:ℂ) z


end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget
