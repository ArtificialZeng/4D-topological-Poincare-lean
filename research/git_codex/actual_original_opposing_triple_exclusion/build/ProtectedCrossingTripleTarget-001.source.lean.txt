import ControlledTripleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Genuine relative self-general position around a unique protected crossing.
Protected injectivity and EVERY-time avoidance are derived from the original
rank, closed obstacle and actual unique-crossing data, not extra inputs. -/
def protectedCrossingTripleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g0 : ℂ → X), ContMDiff IPlane JFour ∞ g0 →
    ∀ (R : ℝ), 0<R → ∀ (p : ℂ) (r0 : ℝ), 0<r0 →
    closedBall p r0 ⊆ ball (0:ℂ) R →
    (∀ z∈closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g0 z)) →
    (∀ z∈closedBall (0:ℂ) R, JFour.IsInteriorPoint (g0 z)) →
    NativeSelfTransverse g0 (closedBall (0:ℂ) R) →
    ∀ E : Set X, IsClosed E →
    (∀ z∈closedBall (0:ℂ) R, g0 z∈E ↔ z=p) →
    ∃ g : ℂ → X, ContMDiff IPlane JFour ∞ g ∧
      (∀ z∈closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g z)) ∧
      (∀ z∈closedBall (0:ℂ) R, JFour.IsInteriorPoint (g z)) ∧
      NativeSelfTransverse g (closedBall (0:ℂ) R) ∧
      selfTriples g (closedBall (0:ℂ) R)=∅ ∧
      (selfPairs g (closedBall (0:ℂ) R)).Finite ∧
      ActualPairInvolution g (closedBall (0:ℂ) R) ∧
      (doublePointImages g (closedBall (0:ℂ) R)).Finite ∧
      ∃ r : ℝ, 0<r ∧ r≤r0 ∧ closedBall p r ⊆ ball (0:ℂ) R ∧
        (g =ᶠ[𝓝 p] g0) ∧
        ∃ C : Set ℂ, IsCompact C ∧ C⊆ball (0:ℂ) (3*R) ∧
          (∀ z, z∉C → g =ᶠ[𝓝 z] g0) ∧
          ∃ H : ContinuousMap (unitInterval × ℂ) X,
            (∀ z, H (0,z)=g0 z ∧ H (1,z)=g z) ∧
            (∀ t z, z∈closedBall p r → H (t,z)=g0 z) ∧
            (∀ t z, z∉ball (0:ℂ) (3*R) → H (t,z)=g0 z) ∧
            ∀ t z, z∈closedBall (0:ℂ) R → (H (t,z)∈E ↔ z=p)

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.protectedCrossingTripleTarget
