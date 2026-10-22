import ParametricUniformSeparation

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricNativeRank
open ManifoldRelativeImmersion
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- True compact C1 stability of native immersion rank for the SAME family.
No successful rank-preserving parameter ball or boundaryless target is assumed. -/
def parametricRankStabilityTarget : Prop :=
  ∀ (β : F→ℂ→X) (S : Set ℂ), IsCompact S →
    (∀ x∈S, ContMDiffAt (𝓘(ℝ,F).prod IPlane) JFour 1 (uncurry β) (0,x)) →
    (∀ x∈S, Injective (mfderiv IPlane JFour (β 0) x)) →
    ∀ᶠ v in 𝓝 (0:F), ∀ x∈S, Injective (mfderiv IPlane JFour (β v) x)

end Poincare4D.ParametricNativeRank
#print Poincare4D.ParametricNativeRank.parametricRankStabilityTarget
