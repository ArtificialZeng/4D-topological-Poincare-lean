import ActualSelfPairsTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricImmersionSeparation
open ManifoldRelativeImmersion

/-- Original joint-smoothness/rank/interior data. No family of embeddings or
uniform local injectivity conclusion is included in the premises. -/
def parametricUniformSeparationTarget : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : F→ℂ→X) (S : Set ℂ) (_hS : IsCompact S)
    (_hjoint : ∀ x∈S,ContMDiffAt 𝓘(ℝ, F × ℂ) JFour ∞ (uncurry β) (0,x))
    (_himm : ∀ x∈S,Injective (mfderiv IPlane JFour (β 0) x))
    (_hint : ∀ x∈S,JFour.IsInteriorPoint (β 0 x)),
    ∃ V : Set F, IsOpen V ∧ (0:F)∈V ∧ ∃ ε : ℝ,0<ε ∧
      ∀ v∈V,∀ x∈S,∀ y∈S,dist x y<ε→β v x=β v y→x=y
end Poincare4D.ParametricImmersionSeparation
