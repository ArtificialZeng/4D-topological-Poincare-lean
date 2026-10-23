import FixedSheetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTargetCurveRankExclusion
open ManifoldRelativeImmersion
open ActualFixedSheetTransverseStep
open DifferentialGeometry.Topology (CellBoundary)

/-- The affine third-coordinate projection of the genuine canonical sphere. -/
def theta (u : CellBoundary 3) : ℝ := ((u.val 2) + 1) / 2

/-- Native tangent rank excludes coincidences with an arbitrary fixed target curve.
The smooth interval cover is constructed, not an additional input. -/
def targetCurveRankExclusionTarget : Prop :=
  ContMDiff SphereModel 𝓘(ℝ, ℝ) ∞ theta ∧
  Set.range theta = Set.Icc (0 : ℝ) 1 ∧
  ∀ (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (γ : ℝ → X),
    ContMDiff IPlane JFour ∞ β → ContMDiff 𝓘(ℝ, ℝ) JFour ∞ γ →
    ∀ C : Set ℂ,
      NativeMixedSurjectiveOn β (γ ∘ theta) (C ×ˢ Set.univ) →
      ∀ z ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, β z ≠ γ t

end Poincare4D.ActualTargetCurveRankExclusion
