import NativeStationaryCleanCore

noncomputable section
set_option autoImplicit false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualClearedStationaryOpenGerm
open WhitneyBoundaryRealization ManifoldRelativeImmersion

/-- Transfer the actual open stationary arc equation to the SAME cleared map
using its already-proved source germs. No new neighborhood equality is assumed. -/
def clearedStationaryOpenGermTarget : Prop :=
  ∀ {X H Z : Type} [TopologicalSpace X] [TopologicalSpace H]
    [TopologicalSpace Z] [ChartedSpace H Z]
    {I : ModelWithCorners ℝ ℂ H}
    (f g : C(Z,X)) (a : PartialDiffeomorph I IPlane Z ℂ ∞)
    (δ : ℂ → X) (J : Set ℝ),
    IsOpen J → Icc (-1 : ℝ) 1 ⊆ J →
    (∀ t ∈ J, (t : ℂ) ∈ a.target) →
    (∀ t ∈ J, f (a.symm (t : ℂ)) = δ (UpperArc.circle t)) →
    (∀ t ∈ Icc (-1 : ℝ) 1, g =ᶠ[𝓝 (a.symm (t : ℂ))] f) →
    ∃ J' : Set ℝ, IsOpen J' ∧ Icc (-1 : ℝ) 1 ⊆ J' ∧ J' ⊆ J ∧
      (∀ t ∈ J', (t : ℂ) ∈ a.target) ∧
      (∀ t ∈ J', g (a.symm (t : ℂ)) = δ (UpperArc.circle t))

end Poincare4D.ActualClearedStationaryOpenGerm
