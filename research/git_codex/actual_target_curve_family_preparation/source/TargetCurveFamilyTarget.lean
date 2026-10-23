import FiniteProtectedSheetsTarget
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTargetCurveFamilyPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Avoid genuine fixed TARGET curves on the same compact source set, by an
actual replacement; only OLD coincidences are required movable. -/
def targetCurveFamilyPreparationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (γ : κ → ℝ → X) (d : ℂ → X),
    (∀ i, ContMDiff (𝓘(ℝ,ℝ)) JFour ∞ (γ i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S → IsOpen U →
    IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i z, z∈C → ∀ t∈Icc (0:ℝ) 1, d z=γ i t → z∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i z, z∈C → ∀ t∈Icc (0:ℝ) 1, β z≠γ i t

/-- Whole original compact source, with actual fixed-region separation as the
geometric input. The conclusion is avoidance on ALL S, not only a smaller residual. -/
def wholeSourceTargetCurvePreparationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (γ : κ → ℝ → X) (d : ℂ → X),
    (∀ i, ContMDiff (𝓘(ℝ,ℝ)) JFour ∞ (γ i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S U A : Set ℂ), IsCompact S → IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i z, z∈S → z∉U → ∀ t∈Icc (0:ℝ) 1, d z≠γ i t) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i z, z∈S → ∀ t∈Icc (0:ℝ) 1, β z≠γ i t

end Poincare4D.ActualTargetCurveFamilyPreparation
