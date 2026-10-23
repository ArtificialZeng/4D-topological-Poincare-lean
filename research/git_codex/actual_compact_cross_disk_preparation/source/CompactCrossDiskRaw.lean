import CompactCrossDiskCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactCrossDiskPreparation
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Full expanded frozen raw consumer, without added hypotheses. -/
theorem raw_compactCrossDiskPreparationTarget :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d e : ℂ → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff IPlane JFour ∞ e →
    ∀ (S C U A K : Set ℂ), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S → IsCompact K →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧
      RelativeReplacement d β U ∧
      {z : ℂ | z∈C ∧ β z∈e '' K}.Finite ∧
      ∃ ε>0, ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y := by
  exact compactCrossDiskPreparationTarget_holds

/-- Full expanded frozen raw consumer, without added hypotheses. -/
theorem raw_fixedSheetRetainingTarget :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (old : κ → CellBoundary 3 → X)
    (t : Finset κ) (d : ℂ → X) (g : CellBoundary 3 → X),
    (∀ i, ContMDiff SphereModel JFour ∞ (old i)) →
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i∈t, NativeMixedSurjectiveOn d (old i) (C ×ˢ univ)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧
      ∀ i∈t, NativeMixedSurjectiveOn β (old i) (C ×ˢ univ) := by
  exact fixedSheetRetainingTarget_holds

/-- Full expanded frozen raw consumer, without added hypotheses. -/
theorem raw_finiteFixedSheetsPreparationTarget :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (g : κ → CellBoundary 3 → X)
    (d : ℂ → X), (∀ i, ContMDiff SphereModel JFour ∞ (g i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i, NativeMixedSurjectiveOn β (g i) (C ×ˢ univ) := by
  exact finiteFixedSheetsPreparationTarget_holds

/-- Full expanded frozen raw consumer, without added hypotheses. -/
theorem raw_compactCrossDiskFamilyPreparationTarget :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (e : κ → ℂ → X) (K : κ → Set ℂ)
    (d : ℂ → X), (∀ i, ContMDiff IPlane JFour ∞ (e i)) →
    (∀ i, IsCompact (K i)) → ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i, {z : ℂ | z∈C ∧ β z∈e i '' K i}.Finite := by
  exact compactCrossDiskFamilyPreparationTarget_holds

end Poincare4D.ActualCompactCrossDiskPreparation
