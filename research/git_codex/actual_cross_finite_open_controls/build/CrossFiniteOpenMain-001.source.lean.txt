import CrossFiniteOpenCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossFiniteOpenControls
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Literal full compact plane-family contract, with simultaneous arbitrary
finite compact-open controls for the same replacement map. -/
theorem compactCrossDiskFiniteOpenControls_raw :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (ι : Type) [Fintype ι] (e : κ → ℂ → X) (K : κ → Set ℂ)
    (d : ℂ → X), (∀ i, ContMDiff IPlane JFour ∞ (e i)) →
    (∀ i, IsCompact (K i)) → ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ) (B : ι → Set ℂ) (O : ι → Set X), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      (∀ i, {z : ℂ | z∈C ∧ β z∈e i '' K i}.Finite) ∧ (∀ j, MapsTo β (B j) (O j)) := compactCrossDiskFiniteOpenControlsTarget_holds

end Poincare4D.ActualCrossFiniteOpenControls
#print axioms Poincare4D.ActualCrossFiniteOpenControls.compactCrossDiskFiniteOpenControls_raw
