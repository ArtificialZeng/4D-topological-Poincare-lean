import CompactCrossDiskTarget
import MixedMasterStabilityConsumer
import RelativeReplacementComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossPreparationOpenControl
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Arbitrary compact B stays in its prescribed open O, with no B subset S or U.
One actual new fixed-sheet preparation preserves every already attained
fixed-sheet transversality condition on the same compact source residual. -/
def fixedSheetRetainingOpenControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (old : κ → CellBoundary 3 → X)
    (t : Finset κ) (d : ℂ → X) (g : CellBoundary 3 → X),
    (∀ i, ContMDiff SphereModel JFour ∞ (old i)) →
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C U A B : Set ℂ) (O : Set X), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i∈t, NativeMixedSurjectiveOn d (old i) (C ×ˢ univ)) →
    IsCompact B → IsOpen O → MapsTo d B O →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧
      (∀ i∈t, NativeMixedSurjectiveOn β (old i) (C ×ˢ univ)) ∧ MapsTo β B O

/-- A single replacement works against every member of an arbitrary finite
fixed family. No existing mixed transversality or finite hit lists are inputs. -/
def finiteFixedSheetsOpenControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (g : κ → CellBoundary 3 → X)
    (d : ℂ → X), (∀ i, ContMDiff SphereModel JFour ∞ (g i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A B : Set ℂ) (O : Set X), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    IsCompact B → IsOpen O → MapsTo d B O →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      (∀ i, NativeMixedSurjectiveOn β (g i) (C ×ˢ univ)) ∧ MapsTo β B O

/-- Actual finite compact plane-image family, not an auxiliary geometric dual.
This supplies the finite cross-disk hit conditions needed by clearing. -/
def compactCrossDiskOpenControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (e : κ → ℂ → X) (K : κ → Set ℂ)
    (d : ℂ → X), (∀ i, ContMDiff IPlane JFour ∞ (e i)) →
    (∀ i, IsCompact (K i)) → ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A B : Set ℂ) (O : Set X), IsCompact S → IsCompact C → C⊆S → C⊆U →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    IsCompact B → IsOpen O → MapsTo d B O →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      (∀ i, {z : ℂ | z∈C ∧ β z∈e i '' K i}.Finite) ∧ MapsTo β B O

end Poincare4D.ActualCrossPreparationOpenControl
#print axioms Poincare4D.ActualCrossPreparationOpenControl.fixedSheetRetainingOpenControlTarget
#print axioms Poincare4D.ActualCrossPreparationOpenControl.finiteFixedSheetsOpenControlTarget
#print axioms Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget
