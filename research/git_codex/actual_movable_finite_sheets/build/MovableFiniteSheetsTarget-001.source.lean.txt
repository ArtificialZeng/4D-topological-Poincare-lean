import CompactCrossDiskTarget
import MixedMasterStabilityConsumer
import RelativeReplacementComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMovableFiniteSheets
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Only actual coincidences with the new fixed sheet must be movable in U.
The same parameter also preserves all previously attained fixed-sheet conditions. -/
def movableFixedSheetRetainingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (old : κ → CellBoundary 3 → X)
    (t : Finset κ) (d : ℂ → X) (g : CellBoundary 3 → X),
    (∀ i, ContMDiff SphereModel JFour ∞ (old i)) →
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ q∈originalMixedCoincidences d g C, q.1∈U) →
    (∀ i∈t, NativeMixedSurjectiveOn d (old i) (C ×ˢ univ)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧
      ∀ i∈t, NativeMixedSurjectiveOn β (old i) (C ×ˢ univ)

/-- Movability is assumed only for ORIGINAL coincidences, not for a successful
future replacement. The whole compact C need not lie in U, and the family may be empty. -/
def movableFiniteFixedSheetsPreparationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (κ : Type) [Fintype κ] (g : κ → CellBoundary 3 → X)
    (d : ℂ → X), (∀ i, ContMDiff SphereModel JFour ∞ (g i)) →
    ContMDiff IPlane JFour ∞ d →
    ∀ (S C U A : Set ℂ), IsCompact S → IsCompact C → C⊆S →
    IsOpen U → IsCompact A → A⊆S →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S → selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    (∀ i q, q∈originalMixedCoincidences d (g i) C → q.1∈U) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧ RelativeReplacement d β U ∧
      ∀ i, NativeMixedSurjectiveOn β (g i) (C ×ˢ univ)

end Poincare4D.ActualMovableFiniteSheets
#print axioms Poincare4D.ActualMovableFiniteSheets.movableFixedSheetRetainingTarget
#print axioms Poincare4D.ActualMovableFiniteSheets.movableFiniteFixedSheetsPreparationTarget
