import ProtectedPreparationMain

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

/-- The actual compact second disk image is fixed. Only the first original disk
is perturbed inside the given open U, preserving its old generic and boundary
data. No finite mixed coincidence premise or successful replacement is input. -/
def compactCrossDiskPreparationTarget : Prop :=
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
      ∃ ε>0, ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y

end Poincare4D.ActualCompactCrossDiskPreparation
#print axioms Poincare4D.ActualCompactCrossDiskPreparation.compactCrossDiskPreparationTarget
