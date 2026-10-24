import CollaredFiniteOpenCore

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

/-- Whole closed-disk finiteness against the actual compact opposing map,
with the same prepared disk, an explicitly smaller preserved collar, and
all arbitrary finite compact-open controls retained simultaneously. -/
theorem collaredFiniteHitsFiniteOpenControls_raw :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Y : Type) [TopologicalSpace Y] [CompactSpace Y] (F : Y → X), Continuous F →
    ∀ (κ : Type) [Fintype κ] (e : κ → ℂ → X) (K : κ → Set ℂ),
    (∀ i, ContMDiff IPlane JFour ∞ (e i)) → (∀ i, IsCompact (K i)) →
    range F ⊆ ⋃ i, e i '' K i →
    ∀ (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    (∀ z∈closedBall (0 : ℂ) 1, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d (closedBall (0 : ℂ) 1) →
    selfTriples d (closedBall (0 : ℂ) 1)=∅ →
    ∀ (ε : ℝ), 0<ε → (∀ z : ℂ, |‖z‖-1|<ε → ∀ y, d z≠F y) →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) →
    (∀ j, MapsTo d (B j) (O j)) →
    ∃ a : ℝ, 0<a ∧ a<ε ∧ a<1 ∧
      ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
        (∀ z∈closedBall (0 : ℂ) 1, Injective (mfderiv IPlane JFour β z)) ∧
        (∀ z∈closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (β z)) ∧
        NativeSelfTransverse β (closedBall (0 : ℂ) 1) ∧
        selfTriples β (closedBall (0 : ℂ) 1)=∅ ∧
        RelativeReplacement d β (ball (0 : ℂ) (1-a/2)) ∧
        (∀ z : ℂ, |‖z‖-1|<a/2 → β z=d z) ∧
        (∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y, β z≠F y) ∧
        {z : ℂ | z∈closedBall (0 : ℂ) 1 ∧ β z∈range F}.Finite ∧
        (∀ j, MapsTo β (B j) (O j)) := collaredFiniteHitsFiniteOpenControlsTarget_holds

end Poincare4D.ActualCrossFiniteOpenControls
#print axioms Poincare4D.ActualCrossFiniteOpenControls.collaredFiniteHitsFiniteOpenControls_raw
