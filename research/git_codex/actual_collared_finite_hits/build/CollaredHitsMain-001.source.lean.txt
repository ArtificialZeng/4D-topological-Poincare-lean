import CollaredHitsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCollaredFiniteHits
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

/-- Literal original geometric input and whole-disk output contract. -/
theorem collaredFiniteHits_raw :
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
    ∃ a : ℝ, 0<a ∧ a<ε ∧ a<1 ∧
      ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
        (∀ z∈closedBall (0 : ℂ) 1, Injective (mfderiv IPlane JFour β z)) ∧
        (∀ z∈closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (β z)) ∧
        NativeSelfTransverse β (closedBall (0 : ℂ) 1) ∧
        selfTriples β (closedBall (0 : ℂ) 1)=∅ ∧
        RelativeReplacement d β (ball (0 : ℂ) (1-a/2)) ∧
        (∀ z : ℂ, |‖z‖-1|<a/2 → β z=d z) ∧
        (∀ z : ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y, β z≠F y) ∧
        {z : ℂ | z∈closedBall (0 : ℂ) 1 ∧ β z∈range F}.Finite
 := collaredFiniteHitsTarget_holds

end Poincare4D.ActualCollaredFiniteHits
#print axioms Poincare4D.ActualCollaredFiniteHits.collaredFiniteHitsTarget_holds
#print axioms Poincare4D.ActualCollaredFiniteHits.collaredFiniteHits_raw
