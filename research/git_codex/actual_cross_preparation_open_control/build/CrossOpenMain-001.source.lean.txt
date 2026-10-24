import CrossOpenCore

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

/-- Literal full same-map compact plane-family preparation with open control.
No finite hits, new transversality or successful parameter are inputs. -/
theorem compactCrossDiskOpenControl_raw :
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
      (∀ i, {z : ℂ | z∈C ∧ β z∈e i '' K i}.Finite) ∧ MapsTo β B O := compactCrossDiskOpenControlTarget_holds

end Poincare4D.ActualCrossPreparationOpenControl
#print axioms Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget_holds
#print axioms Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControl_raw
