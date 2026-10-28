import ExactRadiusSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalFixedSphereMixedTriples
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualFiniteTripleExclusion ActualMixedTripleExclusion


/-- Same original mixed-triple producer, with all finite compact-open controls retained. -/
def protectedMixedTripleFiniteOpenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (S C A U : Set ℂ), IsCompact S → IsCompact C → IsCompact A →
    C⊆S → A⊆S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    selfTriples d S=∅ →
    (∀ x∈A, ∀ y∈S, d x=d y → x=y) →
    NativeMixedSurjectiveOn d g (C ×ˢ univ) →
    (∀ q∈mixedTriples d g S, q.1∈U ∧ q.2.1∈U) →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧
      selfTriples β S=∅ ∧
      (∀ x∈A, ∀ y∈S, β x=β y → x=y) ∧
      RelativeReplacement d β U ∧ NativeMixedSurjectiveOn β g (C ×ˢ univ) ∧
      mixedTriples β g S=∅ ∧
      {q : MixedSpace | q.1∈C ∧ β q.1=g q.2}.Finite ∧
      (∀ q∈C ×ˢ (univ : Set (CellBoundary 3)), ∀ h : g q.2=β q.1,
        IsCompl (mfderiv IPlane JFour β q.1).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv SphereModel JFour g q.2)).range)) ∧
      (∀ x∈C, ∀ q : CellBoundary 3, β x=g q → ∀ y∈S, β y=β x → y=x) ∧
      (∀ j, MapsTo β (B j) (O j))

end Poincare4D.ActualOriginalFixedSphereMixedTriples
#print axioms Poincare4D.ActualOriginalFixedSphereMixedTriples.protectedMixedTripleFiniteOpenTarget
