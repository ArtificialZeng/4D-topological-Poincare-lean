import MixedTriplePatch

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open ActualFixedSheetTransverseStep ActualLocalTripleExclusion FiniteNativePatchFamily

/-- Literal expanded consumer of the frozen fixed-sphere two-bump target. -/
theorem actual_fixed_mixed_triple_patch :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (a : PartialDiffeomorph MixedTripleModel 𝓘(ℝ,MixedTripleVector)
      MixedTriple MixedTripleVector ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X),
    ContMDiff IPlane JFour ∞ d → ContMDiff SphereModel JFour ∞ g →
    ∀ (ρ η : ℂ → ℝ), ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ η →
    HasCompactSupport ρ → HasCompactSupport η →
    (∀ z, ρ z∈Icc (0:ℝ) 1 ∧ η z∈Icc (0:ℝ) 1) →
    Disjoint (tsupport ρ) (tsupport η) →
    tsupport ρ⊆d ⁻¹' e.source → tsupport η⊆d ⁻¹' e.source →
    ∀ U : Set ℂ, tsupport ρ⊆U → tsupport η⊆U →
    ∀ W : Set MixedTriple, IsOpen W →
    (∀ q∈W, d q.1∈e.source ∧ d q.2.1∈e.source ∧ g q.2.2∈e.source) →
    (∀ q∈W, ρ q.1=1 ∧ η q.1=0 ∧ ρ q.2.1=0 ∧ η q.2.1=1) →
    ∀ L : Set MixedTriple, IsCompact L → NoMixedTriplesOn d g L →
    ∀ G : Set TripleParameters, IsOpen G → (0:TripleParameters)∈G →
    ∀ ε : ℝ, 0<ε →
    ∃ (p : TripleParameters) (β : ℂ → X), ‖p‖<ε ∧ p∈G ∧
      β=triplePatch e d ρ η p ∧ ContMDiff IPlane JFour ∞ β ∧
      RelativeReplacement d β U ∧ NoMixedTriplesOn β g (L∪(W∩a.source)) :=
  fixedMixedTriplePatchTarget_holds

/-- This is the precise uniqueness clause used by originalInteriorSheetPosition.
It is not inferred from self- or mixed transversality. -/
theorem unique_disk_preimage_at_fixed_sheet
    {X : Type} (d : ℂ → X) (g : CellBoundary 3 → X) (S : Set ℂ)
    (hno : mixedTriples d g S=∅) (x : ℂ) (hx : x∈S)
    (q : CellBoundary 3) (heq : d x=g q) :
    ∀ y∈S, d y=d x → y=x := by
  intro y hy hyx
  by_contra hne
  have hmem : (y,x,q)∈mixedTriples d g S := ⟨hy,hx,hne,hyx,hyx.trans heq⟩
  rw [hno] at hmem
  exact hmem

#print axioms actual_fixed_mixed_triple_patch
#print axioms unique_disk_preimage_at_fixed_sheet
end Poincare4D.ActualMixedTripleExclusion
