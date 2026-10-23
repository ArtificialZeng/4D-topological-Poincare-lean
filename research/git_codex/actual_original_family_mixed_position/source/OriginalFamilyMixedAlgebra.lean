import OriginalFamilyMixedTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.ActualOriginalFamilyMixedPosition
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualNativeDualClearingNext

open ActualOriginalFamilyCrossPreparation ActualFixedSheetTransverseStep
open ActualFixedSheetFiniteCover ManifoldArcRealization.FiniteFamilyDiskClearing

/-- Finite native sphere coincidences cover EVERY actual original-lens pair;
only the first coordinate is captured in the compact working residual. -/
theorem finite_lens_pairs_of_capture
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d e : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (he : ContMDiff IPlane JFour ∞ e)
    (C : Set ℂ) (hC : IsCompact C)
    (hm : NativeMixedSurjectiveOn d (e ∘ lensSphereParameter) (C ×ˢ univ))
    (hcap : ∀ z∈planeCoordinates⁻¹'lens, d z∈e '' (planeCoordinates⁻¹'lens) → z∈C) :
    {p : ℂ × ℂ | p.1∈planeCoordinates⁻¹'lens ∧ p.2∈planeCoordinates⁻¹'lens ∧
      d p.1=e p.2}.Finite := by
  have hf := finite_original_mixed_coincidences d (e ∘ lensSphereParameter)
    hd (he.comp smooth_lensSphereParameter) C hC hm
  apply (hf.image (fun p : MixedSpace => (p.1,lensSphereParameter p.2))).subset
  rintro ⟨z,w⟩ ⟨hz,hw,heq⟩
  obtain ⟨u,hu⟩ := (range_lensSphereParameter.symm ▸ hw : w∈range lensSphereParameter)
  refine ⟨(z,u), ⟨hcap z hz ⟨w,hw,heq.symm⟩,?_⟩,?_⟩
  · simpa only [Function.comp_apply,hu] using heq
  · simp only [hu]

/-- Literal round-source consumer of the WHOLE-lens family conclusion.
No smoothness, new round map, or smaller source disk is substituted here. -/
theorem round_no_triples_of_whole_lens
    {X Z ι : Type} [Fintype ι]
    (f : Z → X) (s : CellBoundary 3 → X) (β : ι → ℂ → X)
    (hfrange : range f ⊆ range s)
    (hno : ∀ i z, z∈planeCoordinates⁻¹'lens → β i z∈range s → ∀ j, j≠i →
      β i z∉β j '' (planeCoordinates⁻¹'lens))
    (τ : ι → ℂ → ℂ)
    (hτ : ∀ i, MapsTo (τ i) (closedBall (0:ℂ) 1) (planeCoordinates⁻¹'lens)) :
    ∀ i p, p∈interiorHits f (β i ∘ τ i) →
      (β i ∘ τ i) p∉otherDisks (fun j => β j ∘ τ j) i := by
  intro i p hp hother
  obtain ⟨j,hj⟩ := mem_iUnion.mp hother
  obtain ⟨hji,y,hy,heq⟩ := mem_iUnion.mp hj
  exact hno i (τ i p) (hτ i (mem_closedBall_zero_iff.mpr hp.1.le))
    (hfrange hp.2) j hji ⟨τ j y,hτ j hy,heq⟩

/-- Exact assembly into the genuine FamilyPosition record. The other Position
fields remain explicit; this consumer supplies its no_triples field. -/
theorem familyPosition_of_whole_lens
    {X H Z ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [TopologicalSpace H] [TopologicalSpace Z] [ChartedSpace H Z] [Fintype ι]
    (Isrc : ModelWithCorners ℝ ℂ H) (f : C(Z,X)) (s : CellBoundary 3 → X)
    (β : ι → ℂ → X) (hfrange : range f ⊆ range s)
    (hno : ∀ i z, z∈planeCoordinates⁻¹'lens → β i z∈range s → ∀ j, j≠i →
      β i z∉β j '' (planeCoordinates⁻¹'lens))
    (τ : ι → ℂ → ℂ)
    (hτ : ∀ i, MapsTo (τ i) (closedBall (0:ℂ) 1) (planeCoordinates⁻¹'lens))
    (E : ι → Set ℂ) (q : ι → ℂ)
    (hpos : ∀ i, Position (I:=Isrc) (J:=JFour) f (β i ∘ τ i) (E i) (q i)) :
    FamilyPosition (I:=Isrc) (J:=JFour) f (fun i => β i ∘ τ i) E q :=
  ⟨hpos,round_no_triples_of_whole_lens f s β hfrange hno τ hτ⟩

end Poincare4D.ActualOriginalFamilyMixedPosition
