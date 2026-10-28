import InteriorSelfPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f : ℂ → X} {S L R : Set ℂ} {x y : ℂ} {q : X}

/-- Recover the WHOLE original immersed source from the two genuine branches.
The two footprints and two axes are unions; they are not two unique-preimage
descriptions of the full source. -/
theorem self_whole_source_laws (hL : L⊆S) (hR : R⊆S) (hD : Disjoint L R)
    (P : IsolatedMixedPlumbing f f L R x y q) (hRec : ClosedMixedPairRecognition P)
    (hDec : ∀ z∈S, f z∈P.neighborhood → z∈L∪R) :
    Disjoint (closedBall x P.plumbing.radius) (closedBall y P.plumbing.radius) ∧
      S∩f ⁻¹' mixedCell P=closedBall x P.plumbing.radius∪closedBall y P.plumbing.radius ∧
      P.plumbing.normalForm.chart '' (f '' S∩mixedCell P)=
        leftCore P.plumbing.radius∪rightCore P.plumbing.radius := by
  have hFootL : closedBall x P.plumbing.radius⊆L := by
    intro z hz
    rw [←hRec.left_source_preimage] at hz
    exact hz.1
  have hFootR : closedBall y P.plumbing.radius⊆R := by
    intro z hz
    rw [←hRec.right_source_preimage] at hz
    exact hz.1
  have hPre : S∩f ⁻¹' mixedCell P=
      closedBall x P.plumbing.radius∪closedBall y P.plumbing.radius := by
    ext z
    constructor
    · rintro ⟨hz,hCell⟩
      rcases hDec z hz (mixedCell_subset_neighborhood P hCell) with hzL|hzR
      · exact Or.inl (hRec.left_source_preimage ▸ (show z∈L∩f ⁻¹' mixedCell P from ⟨hzL,hCell⟩))
      · exact Or.inr (hRec.right_source_preimage ▸ (show z∈R∩f ⁻¹' mixedCell P from ⟨hzR,hCell⟩))
    · intro hz
      rcases hz with hzL|hzR
      · rw [←hRec.left_source_preimage] at hzL
        exact ⟨hL hzL.1,hzL.2⟩
      · rw [←hRec.right_source_preimage] at hzR
        exact ⟨hR hzR.1,hzR.2⟩
  have hImage : f '' S∩mixedCell P=(f '' L∩mixedCell P)∪(f '' R∩mixedCell P) := by
    apply Subset.antisymm
    · rintro z ⟨⟨u,hu,rfl⟩,hCell⟩
      rcases hDec u hu (mixedCell_subset_neighborhood P hCell) with huL|huR
      · exact Or.inl ⟨⟨u,huL,rfl⟩,hCell⟩
      · exact Or.inr ⟨⟨u,huR,rfl⟩,hCell⟩
    · rintro z (⟨⟨u,hu,rfl⟩,hCell⟩|⟨⟨u,hu,rfl⟩,hCell⟩)
      · exact ⟨⟨u,hL hu,rfl⟩,hCell⟩
      · exact ⟨⟨u,hR hu,rfl⟩,hCell⟩
  refine ⟨hD.mono hFootL hFootR,hPre,?_⟩
  rw [hImage,image_union,hRec.left_model_image,hRec.right_model_image]

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.self_whole_source_laws
