import H2KStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed} {i : ℕ}
    (M : RawMotion O i)

theorem finish_continuous : Continuous M.finish :=
  M.move.continuous.comp (continuous_const.prodMk continuous_id)

private theorem finish_injective : Injective M.finish := M.injective 1

private theorem finish_mem_image {S : Set (W U)} {x : W U} :
    M.finish x ∈ M.finish '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact finish_injective M h ▸ hy
  · exact mem_image_of_mem _

private def faceImageHomeo {S : Set (W U)} (hc : IsCompact S) :
    S ≃ₜ (M.finish '' S : Set (W U)) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let F : S → W U := M.finish ∘ Subtype.val
  have hF : Continuous F := (finish_continuous M).comp continuous_subtype_val
  have hi : Injective F := (finish_injective M).comp Subtype.val_injective
  have hs : range F = M.finish '' S := by dsimp [F]; rw [range_comp,Subtype.range_coe]
  exact (hF.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)

@[simp] private theorem faceImageHomeo_val {S : Set (W U)} (hc : IsCompact S) (x : S) :
    (faceImageHomeo M hc x).val = M.finish x.val := by
  rfl

private theorem edge_compact (A : RelTriad U) : IsCompact A.edge := by
  rw [A.edge_eq]
  exact A.side_compact.inter_right A.lower_compact.isClosed

/-- The final face sets are the images of the fresh classified cap and cut
subsets under the one common raw motion. The band parameter is retained. -/
def markImage (A : RelTriad U) : RelTriad U where
  carrier := M.finish '' A.carrier
  lower := M.finish '' A.lower
  upper := M.finish '' A.upper
  side := M.finish '' A.side
  edge := M.finish '' A.edge
  boundary := M.finish '' A.boundary
  compact := A.compact.image (finish_continuous M)
  lower_compact := A.lower_compact.image (finish_continuous M)
  upper_compact := A.upper_compact.image (finish_continuous M)
  side_compact := A.side_compact.image (finish_continuous M)
  lower_in := image_mono A.lower_in
  upper_in := image_mono A.upper_in
  side_in := image_mono A.side_in
  boundary_eq := by rw [A.boundary_eq,image_union,image_union]
  edge_eq := by rw [A.edge_eq,image_inter (finish_injective M)]
  side_chart := (faceImageHomeo M A.side_compact).symm.trans (A.side_chart.trans
    ((faceImageHomeo M (edge_compact A)).prodCongr (Homeomorph.refl unitInterval)))
  side_lower := by
    intro x
    obtain ⟨y,rfl⟩ := (faceImageHomeo M A.side_compact).surjective x
    rw [faceImageHomeo_val,finish_mem_image M]
    simpa using A.side_lower y
  side_upper := by
    intro x
    obtain ⟨y,rfl⟩ := (faceImageHomeo M A.side_compact).surjective x
    rw [faceImageHomeo_val,finish_mem_image M]
    simpa using A.side_upper y

theorem markImage_side_read (A : RelTriad U) (x : A.side) :
    ∃ h : M.finish x.val ∈ (markImage M A).side,
      (((markImage M A).side_chart ⟨M.finish x.val,h⟩).2:ℝ) = ((A.side_chart x).2:ℝ) := by
  refine ⟨mem_image_of_mem _ x.property,?_⟩
  have hx : (⟨M.finish x.val,mem_image_of_mem _ x.property⟩ : (M.finish '' A.side : Set (W U)))
      = faceImageHomeo M A.side_compact x := Subtype.ext (faceImageHomeo_val M _ x).symm
  change ((A.side_chart ((faceImageHomeo M A.side_compact).symm
    ⟨M.finish x.val,mem_image_of_mem _ x.property⟩)).2:ℝ) = ((A.side_chart x).2:ℝ)
  rw [hx,(faceImageHomeo M A.side_compact).symm_apply_apply]

end Poincare4D.H2K
