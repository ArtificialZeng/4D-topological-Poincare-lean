import FrontierSliceCharts
import DifferentialGeometry.Topology.Handle.Manifold
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! The global smooth manifold with its genuine boundary on the LITERAL
relative frontier, with the existing subtype topology. The construction uses
actual slice charts, never an atlas or regular-neighborhood certificate input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Function Topology ProperCobordism DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Topology.Handle
open scoped Manifold ContDiff
universe u
variable {P : Type u} [TopologicalSpace P]

/-- The literal frontier in W, with its original subtype topology. -/
abbrev CappedFrontier (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ) :=
  ↥(frontier {w : CappedCylinder (U : Set P) | r ≤ f (ambientInclusion U w)})

/-- The actual inclusion of the literal frontier in the boundaryless ambient. -/
def frontierInclusion (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ) :
    CappedFrontier U f r → P × ℝ := fun x => ambientInclusion U x.val

variable [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ)
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ f) (r : ℝ)
    (ha : ∀ z, f z = r → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) f z ≠ 0)
    (h0 : ∀ x, f (x,0) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,0)) x ≠ 0)
    (h1 : ∀ x, f (x,1) = r → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f (y,1)) x ≠ 0)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
include hf ha h0 h1 in
private theorem frontier_image_eq :
    ambientInclusion U '' frontier {w | r ≤ f (ambientInclusion U w)} =
      {z | FrontierImage U f r z} := by
  rw [(capped_regular_frontier_formulas U f hf.continuous r ha h0 h1).2.2]
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,rfl⟩,hw⟩
  · rintro ⟨⟨w,rfl⟩,hw⟩
    exact ⟨w,hw,rfl⟩

/-- Homeomorphism onto the exact ambient frontier image; topology is unchanged. -/
def frontierImageHomeomorph : CappedFrontier U f r ≃ₜ {z | FrontierImage U f r z} :=
  ((ambientInclusion_embedding U).homeomorphImage _).trans
    (Homeomorph.setCongr (frontier_image_eq U f hf r ha h0 h1))

@[reducible] private def imageCharts : ChartedSpace (EuclideanHalfSpace 4) {z | FrontierImage U f r z} :=
  sliceChartedSpace (FrontierImage U f r) (fun z => z.2=0 ∨ z.2=1)
    (exists_frontier_slice_chart U f hf r ha h0 h1)

private theorem image_isManifold :
    letI := imageCharts U f hf r ha h0 h1
    IsManifold (𝓡∂ 4) ∞ {z | FrontierImage U f r z} :=
  slice_isManifold (FrontierImage U f r) (fun z => z.2=0 ∨ z.2=1)
    (exists_frontier_slice_chart U f hf r ha h0 h1)

/-- Construct the global atlas on the literal frontier. -/
@[reducible] def cappedFrontierChartedSpace : ChartedSpace (EuclideanHalfSpace 4) (CappedFrontier U f r) :=
  let _ := imageCharts U f hf r ha h0 h1
  chartedSpaceOfHomeomorph (frontierImageHomeomorph U f hf r ha h0 h1)

/-- Smoothness of the constructed genuine four-manifold with boundary. -/
theorem cappedFrontier_isManifold :
    letI := cappedFrontierChartedSpace U f hf r ha h0 h1
    IsManifold (𝓡∂ 4) ∞ (CappedFrontier U f r) := by
  let _ := imageCharts U f hf r ha h0 h1
  let _ := image_isManifold U f hf r ha h0 h1
  exact isManifoldOfHomeomorph (𝓡∂ 4) (frontierImageHomeomorph U f hf r ha h0 h1)

@[reducible] private def frontierImageDiffeomorph :
    letI := imageCharts U f hf r ha h0 h1
    letI := cappedFrontierChartedSpace U f hf r ha h0 h1
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (CappedFrontier U f r) {z | FrontierImage U f r z} ∞ := by
  let _ := imageCharts U f hf r ha h0 h1
  let _ := image_isManifold U f hf r ha h0 h1
  let _ := cappedFrontierChartedSpace U f hf r ha h0 h1
  exact { toEquiv := (frontierImageHomeomorph U f hf r ha h0 h1).toEquiv
          contMDiff_toFun := contMDiff_homeomorph_of_chartedSpaceOfHomeomorph _ (𝓡∂ 4) ∞
          contMDiff_invFun := contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph _ (𝓡∂ 4) ∞ }

/-- Native boundary is EXACTLY the height-zero or height-one slice. -/
theorem cappedFrontier_isBoundaryPoint_iff (x : CappedFrontier U f r) :
    letI := cappedFrontierChartedSpace U f hf r ha h0 h1
    (𝓡∂ 4).IsBoundaryPoint x ↔
      (frontierInclusion U f r x).2 = 0 ∨ (frontierInclusion U f r x).2 = 1 := by
  let _ := imageCharts U f hf r ha h0 h1
  let _ := image_isManifold U f hf r ha h0 h1
  let _ := cappedFrontierChartedSpace U f hf r ha h0 h1
  let _ := cappedFrontier_isManifold U f hf r ha h0 h1
  let D := frontierImageDiffeomorph U f hf r ha h0 h1
  have hb : (𝓡∂ 4).IsBoundaryPoint x ↔ (𝓡∂ 4).IsBoundaryPoint (D x) := by
    have he := D.preimage_boundary (by simp)
    exact (Set.ext_iff.mp he x).symm
  have hs := slice_isBoundaryPoint_iff
    (exists_frontier_slice_chart U f hf r ha h0 h1) (x := D x)
  exact hb.trans hs

/-- Smooth actual ambient inclusion. -/
theorem cappedFrontier_contMDiff_inclusion :
    letI := cappedFrontierChartedSpace U f hf r ha h0 h1
    ContMDiff (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) ∞ (frontierInclusion U f r) := by
  let _ := imageCharts U f hf r ha h0 h1
  let _ := image_isManifold U f hf r ha h0 h1
  let _ := cappedFrontierChartedSpace U f hf r ha h0 h1
  have hval : ContMDiff (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) ∞
      (Subtype.val : {z | FrontierImage U f r z} → P × ℝ) :=
    slice_contMDiff_val (FrontierImage U f r) (fun z => z.2=0 ∨ z.2=1)
      (exists_frontier_slice_chart U f hf r ha h0 h1)
  exact hval.comp (frontierImageDiffeomorph U f hf r ha h0 h1).contMDiff

/-- The ambient inclusion is an immersion, including at the actual boundary. -/
theorem cappedFrontier_mfderiv_injective (x : CappedFrontier U f r) :
    letI := cappedFrontierChartedSpace U f hf r ha h0 h1
    Injective (mfderiv (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
      (frontierInclusion U f r) x) := by
  let _ := imageCharts U f hf r ha h0 h1
  let _ := image_isManifold U f hf r ha h0 h1
  let _ := cappedFrontierChartedSpace U f hf r ha h0 h1
  let _ := cappedFrontier_isManifold U f hf r ha h0 h1
  let D := frontierImageDiffeomorph U f hf r ha h0 h1
  have hval : ContMDiff (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) ∞
      (Subtype.val : {z | FrontierImage U f r z} → P × ℝ) :=
    slice_contMDiff_val (FrontierImage U f r) (fun z => z.2=0 ∨ z.2=1)
      (exists_frontier_slice_chart U f hf r ha h0 h1)
  have hi := slice_mfderiv_val_injective (FrontierImage U f r) (fun z => z.2=0 ∨ z.2=1)
    (exists_frontier_slice_chart U f hf r ha h0 h1) (D x)
  change Injective (mfderiv (𝓡∂ 4) ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ)))
    (Subtype.val ∘ D) x)
  rw [mfderiv_comp x ((hval (D x)).mdifferentiableAt (by simp))
    ((D.contMDiff x).mdifferentiableAt (by simp))]
  exact hi.comp (D.mfderivToContinuousLinearEquiv (by simp) x).injective

omit [ChartedSpace Euclidean4 P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] in
/-- Only compactness of this superlevel, rather than closedness of W in the
ambient, supplies compact frontier and closed/proper actual inclusion. -/
theorem cappedFrontier_compact_closedEmbedding [T2Space P]
    (U : TopologicalSpace.Opens P) (f : P × ℝ → ℝ) (r : ℝ)
    (hD : IsCompact {w | r ≤ f (ambientInclusion U w)}) :
    CompactSpace (CappedFrontier U f r) ∧ IsClosedEmbedding (frontierInclusion U f r) ∧
      IsProperMap (frontierInclusion U f r) := by
  have hc : IsCompact (frontier {w | r ≤ f (ambientInclusion U w)}) :=
    hD.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans (by rw [hD.isClosed.closure_eq]))
  let _ : CompactSpace (CappedFrontier U f r) := isCompact_iff_compactSpace.mp hc
  have he : IsEmbedding (frontierInclusion U f r) :=
    (ambientInclusion_embedding U).comp IsEmbedding.subtypeVal
  have hce := he.continuous.isClosedEmbedding he.injective
  exact ⟨inferInstance,hce,hce.isProperMap⟩

end Poincare4D.RegularProperEnds
