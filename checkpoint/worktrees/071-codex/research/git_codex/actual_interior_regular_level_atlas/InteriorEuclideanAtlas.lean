import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.InteriorEuclideanAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- On a manifold all of whose points are interior, every original extended
chart has an open Euclidean target; the model itself need not be boundaryless. -/
theorem isOpen_extChartAt_target (x : M) : IsOpen (extChartAt I x).target := by
  rw [← interior_eq_iff_isOpen]
  apply Subset.antisymm interior_subset
  intro y hy
  have hsrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    simpa only [← extChartAt_source I] using (extChartAt I x).map_target hy
  have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas H x) hsrc).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (x := (extChartAt I x).symm y))
  change extChartAt I x ((extChartAt I x).symm y) ∈ interior (extChartAt I x).target at h
  rwa [(extChartAt I x).right_inv hy] at h

/-- The original extended chart, now genuinely an open partial homeomorphism. -/
def euclideanChart (x : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target I x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

/-- The actual Euclidean atlas obtained from the original extended charts. -/
@[reducible] def euclideanChartedSpace : ChartedSpace E M where
  atlas := range (euclideanChart I)
  chartAt := euclideanChart I
  mem_chart_source := mem_extChartAt_source
  chart_mem_atlas x := ⟨x,rfl⟩

theorem euclidean_isManifold :
    let := euclideanChartedSpace (M:=M) I
    IsManifold 𝓘(ℝ,E) ∞ M := by
  let := euclideanChartedSpace (M:=M) I
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x,rfl⟩ ⟨y,rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
  change ContDiffOn ℝ ∞ (extChartAt I y ∘ (extChartAt I x).symm)
    ((extChartAt I x).symm ≫ extChartAt I y).source
  exact contDiffOn_ext_coord_change (I := I) (n := ∞) y x

/-- Every smooth map is smooth for the actual Euclidean source atlas. -/
theorem contMDiff_euclidean
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ F G} {f : M → N} (hf : ContMDiff I J ∞ f) :
    letI := euclideanChartedSpace (M:=M) I
    ContMDiff 𝓘(ℝ,E) J ∞ f := by
  let := euclideanChartedSpace (M:=M) I
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(hf x).continuousAt, ?_⟩
  have h := (contMDiffAt_iff.mp (hf x)).2
  have hfull := h.contDiffAt
    (range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (I:=I) (x:=x)))
  simp only [modelWithCornersSelf_coe, range_id]
  change ContDiffWithinAt ℝ ∞
    (extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm) univ (extChartAt I x x)
  exact hfull.contDiffWithinAt

/-- The canonical real-valued derivative is unchanged by the Euclidean atlas. -/
theorem mfderiv_euclidean {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    letI := euclideanChartedSpace (M:=M) I
    @Eq (E →L[ℝ] ℝ)
      (by exact mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x)
      (by exact mfderiv I 𝓘(ℝ,ℝ) f x) := by
  let := euclideanChartedSpace (M:=M) I
  have hnew := contMDiff_euclidean I hf
  have hn := (hnew x).mdifferentiableAt (by simp)
  have ho := (hf x).mdifferentiableAt (by simp)
  have hnh := range_mem_nhds_isInteriorPoint
    (BoundarylessManifold.isInteriorPoint (I:=I) (x:=x))
  unfold mfderiv
  simp only [hn, ho, ite_eq_left]
  apply ContinuousLinearMap.ext
  intro v
  simp only [modelWithCornersSelf_coe, range_id]
  change (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ,ℝ) x f) univ
      (extChartAt I x x)) v =
    (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ,ℝ) x f) (range I)
      (extChartAt I x x)) v
  rw [fderivWithin_univ, fderivWithin_of_mem_nhds hnh]

end Poincare4D.InteriorEuclideanAtlas
