import MixedCellInteriorCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S C : Set ℂ} {x y : ℂ} {q : X}

lemma mixed_open_left_source (P : IsolatedMixedPlumbing f g S C x y q) :
    S∩f ⁻¹' interior (mixedCell P)=ball x P.plumbing.radius := by
  ext z
  constructor
  · rintro ⟨hzS,hzI⟩
    have hcoord := (mixed_interior_chart_maps P hzI).1
    rw [P.left_entire_axis z hzS (mixedCell_subset_neighborhood P (interior_subset hzI))] at hcoord
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hcoord
  · intro hz
    have hclosed : z∈S∩f ⁻¹' mixedCell P := by
      rw [closedMixed_left_source_preimage P]
      exact ball_subset_closedBall hz
    refine ⟨hclosed.1,(mixed_interior_isImage P (mixedCell_chart_source P hclosed.2)).mp ?_⟩
    change P.plumbing.normalForm.chart (f z)∈openPolydisk P.plumbing.radius
    rw [P.left_entire_axis z hclosed.1 (mixedCell_subset_neighborhood P hclosed.2)]
    exact ⟨by simpa only [mem_ball,dist_eq_norm,sub_zero] using hz,
      mem_ball_self P.plumbing.radius_pos⟩

lemma mixed_open_right_source (P : IsolatedMixedPlumbing f g S C x y q) :
    C∩g ⁻¹' interior (mixedCell P)=ball y P.plumbing.radius := by
  ext z
  constructor
  · rintro ⟨hzC,hzI⟩
    have hcoord := (mixed_interior_chart_maps P hzI).2
    rw [P.right_entire_axis z hzC (mixedCell_subset_neighborhood P (interior_subset hzI))] at hcoord
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hcoord
  · intro hz
    have hclosed : z∈C∩g ⁻¹' mixedCell P := by
      rw [closedMixed_right_source_preimage P]
      exact ball_subset_closedBall hz
    refine ⟨hclosed.1,(mixed_interior_isImage P (mixedCell_chart_source P hclosed.2)).mp ?_⟩
    change P.plumbing.normalForm.chart (g z)∈openPolydisk P.plumbing.radius
    rw [P.right_entire_axis z hclosed.1 (mixedCell_subset_neighborhood P hclosed.2)]
    exact ⟨mem_ball_self P.plumbing.radius_pos,
      by simpa only [mem_ball,dist_eq_norm,sub_zero] using hz⟩

/-- Actual two-source decomposition, never f=g on the WHOLE source in a
mixed unique-preimage hypothesis. -/
lemma self_open_whole_source (P : IsolatedSelfPlumbing f S x y q) :
    S∩f ⁻¹' interior (selfCell P)=
      ball x P.localData.plumbing.radius∪ball y P.localData.plumbing.radius := by
  ext z
  constructor
  · rintro ⟨hzS,hzI⟩
    have hN := mixedCell_subset_neighborhood P.localData (interior_subset hzI)
    rcases P.whole_source_decomposition z hzS hN with hLeft|hRight
    · apply Or.inl
      rw [←mixed_open_left_source P.localData]
      exact ⟨hLeft,hzI⟩
    · apply Or.inr
      rw [←mixed_open_right_source P.localData]
      exact ⟨hRight,hzI⟩
  · rintro (hLeft|hRight)
    · rw [←mixed_open_left_source P.localData] at hLeft
      exact ⟨P.left_subset hLeft.1,hLeft.2⟩
    · rw [←mixed_open_right_source P.localData] at hRight
      exact ⟨P.right_subset hRight.1,hRight.2⟩

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.self_open_whole_source
