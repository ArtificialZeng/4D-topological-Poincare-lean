import CutMixedSourceTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCutMixedSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalCutOpposingSelfPlumbing (mixed_right_injective)

/-- The actual old RIGHT-axis chart excludes the compact old-source remainder;
shrink inside that complement and RETYPE all source fields to the cut source. -/
theorem cutMixedRightTarget_holds : cutMixedRightTarget := by
  intro X _ _ _ _ f g hf hg S K C hK hSub x y q P hgy hyC
  have hyK : y∈K := hSub (interior_subset hyC)
  have hyN : g y∈P.neighborhood := by rw [hgy]; exact P.center_mem
  have hUnique : ∀ z∈K,g z=q → z=y := by
    intro z hz heq
    have hzN : g z∈P.neighborhood := by rw [heq]; exact P.center_mem
    exact mixed_right_injective P ⟨hz,hzN⟩ ⟨hyK,hyN⟩ (heq.trans hgy.symm)
  let B := g '' (K\interior C)
  have hB : IsCompact B := (hK.diff isOpen_interior).image hg.continuous
  have hq : q∈Bᶜ := by
    rintro ⟨z,⟨hzK,hzNot⟩,heq⟩
    exact hzNot ((hUnique z hzK heq).symm ▸ hyC)
  obtain ⟨P',hChart,hRadius,hNeighborhood,hCell⟩ :=
    mixedPlumbingShrinkTarget_holds X f g hf hg S K x y q P Bᶜ
      hB.isClosed.isOpen_compl hq
  have hInside : ∀ z∈K,g z∈P'.neighborhood → z∈interior C := by
    intro z hz hzN
    by_contra hn
    exact (hNeighborhood hzN).2 ⟨z,⟨hz,hn⟩,rfl⟩
  have hFoot : closedBall y P'.plumbing.radius⊆interior C := by
    intro z hz
    have hu : z-y∈closedBall (0:ℂ) P'.plumbing.radius := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
    have heq : y+(z-y)=z := by abel
    have hzK : z∈K := by simpa only [heq] using P'.right_actual_source (z-y) hu
    exact hInside z hzK (right_source_mapsTo P' hz)
  let Pc : IsolatedMixedPlumbing f g S C x y q := {
    plumbing := P'.plumbing
    neighborhood := P'.neighborhood
    neighborhood_open := P'.neighborhood_open
    center_mem := P'.center_mem
    neighborhood_chart := P'.neighborhood_chart
    left_closed_in := P'.left_closed_in
    right_closed_in := P'.right_closed_in
    left_actual_source := P'.left_actual_source
    right_actual_source := by
      intro u hu
      have heq : y+u-y=u := by abel
      have hBall : y+u∈closedBall y P'.plumbing.radius := by
        simpa only [mem_closedBall,dist_eq_norm,heq,sub_zero] using hu
      exact interior_subset (hFoot hBall)
    left_source_isolation := P'.left_source_isolation
    right_source_isolation := fun z hz hzN => P'.right_source_isolation z (hSub hz) hzN
    left_entire_axis := P'.left_entire_axis
    right_entire_axis := fun z hz hzN => P'.right_entire_axis z (hSub hz) hzN }
  exact ⟨Pc,hChart,hRadius,hNeighborhood,hCell,hFoot,
    closedMixedPairRecognitionTarget_holds X f g S C x y q Pc⟩

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.cutMixedRightTarget_holds
