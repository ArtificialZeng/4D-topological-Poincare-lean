import MarkedBoundaryIsolationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryIsolation
open Set Function Metric Topology
open ActualOriginalSameCapBoundaryFrame ActualOriginalBoundarySelfCleaning
open ActualMarkedComparisonPhysicalRoom

/-- Real compact obstacle and boundary disjointness, not an assumed isolating room. -/
theorem boundaryObstacleTarget_holds : boundaryObstacleTarget := by
  intro X _ _ cap g C δ hδ hcap hg hC hclean hcircle
  have hCore : IsCompact (disk \ markedBoundaryAnnulus (δ/2)) :=
    (isCompact_closedBall (0:ℂ) 1).diff isOpen_thickening
  have hCompact : IsCompact (actualBoundaryObstacle cap g C δ) :=
    (hCore.image_of_continuousOn (hcap.mono sdiff_subset)).union (hC.image_of_continuousOn hg)
  refine ⟨hCompact,Set.disjoint_left.mpr ?_⟩
  rintro q ⟨u,hu,rfl⟩ hq
  rcases hq with hcapq | hgq
  · obtain ⟨z,hz,heq⟩ := hcapq
    have huz : u=z := hclean u hu z hz.1 heq.symm
    have huU : u∈markedBoundaryAnnulus (δ/2) := self_subset_thickening (half_pos hδ) _ hu
    exact hz.2 (huz ▸ huU)
  · exact Set.disjoint_left.mp hcircle ⟨u,hu,rfl⟩ hgq

end Poincare4D.ActualOriginalMarkedBoundaryIsolation
#print axioms Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds
