import HalfDiskInteriorFrontierCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskInteriorFrontier
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualLensEdgeExchange WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualRoundLensImageTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- Transfer actual interior avoidance from the old beta image without
selecting a new sphere map or imposing any global injectivity on the cutoff. -/
theorem disjoint_halfDisk_interior_of_lens {X : Type} (β : ℂ → X) (S : Set X)
    (h : Disjoint S (β '' (planeCoordinates ⁻¹' interior lens))) :
    Disjoint S (globalHalfDiskMap β '' interior upperHalfDisk) := by
  rw [globalHalfDiskMap_image_interior]
  exact h

/-- The already-produced round clearing and this global halfdisk have exactly
the same interior and boundary images, so the SAME g retains full fibers/germs. -/
theorem halfDiskClearingTransportTarget_holds : halfDiskClearingTransportTarget := by
  intro X Z _ _ f g β α hα hclear hagree
  have hint : globalHalfDiskMap β '' interior upperHalfDisk =
      roundDiskMap β α '' ball (0:ℂ) 1 :=
    (globalHalfDiskMap_image_interior β).trans
      (roundInteriorImageTarget_holds X β α hα).symm
  have hboundary : globalHalfDiskMap β '' frontier upperHalfDisk =
      boundaries (fun _ : Unit => roundDiskMap β α) := by
    rw [globalHalfDiskMap_image_frontier,boundaries,iUnion_const,
      roundBoundaryImageTarget_holds X β α hα]
  refine ⟨?_,?_,?_⟩
  · rw [hint]
    exact hclear
  · intro x y hy
    exact hagree.1 x y (hboundary ▸ hy)
  · intro x hx
    exact hagree.2 x (hboundary ▸ hx)

end Poincare4D.ActualHalfDiskInteriorFrontier
