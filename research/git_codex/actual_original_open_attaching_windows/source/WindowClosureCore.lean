import WindowCoordinateCore
import WindowParameterCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalAttachingCollar ActualOriginalFiniteCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (B : CollarBundle X) (c : BundleCollar B)

lemma strict_window_range_image : range (strictWindowMap B c)=
    bundleMap B c.room.eps c.room.eta '' strictClosedParameters c.room.eps c.room.eta := by
  change range (bundleMap B c.room.eps c.room.eta ∘ strictToClosed)=_
  rw [range_comp,strictToClosed_range]

lemma actual_window_closure : closure (openAttachingWindow B c)=closedAttachingWindow B c := by
  have he : IsClosedEmbedding (bundleMap B c.room.eps c.room.eta) :=
    c.embedding.continuous.isClosedEmbedding c.embedding.injective
  rw [←actual_strict_window_range,strict_window_range_image,he.closure_image_eq,
    closure_strictClosedParameters c.room.eps_pos c.room.eta_pos,image_univ,actual_closed_window_range]

lemma actual_closed_window_compact : IsCompact (closedAttachingWindow B c) := by
  rw [←actual_closed_window_range]
  exact c.compact

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.actual_window_closure
