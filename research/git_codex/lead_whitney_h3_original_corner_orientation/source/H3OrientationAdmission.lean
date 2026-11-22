import H3OriginalCornerJets

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalCorner

/-- Both native smoothness tests on a neighborhood of the point in the
given topological chart. These are cross-atlas admission conditions. -/
structure LocalAdmission {H X V : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ E H) (c : OpenPartialHomeomorph X V) (q : X) where
  room : Set X
  open_room : IsOpen room
  mem : q ∈ room
  sub : room ⊆ c.source
  forward : ContMDiffOn I 𝓘(ℝ, V) ∞ c room
  backward : ContMDiffOn 𝓘(ℝ, V) I ∞ c.symm (c '' room)

/-- Only a local open image in the selected R2 ambient chart is needed.
The embedding of the entire level remains the given R2 embedding. -/
structure OpenLevelRoom {S : Type*} [TopologicalSpace S] (M : IntersectionAmbient S) (q : S) where
  room : Set S
  open_room : IsOpen room
  mem : q ∈ room
  open_image : IsOpen (M.into '' room)
  in_chart : MapsTo M.into room (M.charts.chart (M.into q)).source

end Poincare4D.H3.OriginalCorner
