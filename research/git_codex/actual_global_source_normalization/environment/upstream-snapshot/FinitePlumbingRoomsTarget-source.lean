import DoublePointPlumbingConsumer
import IsolatedDoublePointTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFinitePlumbingRooms
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualDoublePointPlumbing OriginalRawGenericWhitneyFilling

/-- The literal translated CLOSED source disk, not an arbitrary chart domain. -/
def sourceClosedBall (x : ℂ) (r : ℝ) : Set ℂ :=
  (fun u : ℂ => x+u) '' closedBall (0 : ℂ) r

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- The literal inverse image of the closed polydisk under P's SAME chosen chart. -/
def closedRoom (P : IsolatedDoublePointPacket d S) (i : P.representatives) (r : ℝ) : Set X :=
  (P.normal_form i).chart.symm '' closedPolydisk r

/-- Output only: one positive radius, the SAME packet charts, genuine compact
pairwise disjoint rooms, and an exact whole-S preimage identity. Empty finite
representative families are allowed. Native quotient bases remain in plumbing. -/
structure FinitePlumbingRooms (P : IsolatedDoublePointPacket d S) where
  radius : ℝ
  radius_pos : 0 < radius
  plumbing : ∀ i : P.representatives,
    LocalPlumbing d d i.val.val.1 i.val.val.2 (d i.val.val.1)
  same_chart : ∀ i, (plumbing i).normalForm = P.normal_form i
  same_radius : ∀ i, (plumbing i).radius = radius
  room_subset_target : ∀ i, closedRoom P i radius ⊆ P.target i
  room_compact : ∀ i, IsCompact (closedRoom P i radius)
  room_center : ∀ i, d i.val.val.1 ∈ closedRoom P i radius
  room_pairwise : Pairwise (fun i j => Disjoint (closedRoom P i radius) (closedRoom P j radius))
  room_chart_exact : ∀ i, (P.normal_form i).chart '' closedRoom P i radius = closedPolydisk radius
  left_source : ∀ i, sourceClosedBall i.val.val.1 radius ⊆ P.source_left i
  right_source : ∀ i, sourceClosedBall i.val.val.2 radius ⊆ P.source_right i
  source_disjoint : ∀ i : P.representatives, Disjoint (sourceClosedBall i.val.val.1 radius)
    (sourceClosedBall i.val.val.2 radius)
  source_pairwise : Pairwise (fun (i j : P.representatives) =>
    Disjoint (sourceClosedBall i.val.val.1 radius ∪ sourceClosedBall i.val.val.2 radius)
      (sourceClosedBall j.val.val.1 radius ∪ sourceClosedBall j.val.val.2 radius))
  preimage_exact : ∀ i, S ∩ d ⁻¹' closedRoom P i radius =
    S ∩ (sourceClosedBall i.val.val.1 radius ∪ sourceClosedBall i.val.val.2 radius)

/-- Exact generic raw packet consumer. Compactness and actual isolation are
supplied ONLY by the existing packet; no successful rooms or shrink input. -/
def finitePlumbingRoomsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (_hS : IsCompact S) (P : IsolatedDoublePointPacket d S),
    Nonempty (FinitePlumbingRooms P)

end Poincare4D.ActualFinitePlumbingRooms
