import OriginalBoundaryCompatibleNeatFamily
import ActualEnlargedTailConnectivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualRelativeHandleFootCorner
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily OriginalCollaredNeatTubeFamily BoundaryCompatibleNeatFamily
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart ActualEnlargedTailConnectivity
  RetainedClosedComponents NeatTubeAmbientChart
variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]
variable {f : M → ℝ} {a : ℝ} {n : ℕ} {D : Set M}
  {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
  {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily f a D p q γ V T}
  {g : X → ℝ} {ι : M → X}
  {C : RetainedTubeFamily B {x : M | ι x ∈ retained {y : X | a ≤ g y}}}
  {F : BoundaryCompatibleFamily C g ι}
variable (x : Σ i : Fin n, Fin (C.pieces i).count)

#check IsClosedEmbedding.toIsEmbedding
#check IsClosedEmbedding.isEmbedding
#check IsEmbedding.injective
#check NeatTubeAmbientChart.tubeDomainInclusion
#check NeatTubeAmbientChart.restrictRadius_map
#check F.charted.family.disjoint
#check F.charted.same_neat
#check F.same_chart
#check F.halfspaces
#check Set.disjoint_left
#check Pairwise
#check Set.mem_iUnion
#check NeatTube.map
#check NeatTube.embedding

example (r : ℝ) (z : ClosedArcTubeDomain r) : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
  have h := z.2.property
  #check h
  #check (z.2).property
  #check Metric.mem_closedBall
  exact (Metric.mem_closedBall.mp z.2.property)
  

example (r : ℝ) (z : ClosedArcTubeDomain r) : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
  have h : (z.2 : Fin 3 → ℝ) ∈ Metric.closedBall (0 : Fin 3 → ℝ) r := z.2.property
  simpa [Metric.mem_closedBall, dist_zero_right] using h

example (r : ℝ) (v : Fin 3 → ℝ) (hv : v ∈ Metric.closedBall (0 : Fin 3 → ℝ) r) :
    ‖v‖ ≤ r := by
  simpa [Metric.mem_closedBall, dist_zero_right] using hv

example (r : ℝ) (z : ClosedArcTubeDomain r) : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
  have h2 := Metric.mem_closedBall.mp z.2.property
  simpa only [dist_zero_right] using h2

example (r : ℝ) (z : ClosedArcTubeDomain r) : ‖(z.2 : Fin 3 → ℝ)‖ ≤ r := by
  rw [← dist_zero_right (z.2 : Fin 3 → ℝ)]
  exact Metric.mem_closedBall.mp z.2.property

end Poincare4D.ActualRelativeHandleFootCorner
