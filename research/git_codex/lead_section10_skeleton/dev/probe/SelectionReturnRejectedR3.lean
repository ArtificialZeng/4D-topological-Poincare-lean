import Section10ActionR3
/-! EXPECTED REJECTION of independent selection/return substitutions; original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
def bypassSelection {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : BlueprintR3 E) (j : ℕ → ℕ) (hj : StrictMono j) : BlueprintR3 E :=
  {B with selectedIndex := j, selected_strict := hj, index_eq := B.index_eq}

def unrelatedReturn {R : OriginalRealization U} {S₀ S₁ : Set (W U)}
    {Q : FiniteBranchingPlumbingTower.LevelTree} {J : ThreadingRequestR3 R S₀ S₁ Q}
    (H : ReturnedChartR3 J) (f : C(ThreadingContract.CompactHandle Q J.radius,S₁))
    (hf : IsClosedEmbedding f) : ReturnedChartR3 J :=
  {H with returned := {H.returned with chart := f, embedding := hf}}
