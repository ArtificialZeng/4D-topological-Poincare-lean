import H3SanityR4
import OneChunkTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R4
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
section H6
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintCore E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ)

theorem h6_plus (c : ConnectedComponents (T.K.plus i)) :
    H2R5PortH6.movedAscending I i (.inr (.inl c)) =
      (I.Bmove i).map 1 '' (T.withPostPass X).Xascending i (.inr (.inl c)) := rfl

theorem h6_uses_every_column (Z : H2R5PortH6.ExchangedChunk I i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ H2R5PortH6.movedAscending I i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h

theorem h6_zero_removed (k : Fin (B.raw.Bhandles 0).three) :
    (I.Bmove 0).map 1 '' B.BhandleTrace 0 k ⊆ I.removed 0 := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨k, hx⟩

end H6
end Poincare4D.H3.RevH3R4

namespace Poincare4D.Section10H6.RevH3R4Legacy
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Section10RequestBridge
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}
  (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ)
theorem original_h6_uses_every_column (Z : ExchangedChunk I i) (a : AIndex T i) :
    ∃ k, Z.presentation.keptPoint k ∈ movedAscending I i a := by
  let k := Z.threeIndex.symm ((N.matching i).symm a)
  refine ⟨k, ?_⟩
  have h := (Z.kept k).2
  simpa [k] using h
end Poincare4D.Section10H6.RevH3R4Legacy


#print axioms Poincare4D.H3.RevH3R4.h6_uses_every_column
#print axioms Poincare4D.Section10H6.RevH3R4Legacy.original_h6_uses_every_column
