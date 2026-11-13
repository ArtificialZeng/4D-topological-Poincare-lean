import ChunkTrajectoryBridge

/-!
LEAD-CL-H6-CHUNK. Elementary reductions between the frozen targets. Original theorem
INCOMPLETE. Nothing here proves a cancellation product or the existence of a chunk.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10H6
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition ProperCobordism
open Section10RequestBridge

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C} {J : RequestFamily N C X}
  {H : ReturnedFamilyR3 J.toLegacy} {M : PrescribedMotionR3 H}

/-- The seam between consecutive chunks: what chunk `i` receives is what chunk `i+1` loses. -/
theorem added_eq_removed_succ (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) :
    I.added i = I.removed (i+1) := rfl

/-- CONDITIONAL: the general topological cancellation target gives the one-chunk target. -/
theorem oneChunkProduct_of_cancellation (h : cancellationProductTarget)
    (I : WhitneyActionR3 (N.toLegacy X) H M) (i : ℕ) : oneChunkProductTarget I i :=
  fun Xc => h Xc.triad Xc.certificate Xc.presentation

/-- CONDITIONAL: one-chunk products for all chunks give the finite iteration, because
every marked product restricts to the prescribed side coordinates. -/
theorem finiteChunks_of_oneChunk (I : WhitneyActionR3 (N.toLegacy X) H M)
    (h : ∀ i, oneChunkProductTarget I i) : finiteChunksTarget I := by
  intro m n Xc hs
  refine ⟨fun a => (h _ (Xc a)).some, ?_⟩
  intro a b x ha hb
  exact ((h _ (Xc a)).some.side ⟨x,ha⟩).trans
    ((hs.sides a b x ha hb).trans ((h _ (Xc b)).some.side ⟨x,hb⟩).symm)

/-- PROVED: the H6→H7 interface for one action, from the proved trajectory bridge. -/
theorem h6ToH7Target_holds (I : WhitneyActionR3 (N.toLegacy X) H M) : h6ToH7Target I := by
  intro Cc L
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  obtain ⟨D,-⟩ := chunkTrajectoryBridgeTarget_holds Cc.system L
  exact ⟨D⟩

end Poincare4D.Section10H6
