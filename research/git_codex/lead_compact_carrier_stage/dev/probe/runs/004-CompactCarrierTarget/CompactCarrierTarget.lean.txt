import OriginalCountableMorseDecomposition

set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.CompactCarrierStage
open ProperCobordism OriginalCountableMorseDecomposition CountableBufferedAttachments

/-- Every compact subset of the original capped cylinder embeds into one
original finite source stage, with its original realization pointwise. -/
def compactCarrierStageTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (R : OriginalRealization U)
    (Z : Set (CappedCylinder (U : Set P))), IsCompact Z →
    ∃ n, ∃ j : Z → (stages R.inputs R.data.smooth R.data.sublevels
        R.bottom_baseline R.top_baseline n).carrier,
      Topology.IsClosedEmbedding j ∧
      ∀ z, R.realization
        (colimitInclusion R.inputs R.data.smooth R.data.sublevels
          R.bottom_baseline R.top_baseline n (j z)) = z.val

end Poincare4D.CompactCarrierStage
