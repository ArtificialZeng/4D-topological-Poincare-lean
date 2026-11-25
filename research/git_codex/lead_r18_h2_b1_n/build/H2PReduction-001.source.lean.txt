import H2NA2R2
import B1XRawGroups
import B1XGroups

/-! Graded clause (d): exact B1 reduction on the canonical layout R2
(`jointLayoutR2 O B X`, `jointPushR2 O B X`). Discharges the raw Y fundamental
group clause and all three zero-map clauses on `canonicalWindows O`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Graded clause (d): reduction of frozen `B1TargetR2` on `jointLayoutR2 O B X`
to face-map inhabitance and `Pi1Data` of `Yplus i` and `Qplus i`. -/
theorem b1_on_jointR2_of (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
    (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
    (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i),
      B1TargetR2 (jointLayoutR2 O B X) I := by
  let I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i) := fun i => Classical.choice (hf i)
  refine ⟨I, (B1X.b1_iff_marked_groups I).2 fun i => ?_⟩
  exact ⟨B1X.raw_Y_groups (canonical_selection O) i, hy i, hq i⟩

end Poincare4D.H2N
