import H2NA3R2
import B1XResidual
import B1XRawGroups

#print Poincare4D.Section10Skeleton.Pi1Iso
#print Poincare4D.Section10Skeleton.RelativePi1Zero
#print Poincare4D.Section10Skeleton.RelTriad
#print Poincare4D.Section10SkeletonR2.ImprovedEndsR2
#print Poincare4D.Section10Skeleton.ImprovedEnds
#print Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) ↔
    (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := Iff.rfl

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) ↔
    Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)) := Iff.rfl

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔
    Pi1Data ((jointLayoutR2 O B X).Yplus i) := Iff.rfl

example (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔
    Pi1Data ((jointLayoutR2 O B X).Qplus i) := Iff.rfl

end Poincare4D.H2N
