import TriadPresentation
import Section10SkeletonR2
set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.CompactTriadInterface Poincare4D.CountableBufferedAttachments
namespace IndependentActualProvenance
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
-- Actual available ingredients, without claiming the attempted adapter compiled.
theorem compact_contained (R : OriginalRealization U) (Z : CompactTriad U) :
    ∃ n, Z.carrier ⊆ R.exhaustion n :=
  R.exhaustion.exists_superset_of_isCompact Z.compact
example (R : OriginalRealization U) (n : ℕ) (x : OriginalStage R n) :
    R.realization (colimitInclusion R.inputs R.data.smooth R.data.sublevels
      R.bottom_baseline R.top_baseline n x) =
      ((stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).homeo x).val :=
  R.point n x
example (R : OriginalRealization U) (n : ℕ) :
    R.exhaustion n = {x | R.function x ≤ R.inputs.level n} := R.exhaustion_eq n
example (R : OriginalRealization U) (E : Poincare4D.Section10Skeleton.ImprovedEnds R) :
    Poincare4D.Section10SkeletonR2.BufferedControlsR2 E :=
  Poincare4D.Section10SkeletonR2.bufferedControlsR2 E
#print axioms compact_contained
end IndependentActualProvenance
