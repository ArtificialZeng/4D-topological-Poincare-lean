import S10R4ExportTarget

/-! Reviewer probe (RevS10). `ChunkProvenanceR4.in_stage` is automatic. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.RevS10
open Section10Skeleton OriginalCountableMorseDecomposition Poincare4D.S10R4

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

#check @OriginalRealization.exhaustion

theorem in_stage_free (R : OriginalRealization U) (C : CanonicalPresentationR4 U) :
    ∃ n, C.carrier ⊆ (R.exhaustion n : Set (W U)) := by
  haveI := C.triad.compact
  exact R.exhaustion.exists_superset_of_isCompact (isCompact_range C.final.continuous)

end Poincare4D.RevS10
