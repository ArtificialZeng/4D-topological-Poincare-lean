import S10R4ExportTarget
import S10R4Export

/-! LEAD-CL-REVIEW-S10R4 reviewer checks. Original theorem INCOMPLETE. No sorry, no axiom.
1. Bite of `chunkExportTarget`: an R4 export forces disjoint legacy faces and empty side.
2. `classToTailTarget` alone forces each B carrier into its tail.
3. `ChunkProvenanceR4.in_stage` is automatic (carries no provenance).
4. The ambient smoothness dropped from the old `CompactTriad` is statable on R4. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.RevS10
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Poincare4D.S10R4
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem export_faces_disjoint {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR4 Q) : Disjoint Z.lower Z.upper := by
  rw [C.lower_eq, C.upper_eq]
  exact (Set.disjoint_image_iff C.canonical.final_embedding.injective).2
    C.canonical.triad.faces.disjoint

theorem chunkExportTarget_false_of_meet {Z : RelTriad U} (Q : Relative23 Z)
    (h : (Z.lower ∩ Z.upper).Nonempty ∨ Z.side.Nonempty) : ¬ chunkExportTarget Q := by
  rintro ⟨C⟩
  rcases h with h | h
  · exact (Set.disjoint_iff_inter_eq_empty.1 (export_faces_disjoint C) ▸ h).ne_empty rfl
  · exact h.ne_empty C.side_empty

theorem classToTail_in_tail {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E)
    (h : classToTailTarget B) (i : ℕ) :
    (B.Bexport4 i).canonical.carrier ⊆ E.raw.tail (B.raw.tailIndex i) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, -, hgx, -⟩ := h i
  rw [← hgx x]
  exact (g x).property

theorem in_stage_free (R : OriginalRealization U) (C : CanonicalPresentationR4 U) :
    ∃ n, C.carrier ⊆ (R.exhaustion n : Set (W U)) := by
  have := C.triad.compact
  exact R.exhaustion.exists_superset_of_isCompact (isCompact_range C.final.continuous)

/-- The R3-era ambient fields `inclusion_smooth`/`inclusion_tangent`, restated for R4. -/
structure SmoothRealizationR4 (C : CanonicalPresentationR4 U) : Prop where
  final_smooth : ContMDiff TriadContractR3.Model NativeComparisonTransport.nativeModel ∞ C.final
  final_tangent : ∀ x, Injective
    (mfderiv TriadContractR3.Model NativeComparisonTransport.nativeModel C.final x)

end Poincare4D.RevS10
