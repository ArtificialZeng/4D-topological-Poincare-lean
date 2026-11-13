import S10R4ExportTarget
import S10R4Export

/-! Reviewer probe (RevS10). Non-vacuity / bite of the frozen R4 export. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.RevS10
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open Poincare4D.S10R4

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Any R4 export forces DISJOINT legacy lower and upper faces. -/
theorem export_faces_disjoint {Z : RelTriad U} {Q : Relative23 Z}
    (C : PresentationExportR4 Q) : Disjoint Z.lower Z.upper := by
  rw [C.lower_eq, C.upper_eq]
  exact (Set.disjoint_image_iff C.canonical.final_embedding.injective).2
    C.canonical.triad.faces.disjoint

/-- Bite of `chunkExportTarget`: a chunk whose faces meet, or which has a side, has none. -/
theorem chunkExportTarget_false_of_meet {Z : RelTriad U} (Q : Relative23 Z)
    (h : (Z.lower ∩ Z.upper).Nonempty ∨ Z.side.Nonempty) : ¬ chunkExportTarget Q := by
  rintro ⟨C⟩
  rcases h with h | h
  · exact (Set.disjoint_iff_inter_eq_empty.1 (export_faces_disjoint C) ▸ h).ne_empty rfl
  · exact h.ne_empty C.side_empty

/-- `classToTailTarget` alone forces every B-carrier into its tail (so `in_tail` is
redundant for B, and the target literally demands set containment). -/
theorem classToTail_in_tail {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E)
    (h : classToTailTarget B) (i : ℕ) :
    (B.Bexport4 i).canonical.carrier ⊆ E.raw.tail (B.raw.tailIndex i) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, hg, hgx, -⟩ := h i
  rw [← hgx x]
  exact (g x).property

end Poincare4D.RevS10
