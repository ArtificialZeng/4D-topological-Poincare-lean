import S10R4ExportTarget

/-!
LEAD-CL-S10-EXPORT-R4. Elementary consequences of the revised export records only.
Original theorem INCOMPLETE. No export, chunk or blueprint is constructed.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.S10R4
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
open CompactTriadInterface (Handle zeroDisk)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The stage after the two-handles is realized by a closed embedding into the SAME `W U`. -/
theorem CanonicalPresentationR4.middleMap_embedding (C : CanonicalPresentationR4 U) :
    IsClosedEmbedding C.middleMap :=
  C.final_embedding.comp C.triad.filtration.threeLayer.inclusion_embedding

/-- So is the initial collar stage. -/
theorem CanonicalPresentationR4.initialMap_embedding (C : CanonicalPresentationR4 U) :
    IsClosedEmbedding C.initialMap :=
  C.middleMap_embedding.comp C.triad.filtration.twoLayer.inclusion_embedding

/-- Every three-handle label has a nonempty ambient trace. -/
theorem CanonicalPresentationR4.threeTrace_nonempty (C : CanonicalPresentationR4 U)
    (k : Fin C.triad.filtration.three) : (C.threeTrace k).Nonempty :=
  ⟨_, ⟨(zeroDisk 3, zeroDisk 2), rfl⟩⟩

/-- The trace lies in the chunk carrier. -/
theorem CanonicalPresentationR4.threeTrace_subset (C : CanonicalPresentationR4 U)
    (k : Fin C.triad.filtration.three) : C.threeTrace k ⊆ C.carrier := by
  rintro _ ⟨q,rfl⟩
  exact ⟨_, rfl⟩

theorem export_boundary_eqR4 {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR4 Q) :
    Q.boundary = C.boundary := C.incidence_eq

theorem characteristic_trace_nonemptyR4 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) : (B.BhandleTrace4 i k).Nonempty :=
  (B.Bexport4 i).canonical.threeTrace_nonempty _

theorem blueprint_selected_tailR4 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E) (i : ℕ) :
    E.raw.tail (B.raw.tailIndex i) = selectedTailR3 E (B.selectedIndex i) :=
  congrArg E.raw.tail (B.index_eq i)

/-- The moved-trace provenance of every B three-handle lies in the selected tail. -/
theorem trace_in_selected_tailR4 {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} (B : BlueprintR4 E) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) :
    B.BhandleTrace4 i k ⊆ selectedTailR3 E (B.selectedIndex i) := by
  rw [← blueprint_selected_tailR4 B i]
  exact ((B.Bexport4 i).canonical.threeTrace_subset _).trans (B.Bprovenance i).in_tail

end Poincare4D.S10R4
