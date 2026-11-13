import H2R5Reindex
/-! RevH2 checks for Q1 and Q3 of the review. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace RevH2
open Poincare4D Poincare4D.H2R5 Section10Skeleton OriginalCountableMorseDecomposition

section Ex
variable {P : Type} [TopologicalSpace P] {U : Opens P}
/-- Q1: the collar/slab equivalence never binds by itself: every core is equivalent to its
own image triad. Chunk identity is only as strong as the producer's choice of `raw`. -/
theorem equivalence_always (C : CanonicalPresentationR5 U) :
    Nonempty (CollarSlabEquivalence C C.imageTriad) := ⟨C.trivialEquivalence⟩
end Ex

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}

/-- Q1: the legacy middle level is the CORE's middle level (`final`), not its time-one
image: it lies in `range final`, and its boundary sits on the core's side, not on `Z.side`. -/
theorem middle_in_core {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR5 Q) :
    Q.middle ⊆ C.canonical.carrier := by
  rw [C.middle_eq]
  rintro _ ⟨y, _, rfl⟩
  exact ⟨C.canonical.triad.filtration.threeLayer.inclusion y, rfl⟩

/-- Q3: provenance (b) is not vacuous: a blueprint whose B cores are one fixed nonempty
compact set has no `ChunkTailProvenance`. -/
theorem provenance_nonvacuous {O : H1.H1Output R} (B : BlueprintR5 O) (K : Set (W U))
    (hK : IsCompact K) (hne : K.Nonempty) (hB : ∀ i, (B.Bexport5 i).canonical.carrier = K) :
    ¬ chunkMorseProvenanceTarget B := by
  rintro ⟨-, ⟨S⟩⟩
  obtain ⟨N, hN⟩ := S.eventually_disjoint K hK
  have h := hN N le_rfl
  rw [hB N] at h
  obtain ⟨x, hx⟩ := hne
  exact Set.disjoint_left.1 h hx (Or.inl hx)

end RevH2
#print axioms RevH2.middle_in_core
#print axioms RevH2.provenance_nonvacuous
#check @Poincare4D.NativeComparisonTransport.nativeModel
#check @Poincare4D.CompactTriadInterface.triadModel
