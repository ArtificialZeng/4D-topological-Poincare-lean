import H2R5LemmasR21
import H2R5Reindex

/-!
LEAD-CL-H2-EXPORT-R5, revision 2.1. Re-indexing adapters for the R2.1 blueprint.
Original theorem INCOMPLETE. The consumer interface `BlueprintCore` and the generated
ports `H2R5Port*` are unchanged; only the producer side moves from `BlueprintR5` to
`BlueprintR21`, so the statement of the port changes and is re-proved here.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2R5
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}

/-- The meaning proposed for the re-indexed `RemainingGeometryR3.blueprint`, R2.1. -/
def blueprintMeaningR21 (R : OriginalRealization U) (E : Section10SkeletonR2.ImprovedEndsR2 R)
    (K : BlueprintCore E) : Prop :=
  ∃ (O : H1.H1Output R) (B : BlueprintR21 O) (h : O.ends = E),
    h ▸ B.core = K ∧ classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B

theorem blueprintMeaningR21_core {O : H1.H1Output R} (B : BlueprintR21 O)
    (h1 : classToTailTargetR21 B) (h2 : chunkMorseProvenanceTargetR21 B) :
    blueprintMeaningR21 R O.ends B.core := ⟨O, B, rfl, rfl, h1, h2⟩

/-- PORT, R2.1: the frozen `H2TargetR21` gives the re-indexed R3 statement of H2. -/
theorem h2TargetR3_of_h2TargetR21 (D : H2R5Port.RemainingGeometryR3 R)
    (hD : ∀ (O : H1.H1Output R) (B : BlueprintR21 O),
      classToTailTargetR21 B → chunkMorseProvenanceTargetR21 B → D.blueprint O.ends B.core)
    (h : H2TargetR21 R) (O : H1.H1Output R) : H2R5Port.H2TargetR3 R D O.ends := by
  obtain ⟨B,h1,h2⟩ := h O
  exact ⟨B.core, hD O B h1 h2⟩

/-- H1 and H2 chained on the SAME H1 output, R2.1. -/
theorem h1_h2_chainR21 (D : H2R5Port.RemainingGeometryR3 R)
    (hE : ∀ O : H1.H1Output R, D.protected_exchanges O.ends)
    (hD : ∀ (O : H1.H1Output R) (B : BlueprintR21 O),
      classToTailTargetR21 B → chunkMorseProvenanceTargetR21 B → D.blueprint O.ends B.core)
    (h1 : H1.H1Target R) (h2 : H2TargetR21 R) :
    ∃ E : Section10SkeletonR2.ImprovedEndsR2 R,
      D.protected_exchanges E ∧ H2R5Port.H2TargetR3 R D E := by
  obtain ⟨O⟩ := h1
  exact ⟨O.ends, hE O, h2TargetR3_of_h2TargetR21 D hD h2 O⟩

section AtCore
variable {O : H1.H1Output R} {B : BlueprintR21 O} {T : H2R5Port.RawMiddleR3 B.core}
  {N : H2R5Port.PassNormalizationR3 T} {J : H2R5Port.RequestFamilyR3 T}
  {H : H2R5Port.ReturnedFamilyR3 J} {M : H2R5Port.PrescribedMotionR3 H}

theorem movedTrace_coreR21 (I : H2R5Port.WhitneyActionR3 N H M) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) :
    I.movedTrace i k =
      (I.Bmove i).map 1 '' (B.Bexport i).canonical.threeTrace ((B.Bexport i).d k) := rfl

theorem characteristic_trace_nonempty_coreR21 (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    (B.core.BhandleTrace i k).Nonempty := characteristic_trace_nonemptyR21 B i k

theorem trace_in_chunk_coreR21 (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    B.core.BhandleTrace i k ⊆ (B.core.raw.z i).carrier := trace_in_chunkR21 B i k

/-- R2 at the consumer: the first level `N i 0` of the raw middle phase is the R2.1
middle level of B_i, a set inside the legacy chunk that carries the literal marks. -/
theorem rawMiddle_first_coreR21 (T : H2R5Port.RawMiddleR3 B.core) (i : ℕ) :
    T.N i 0 = (B.Bexport i).equivalence.middleLevel :=
  (T.Nfirst i).trans (B.Bexport i).middle_eq

end AtCore
end Poincare4D.H2R5
