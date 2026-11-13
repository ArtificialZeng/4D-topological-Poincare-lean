import H2R5Lemmas
import H2R5PortReductions
import H2R5PortTransport
import Section10CanonicalR3

/-!
LEAD-CL-H2-EXPORT-R5. Re-indexing adapters. Original theorem INCOMPLETE.

The consumers of the R3 blueprint are re-indexed by `BlueprintCore` in the GENERATED
modules `H2R5Port*` (see REINDEX.md). Here: the R5 blueprint and the legacy R3
blueprint both give a core, and the frozen `H2TargetR5` gives the re-indexed R3
statement of H2. No adapter from R5 to the OLD `BlueprintR3` exists or is claimed:
its export demands the old corner tangents.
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

/-- The legacy R3 blueprint also has a consumer core: the re-indexed consumers serve
the old chain unchanged. -/
def coreOfR3 {E : Section10SkeletonR2.ImprovedEndsR2 R}
    (B : Section10SkeletonR3.BlueprintR3 E) : BlueprintCore E where
  raw := B.raw
  BhandleTrace := B.BhandleTrace
  selectedIndex := B.selectedIndex
  selected_strict := B.selected_strict
  index_eq := B.index_eq

/-- The concrete meaning proposed for the re-indexed `RemainingGeometryR3.blueprint`:
the core is the core of an R5 blueprint over an H1 output with these ends, and the two
load-bearing comparisons hold. -/
def blueprintMeaning (R : OriginalRealization U) (E : Section10SkeletonR2.ImprovedEndsR2 R)
    (K : BlueprintCore E) : Prop :=
  ∃ (O : H1.H1Output R) (B : BlueprintR5 O) (h : O.ends = E),
    h ▸ B.core = K ∧ classToTailTarget5 B ∧ chunkMorseProvenanceTarget B

theorem blueprintMeaning_core {O : H1.H1Output R} (B : BlueprintR5 O)
    (h1 : classToTailTarget5 B) (h2 : chunkMorseProvenanceTarget B) :
    blueprintMeaning R O.ends B.core := ⟨O, B, rfl, rfl, h1, h2⟩

/-- PORT `h2TargetR3_of_h2TargetR5`: the frozen R5 statement gives the re-indexed R3
statement of H2 for the ends of every H1 output. `hD` is the only link to the free
relation `D.blueprint`; it holds by `blueprintMeaning_core` when
`D.blueprint = blueprintMeaning R`. -/
theorem h2TargetR3_of_h2TargetR5 (D : H2R5Port.RemainingGeometryR3 R)
    (hD : ∀ (O : H1.H1Output R) (B : BlueprintR5 O),
      classToTailTarget5 B → chunkMorseProvenanceTarget B → D.blueprint O.ends B.core)
    (h : H2TargetR5 R) (O : H1.H1Output R) : H2R5Port.H2TargetR3 R D O.ends := by
  obtain ⟨B,h1,h2⟩ := h O
  exact ⟨B.core, hD O B h1 h2⟩

/-- H1 and H2 chained on the SAME H1 output, with no choice-and-cast (review of H1, R1). -/
theorem h1_h2_chain (D : H2R5Port.RemainingGeometryR3 R)
    (hE : ∀ O : H1.H1Output R, D.protected_exchanges O.ends)
    (hD : ∀ (O : H1.H1Output R) (B : BlueprintR5 O),
      classToTailTarget5 B → chunkMorseProvenanceTarget B → D.blueprint O.ends B.core)
    (h1 : H1.H1Target R) (h2 : H2TargetR5 R) :
    ∃ E : Section10SkeletonR2.ImprovedEndsR2 R,
      D.protected_exchanges E ∧ H2R5Port.H2TargetR3 R D E := by
  obtain ⟨O⟩ := h1
  exact ⟨O.ends, hE O, h2TargetR3_of_h2TargetR5 D hD h2 O⟩

/-- The legacy direction: the OLD R3 statement of H2 gives the re-indexed one. -/
theorem h2TargetCore_of_h2TargetR3 (D' : Section10SkeletonR3.RemainingGeometryR3 R)
    (D : H2R5Port.RemainingGeometryR3 R) (E : Section10SkeletonR2.ImprovedEndsR2 R)
    (hD : ∀ B : Section10SkeletonR3.BlueprintR3 E, D'.blueprint E B → D.blueprint E (coreOfR3 B))
    (h : Section10SkeletonR3.H2TargetR3 R D' E) : H2R5Port.H2TargetR3 R D E := by
  obtain ⟨B,hB⟩ := h
  exact ⟨coreOfR3 B, hD B hB⟩

/-! ### The consumers at the core of an R5 blueprint -/
section AtCore
variable {O : H1.H1Output R} {B : BlueprintR5 O} {T : H2R5Port.RawMiddleR3 B.core}
  {N : H2R5Port.PassNormalizationR3 T} {J : H2R5Port.RequestFamilyR3 T}
  {H : H2R5Port.ReturnedFamilyR3 J} {M : H2R5Port.PrescribedMotionR3 H}

/-- Re-pin of `Section10ActionR3` line 68: the moved trace is the moved image of the
characteristic three-cell of the SAME R5.1 triad. -/
theorem movedTrace_core (I : H2R5Port.WhitneyActionR3 N H M) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) :
    I.movedTrace i k =
      (I.Bmove i).map 1 '' (B.Bexport5 i).canonical.threeTrace ((B.Bexport5 i).d k) := rfl

/-- Replacement of `characteristic_trace_nonemptyR3` (lines 20–23), which is FALSE for
an arbitrary core and true at the core of an R5 blueprint. -/
theorem characteristic_trace_nonempty_core (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    (B.core.BhandleTrace i k).Nonempty := characteristic_trace_nonemptyR5 B i k

/-- Every removed handle trace started inside the legacy chunk z_i. -/
theorem trace_in_chunk_core (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    B.core.BhandleTrace i k ⊆ (B.core.raw.z i).carrier := trace_in_chunkR5 B i k

/-- Lines 36–38 at an R5 core (the generated port proves it for every core). -/
theorem nonsingular_of_normalization_core (N : H2R5Port.PassNormalizationR3 T) :
    H2R5Port.AugmentedNonsingularTargetR3 T := H2R5Port.nonsingular_of_normalizationR3 N

/-- Lines 63–66 at an R5 core. -/
theorem action_moves_intersection_core (I : H2R5Port.WhitneyActionR3 N H M) (i : ℕ)
    (k : Fin (B.raw.Bhandles i).three) (j : Fin (B.raw.Bhandles i).two) (x : W U)
    (hd : x ∈ T.Bdescending i k) (ha : x ∈ T.Bascending i j) :
    (I.Bmove i).map 1 x ≠ x := H2R5Port.action_moves_intersectionR3 I i k j x hd ha

end AtCore

/-- A deliberately junk core: the trace field of a bare `BlueprintCore` carries no
geometry. Consumers must be instantiated at `BlueprintR5.core` (audit pin). -/
theorem core_trace_is_free {E : Section10SkeletonR2.ImprovedEndsR2 R} (K : BlueprintCore E) :
    ∃ K' : BlueprintCore E, K'.raw = K.raw ∧ ∀ i k, K'.BhandleTrace i k = ∅ :=
  ⟨{ K with BhandleTrace := fun _ _ => ∅ }, rfl, fun _ _ => rfl⟩

end Poincare4D.H2R5
